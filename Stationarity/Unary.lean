import Stationarity.Transfer

/-! The order of the signature expansion is essential. All functions and
relations already present in L are held fixed. The only additional symbol
is a unary predicate, false outside the domain of the partial decoder. -/
open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Stationarity
variable {L : Language.{0,0}} {H Ω J I : Type}

/-- The existential reflection requirement in Definition 2.3.1, for a
model of its complete theory, tested in the same universe. -/
def EC (L : Language.{0,0}) (M : Type) [L.Structure M] : Prop :=
  ∀ (K : Type) [L.Structure K] [Nonempty K], UniversalIn L M K →
    ∀ (e : M ↪[L] K) (α : Type) (φ : L.Formula α), φ.IsExistential →
      ∀ a : α → M, φ.Realize (e ∘ a) → φ.Realize a

theorem not_EC {A : Frame L H Ω J} {D : Filter Ω} {S : I → Set Ω}
    {E : L.Relations 2} {N : L.Relations 1} (C : Family A E N S)
    (law : RestrictionLaw A D) (hd : Pairwise (Function.onFun Disjoint S))
    (hp : ∀ i, Pos D (S i)) (hc : ∀ i, Pos D (S i)ᶜ)
    (hu : ∃ u : Ultrafilter I, Avoids u J) : ¬EC L (View A (Pos D)) := by
  intro ec
  obtain ⟨hK, e, ex, yes, no⟩ := obstruction C law hd hp hc hu
  letI : Nonempty (power A D) := ⟨e ⟨C.name⟩⟩
  have incl : UniversalIn L (View A (Pos D)) (power A D) :=
    fun φ _ hφ => hK.realize_of_mem φ hφ
  exact no (ec _ incl e Unit (bad E N) ex (fun _ => ⟨C.name⟩) yes)

namespace Unary

def language (L : Language.{0,0}) : Language.{0,0} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ PLift (n = 1)

def ideal (L : Language.{0,0}) : (language L).Relations 1 := Sum.inr ⟨rfl⟩
def old {n : ℕ} (R : L.Relations n) : (language L).Relations n := Sum.inl R

variable [L.Structure H]

def read (decode : H → Option (Set Ω)) {n : ℕ}
    (r : (language L).Relations n) (x : Fin n → H) (P : Set Ω → Prop) : Prop :=
  match (show L.Relations n ⊕ PLift (n = 1) from r) with
  | .inl R => RelMap R x
  | .inr h => match decode (x (Fin.cast h.down.symm 0)) with
    | none => False
    | some T => ¬P T

def frame (L : Language.{0,0}) [L.Structure H] (decode : H → Option (Set Ω)) :
    Frame (language L) H Ω Unit where
  ops := fun g x => funMap (L := L) g x
  rel := fun r x P => read (L := L) decode r x P
  small := by
    intro n r x
    change L.Relations n ⊕ PLift (n = 1) at r
    cases r with
    | inl R => exact ⟨fun _ => ∅, fun _ _ _ => Iff.rfl⟩
    | inr h =>
      refine ⟨fun _ => (decode (x (Fin.cast h.down.symm 0))).getD ∅, ?_⟩
      intro P Q he
      specialize he ()
      cases e : decode (x (Fin.cast h.down.symm 0)) with
      | none => simp [read, e]
      | some T => simpa [read, e] using not_congr he

/-- In the unary expansion there is no support assumption on the base
language. The universal transfer hypothesis still concerns the expansion. -/
theorem counterexample (decode : H → Option (Set Ω)) (D : Filter Ω)
    (E : L.Relations 2) (F : H) (row : ℕ → H) (S : ℕ → Set Ω)
    (members : ∀ y, RelMap E ![y,F] ↔ ∃ i, y = row i)
    (sets : ∀ i, decode (row i) = some (S i))
    (hd : Pairwise (Function.onFun Disjoint S)) (hp : ∀ i, Pos D (S i))
    (univ : ∀ B, Pos D B → UniversalIn (language L)
      (View (frame L decode) (Pos D)) (View (frame L decode) (restrictPos D B))) :
    ¬EC (language L) (View (frame L decode) (Pos D)) ∧
    ¬ModelComplete ((language L).completeTheory (View (frame L decode) (Pos D))) := by
  letI : Nonempty H := ⟨F⟩
  let C : Family (frame L decode) (old E) (ideal L) S := {
    name := F
    row := row
    members := fun y _ => members y
    ideal := by
      intro i P
      change (match decode (row i) with
        | none => False
        | some T => ¬P T) ↔ ¬P (S i)
      rw [sets i]
    }
  have hc : ∀ i, Pos D (S i)ᶜ := by
    intro i
    exact Frequently.mono (hp (i + 1)) fun _ hx hy =>
      Set.disjoint_left.mp (hd (Nat.succ_ne_self i)) hx hy
  have law := restriction_of_universal univ
  exact ⟨not_EC C law hd hp hc (avoids_finite ℕ Unit),
    not_modelComplete C law hd hp hc (avoids_finite ℕ Unit)⟩

end Unary
end Stationarity
