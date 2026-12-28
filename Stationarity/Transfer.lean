import Stationarity.Obstruction

/-! Reduction to ordinary universal invariance and a club extension.
A finite signed diagram is converted into an actual universal sentence
by universally closing the negation of the signed conjunction. -/
open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace Stationarity
variable {L : Language.{0,0}} {H I Ω J : Type} {n : ℕ}
variable {A : Frame L H Ω J} {D : Filter Ω}

private def v (c : H → Fin n) (x : H) : L.Term (Empty ⊕ Fin n) :=
  Term.var (.inr (c x))

def atom (c : H → Fin n) : Fact L H → L.BoundedFormula Empty n
  | .eq x y => (v c x).bdEqual (v c y)
  | .graph g x y => (Term.func g (v c ∘ x)).bdEqual (v c y)
  | .rel r x => r.boundedFormula (v c ∘ x)

lemma atom_qf (c : H → Fin n) (a : Fact L H) : (atom c a).IsQF := by
  cases a with
  | eq | graph => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF

lemma eval_atom (c : H → Fin n) (a : Fact L H) {P : Set Ω → Prop}
    (x : Fin n → View A P) :
    (atom c a).Realize default x ↔ holds A P (View.val ∘ x ∘ c) a := by
  cases a with
  | eq a b =>
    rw [atom, BoundedFormula.realize_bdEqual]
    change x (c a) = x (c b) ↔ (x (c a)).val = (x (c b)).val
    exact ⟨congrArg View.val, fun h => congrArg View.mk h⟩
  | graph g z y =>
    rw [atom, BoundedFormula.realize_bdEqual]
    exact ⟨fun h => congrArg View.val h, fun h => congrArg View.mk h⟩
  | rel r z =>
    rw [atom, BoundedFormula.realize_rel]
    rfl

private lemma diagram_formula (A : Frame L H Ω J) (P : Set Ω → Prop)
    (c : H → Fin n) (t : Finset (Fact L H)) :
    ∃ φ : L.BoundedFormula Empty n, φ.IsQF ∧
    ∀ Q (x : Fin n → View A Q), φ.Realize default x ↔
      ∀ a ∈ t, holds A Q (View.val ∘ x ∘ c) a ↔ holds A P id a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤, .top, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    by_cases ha : holds A P id a
    · refine ⟨atom c a ⊓ φ, (atom_qf c a).inf hφ, ?_⟩
      intro Q x
      rw [BoundedFormula.realize_inf, eval_atom, h, Finset.forall_mem_insert]
      simp only [ha, iff_true]
    · refine ⟨(∼(atom c a)) ⊓ φ, (atom_qf c a).not.inf hφ, ?_⟩
      intro Q x
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, eval_atom, h,
        Finset.forall_mem_insert]
      simp only [ha, iff_false]

private lemma used (a : Fact L H) : ∃ s : Finset H,
    ∀ (f : H → H), (∀ x ∈ s, f x = x) →
    ∀ P, holds A P f a ↔ holds A P id a := by
  classical
  cases a with
  | eq x y =>
    exact ⟨{x,y}, fun f h P => by simp [holds, h x (by simp), h y (by simp)]⟩
  | graph g x y =>
    refine ⟨insert y (Finset.univ.image x), fun f h P => ?_⟩
    have hx : f ∘ x = x := funext fun j => h (x j) (by simp)
    simp [holds, hx, h y (by simp)]
  | rel r x =>
    refine ⟨Finset.univ.image x, fun f h P => ?_⟩
    have hx : f ∘ x = x := funext fun j => h (x j) (by simp)
    simp [holds, hx]

lemma all_universal {φ : L.BoundedFormula Empty n} (h : φ.IsUniversal) :
    φ.alls.IsUniversal := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.all

def UniversalIn (L : Language) (M N : Type) [L.Structure M] [L.Structure N] :=
  ∀ φ : L.Sentence, φ.IsUniversal → M ⊨ φ → N ⊨ φ

lemma restriction_of_universal [Nonempty H] (univ : ∀ B, Pos D B →
    UniversalIn L (View A (Pos D)) (View A (restrictPos D B))) :
    RestrictionLaw A D := by
  classical
  intro B hB t
  let P := restrictPos D B
  choose s hs using used (A := A)
  let d := Classical.arbitrary H
  let r := insert d (t.biUnion s)
  let e := Fintype.equivFin (↥r)
  let c := fun x : H => e (if h : x ∈ r then ⟨x,h⟩ else ⟨d, Finset.mem_insert_self _ _⟩)
  let x := fun j => (⟨(e.symm j).val⟩ : View A P)
  obtain ⟨φ, q, hφ⟩ := diagram_formula A P c t
  have hx : φ.Realize default x := by
    apply (hφ P x).mpr
    intro a ha
    apply hs a
    intro b hb
    have hbr : b ∈ r := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
    simp [x, c, hbr]
  by_contra hn
  have groundAll : View A (Pos D) ⊨ (∼φ).alls := by
    apply BoundedFormula.realize_alls.mpr
    intro y
    apply BoundedFormula.realize_not.mpr
    intro hy
    exact hn ⟨_, (hφ _ y).mp hy⟩
  have hu := univ B hB _ (all_universal q.not.isUniversal) groundAll
  exact (BoundedFormula.realize_not.mp (BoundedFormula.realize_alls.mp hu x)) hx

/-- The extension can have a different carrier. One needs universal transfer
in only one direction and an embedding of the restriction, not an elementary
inclusion preserving all old positive sets. -/
def ClubExtensions (A : Frame L H Ω J) (D : Filter Ω) : Prop :=
  ∀ B, Pos D B → ∃ (W : Type) (_ : L.Structure W),
    UniversalIn L (View A (Pos D)) W ∧ Nonempty (View A (restrictPos D B) ↪[L] W)

theorem restriction_of_extensions [Nonempty H] (ext : ClubExtensions A D) :
    RestrictionLaw A D := by
  apply restriction_of_universal
  intro B hB φ hφ h
  obtain ⟨W, inst, hu, ⟨e⟩⟩ := ext B hB
  apply hφ.realize_embedding e
  rw [Subsingleton.elim (e ∘ (default : Empty → View A (restrictPos D B))) default,
    Subsingleton.elim (e ∘ (default : Fin 0 → View A (restrictPos D B))) default]
  exact hu φ hφ h

end Stationarity
