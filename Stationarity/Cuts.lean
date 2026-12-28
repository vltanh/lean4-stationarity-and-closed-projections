import Mathlib.Order.Filter.Cocardinal
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Width separation for an arbitrary filter. Specialize D to the club filter.
The carrier of inputs and the carrier of auxiliary witnesses are arbitrary. -/
namespace Stationarity
open Filter
variable {Ω I J : Type*}

def Pos (D : Filter Ω) (T : Set Ω) : Prop := ∃ᶠ x in D, x ∈ T

def restrictPos (D : Filter Ω) (B T : Set Ω) := Pos D (T ∩ B)

def lost (D : Filter Ω) (S : I → Set Ω) (T : Set Ω) : Set I :=
  {i | Pos D T ∧ ¬restrictPos D (S i)ᶜ T}

variable {D : Filter Ω} {S : I → Set Ω}

theorem lost_subsingleton (hd : Pairwise (Function.onFun Disjoint S))
    (T : Set Ω) : (lost D S T).Subsingleton := by
  intro i hi j hj
  by_contra hij
  have a : ∀ᶠ x in D, x ∉ T ∩ (S i)ᶜ := not_not.mp hi.2
  have b : ∀ᶠ x in D, x ∉ T ∩ (S j)ᶜ := not_not.mp hj.2
  apply hi.1
  filter_upwards [a,b] with x ha hb
  intro hx
  exact Set.disjoint_left.mp (hd hij)
    (by by_contra hn; exact ha ⟨hx, hn⟩ : x ∈ S i)
    (by by_contra hn; exact hb ⟨hx, hn⟩ : x ∈ S j)

theorem agrees {T : Set Ω} {i : I} (h : i ∉ lost D S T) :
    restrictPos D (S i)ᶜ T ↔ Pos D T :=
  ⟨fun hp => Frequently.mono hp (fun _ hx => hx.1),
    fun hp => by by_contra hn; exact h ⟨hp, hn⟩⟩

theorem cut_fails (D : Filter Ω) (T : Set Ω) : ¬restrictPos D Tᶜ T := by
  intro h
  apply h
  exact Eventually.of_forall fun _ hx => hx.2 hx.1

/-- Cardinal comparison, also for zero tests and a single input. -/
theorem width (hd : Pairwise (Function.onFun Disjoint S)) (size : ¬Nonempty (I ↪ J))
    (D : Filter Ω) (T : J → Set Ω) :
    ∃ i, ∀ j, restrictPos D (S i)ᶜ (T j) ↔ Pos D (T j) := by
  by_cases h : ∀ i, ∃ j, i ∈ lost D S (T j)
  · choose f hf using h
    apply False.elim
    apply size
    refine ⟨⟨f, ?_⟩⟩
    intro i k hik
    apply lost_subsingleton hd (T (f i)) (hf i)
    rw [hik]
    exact hf k
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j => agrees (hi j)⟩

/-- The paper's realization input. It suffices to reflect existence for the
combined test "some input passes and has a bad entry". -/
theorem separation {X W : Type*} (row : X → I → Set Ω) (valid : X → Prop)
    (matrix : X → W → Prop) (aux : X → W → J → Set Ω)
    (size : ¬Nonempty (I ↪ J))
    (transfer : ∀ B, Pos D B →
      (∃ x w, valid x ∧ matrix x w ∧ (∀ j, restrictPos D B (aux x w j)) ∧
        ∃ i, ¬restrictPos D B (row x i)) →
      ∃ x w, valid x ∧ matrix x w ∧ (∀ j, Pos D (aux x w j)) ∧
        ∃ i, ¬Pos D (row x i))
    {s : X} (hv : valid s) (hd : Pairwise (Function.onFun Disjoint (row s)))
    (hc : ∀ i, Pos D (row s i)ᶜ) (pass : ∃ w, matrix s w ∧ ∀ j, Pos D (aux s w j)) :
    ∃ x w, valid x ∧ matrix x w ∧ (∀ j, Pos D (aux x w j)) ∧
      ∃ i, ¬Pos D (row x i) := by
  obtain ⟨w, mw, hp⟩ := pass
  obtain ⟨i, hi⟩ := width hd size D (aux s w)
  exact transfer _ (hc i) ⟨s, w, hv, mw, fun j => (hi j).mpr (hp j), i, cut_fails _ _⟩

/-- The exceptional sets are removed before passing to an ultrafilter. -/
def Avoids (u : Ultrafilter I) (J : Type*) : Prop :=
  ∀ f : J → Set I, (∀ j, (f j).Subsingleton) → ∀ᶠ i in (u : Filter I), i ∉ ⋃ j, f j

theorem avoids_finite (I J : Type*) [Infinite I] [Finite J] :
    ∃ u : Ultrafilter I, Avoids u J := by
  refine ⟨Ultrafilter.of cofinite, ?_⟩
  intro f h
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  simpa only [eventually_cofinite, not_not, Set.setOf_mem_eq] using Set.finite_iUnion (fun j => (h j).finite)

theorem avoids_countable (I J : Type*) [Uncountable I] [Countable J] :
    ∃ u : Ultrafilter I, Avoids u J := by
  haveI : (cocountable : Filter I).NeBot := by
    rw [neBot_iff, ne_eq, ← empty_mem_iff_bot, mem_cocountable, Set.compl_empty]
    exact Set.not_countable_univ
  refine ⟨Ultrafilter.of cocountable, ?_⟩
  intro f h
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  change (⋃ j, f j)ᶜ ∈ (cocountable : Filter I)
  rw [mem_cocountable, compl_compl]
  exact Set.countable_iUnion fun j => (h j).finite.countable

theorem typical {u : Ultrafilter I} (hu : Avoids u J)
    (hd : Pairwise (Function.onFun Disjoint S)) (D : Filter Ω) (T : J → Set Ω) :
    ∀ᶠ i in (u : Filter I), ∀ j, restrictPos D (S i)ᶜ (T j) ↔ Pos D (T j) := by
  filter_upwards [hu (fun j => lost D S (T j)) (fun _ => lost_subsingleton hd _)] with i hi
  exact fun j => agrees (fun hj => hi (Set.mem_iUnion.mpr ⟨j, hj⟩))

end Stationarity
