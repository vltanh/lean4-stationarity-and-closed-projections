import Stationarity.Cuts
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Complexity

/-! A first-order obstruction, including functions, arbitrary fixed predicates
and atoms depending on a small family of positivity values. -/
open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Stationarity
universe w
variable {L : Language} {H : Type w} {Ω J : Type*} {I : Type}

/-- Each relation on each tuple has its own support. There need be no
definable choice of the support. Fixed relations may use dummy tests. -/
structure Frame (L : Language) (H Ω J : Type*) where
  ops : ∀ {n}, L.Functions n → (Fin n → H) → H
  rel : ∀ {n}, L.Relations n → (Fin n → H) → (Set Ω → Prop) → Prop
  small : ∀ {n} (r : L.Relations n) (x : Fin n → H), ∃ t : J → Set Ω,
    ∀ P Q : Set Ω → Prop, (∀ j, P (t j) ↔ Q (t j)) → (rel r x P ↔ rel r x Q)

structure View (A : Frame L H Ω J) (P : Set Ω → Prop) where
  val : H

instance (A : Frame L H Ω J) (P : Set Ω → Prop) : L.Structure (View A P) where
  funMap f x := ⟨A.ops f (fun j => (x j).val)⟩
  RelMap r x := A.rel r (fun j => (x j).val) P

variable (A : Frame L H Ω J) (D : Filter Ω) (S : I → Set Ω)
abbrev factor (i : I) := View A (restrictPos D (S i)ᶜ)
abbrev prod (u : Ultrafilter I) := (u : Filter I).Product (factor A D S)

variable {S} {u : Ultrafilter I}

/-- The constant representatives form an embedding, although a single
coordinate map need not preserve even the atomic diagram. -/
def diagonal (hd : Pairwise (Function.onFun Disjoint S)) (hu : Avoids u J) :
    View A (Pos D) ↪[L] prod A D S u where
  toFun x := (fun i => (⟨x.val⟩ : factor A D S i) : prod A D S u)
  inj' := by
    intro x y h
    have ev : ∀ᶠ i in (u : Filter I), (⟨x.val⟩ : factor A D S i) = ⟨y.val⟩ :=
      Quotient.exact h
    obtain ⟨i, hi⟩ := ev.exists
    have hv : x.val = y.val := congrArg (fun z : factor A D S i => z.val) hi
    exact congrArg View.mk hv
  map_fun' := by
    intro n f x
    exact (Ultraproduct.funMap_cast (u := u) (M := factor A D S) f
      (fun j i => ⟨(x j).val⟩)).symm
  map_rel' := by
    intro n r x
    let t := fun j => (x j).val
    obtain ⟨T, hT⟩ := A.small r t
    have he : ∀ᶠ i in (u : Filter I), A.rel r t (restrictPos D (S i)ᶜ) ↔ A.rel r t (Pos D) :=
      (typical hu hd D T).mono (fun _ hi => hT _ _ hi)
    letI := (u : Filter I).productSetoid (factor A D S)
    refine Iff.trans (relMap_quotient_mk' ((u : Filter I).productSetoid (factor A D S)) r (fun j i => (⟨t j⟩ : factor A D S i))) ?_
    change (∀ᶠ i in (u : Filter I), A.rel r t (restrictPos D (S i)ᶜ)) ↔ A.rel r t (Pos D)
    exact ⟨fun hp => eventually_const.mp (hp.congr he),
      fun hp => he.mono (fun _ hi => hi.mpr hp)⟩

/-- Actual syntax with one parameter F. -/
def bad (E : L.Relations 2) (N : L.Relations 1) : L.Formula Unit :=
  BoundedFormula.ex ((E.boundedFormula ![Term.var (.inr 0), Term.var (.inl ())]) ⊓
    (N.boundedFormula ![Term.var (.inr 0)]))

theorem bad_existential (E : L.Relations 2) (N : L.Relations 1) :
    (bad E N).IsExistential :=
  ((BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel E _).isQF
    (BoundedFormula.IsAtomic.rel N _).isQF).isExistential).ex

theorem bad_realize {M : Type*} [L.Structure M] (E : L.Relations 2) (N : L.Relations 1)
    (F : M) : (bad E N).Realize (fun _ => F) ↔
    ∃ y : M, RelMap E ![y,F] ∧ RelMap N ![y] := by
  simp only [bad, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel]
  apply exists_congr
  intro y
  apply and_congr
  · apply iff_of_eq
    apply congrArg (RelMap E)
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Term.realize, Fin.snoc]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  · apply iff_of_eq
    apply congrArg (RelMap N)
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Term.realize, Fin.snoc]

end Stationarity
