import Stationarity.Corrected

/-! Two boundaries. Adding a bounded check for every member of a family
prevents the bad-member witness. Keeping a generic filter through a collapse
cannot suffice for companionship when the ground has a set of all reals. -/
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace Stationarity.Maximality
variable {L : Language.{0,0}} {X Y : Type} [L.Structure X] [L.Structure Y]

theorem bounded_blocks_bad (e : X ↪[L] Y) (E : L.Relations 2) (N B : L.Relations 1)
    (x : X) (check : RelMap B ![x])
    (meaning : ∀ a : Y, RelMap B ![a] → ∀ y, RelMap E ![y,a] → ¬RelMap N ![y]) :
    ¬(bad E N).Realize (fun _ => e x) := by
  rw [bad_realize]
  rintro ⟨y,hy,hn⟩
  have h := (e.map_rel B ![x]).mpr check
  have hfun : e ∘ ![x] = ![e x] := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [hfun] at h
  exact meaning _ h _ hy hn

/-- One parameter, asking for a real missing from it. -/
def escape (E : L.Relations 2) (R : L.Relations 1) : Matrix L 1 :=
  BoundedFormula.ex ((R.boundedFormula ![Term.var (.inr 1)]) ⊓
    (∼(E.boundedFormula ![Term.var (.inr 1),Term.var (.inr 0)])))

lemma escape_test (E : L.Relations 2) (R : L.Relations 1) : Test (escape E R) :=
  .existsLast (.qf ((BoundedFormula.IsAtomic.rel R _).isQF.inf
    (BoundedFormula.IsAtomic.rel E _).isQF.not))

lemma escape_iff (E : L.Relations 2) (R : L.Relations 1) (x : Fin 1 → X) :
    sat (escape E R) x ↔ ∃ r : X, RelMap R ![r] ∧ ¬RelMap E ![r,x 0] := by
  simp only [sat, escape, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_rel]
  apply exists_congr
  intro r
  apply and_congr
  · apply iff_of_eq
    apply congrArg (RelMap R)
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Term.realize, Fin.snoc]
  · apply not_congr
    apply iff_of_eq
    apply congrArg (RelMap E)
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Term.realize, Fin.snoc]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [Term.realize, Fin.snoc]
      rfl

theorem missing_real [Nonempty X] [Nonempty Y] (e : X ↪[L] Y) (same : Same L X Y)
    (E : L.Relations 2) (R : L.Relations 1) (x : X)
    (cover : ∀ r : X, RelMap R ![r] → RelMap E ![r,x])
    (newReal : ∃ r : Y, RelMap R ![r] ∧ ¬RelMap E ![r,e x]) :
    ¬ModelComplete (L.completeTheory X) := by
  intro mc
  have witness := (escape_iff E R (e ∘ (fun _ : Fin 1 => x))).mpr newReal
  have old := reflect_of_complete e same mc _ (escape_test E R) _ witness
  obtain ⟨r,hr,hn⟩ := (escape_iff E R _).mp old
  exact hn (cover r hr)

end Stationarity.Maximality
