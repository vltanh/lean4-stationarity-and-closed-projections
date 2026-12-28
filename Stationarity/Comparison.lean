import Stationarity.Maximality

/-! The diagram embedding needed for the converse to the maximality theorem.
The two structures can have different carriers and different operations. -/
open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Stationarity.Maximality
variable {L : Language.{0,0}} {n : ℕ} {X Y : Type} [L.Structure X] [L.Structure Y]

def truth (f : Y → X) : Fact L Y → Prop
  | .eq x y => f x = f y
  | .graph g x y => funMap g (f ∘ x) = f y
  | .rel r x => RelMap r (f ∘ x)

omit [L.Structure Y] in
lemma eval_fact (c : Y → Fin n) (a : Fact L Y) (x : Fin n → X) :
    sat (atom c a) x ↔ truth (x ∘ c) a := by
  cases a with
  | eq a b => rw [sat, atom, BoundedFormula.realize_bdEqual]; rfl
  | graph g z y => rw [sat, atom, BoundedFormula.realize_bdEqual]; rfl
  | rel r z => rw [sat, atom, BoundedFormula.realize_rel]; rfl

private lemma code (c : Y → Fin n) (t : Finset (Fact L Y)) :
    ∃ φ : Matrix L n, φ.IsQF ∧
    ∀ (K : Type) [L.Structure K] (x : Fin n → K), sat φ x ↔
      ∀ a ∈ t, truth (x ∘ c) a ↔ truth id a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤, .top, by simp [sat]⟩
  | @insert a t _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    by_cases ha : truth id a
    · refine ⟨atom c a ⊓ φ, (atom_qf c a).inf hφ, ?_⟩
      intro K inst x
      refine BoundedFormula.realize_inf.trans ?_
      have hk := (eval_fact c a x).and (h K x)
      simpa only [Finset.forall_mem_insert, ha, iff_true] using hk
    · refine ⟨(∼(atom c a)) ⊓ φ, (atom_qf c a).not.inf hφ, ?_⟩
      intro K inst x
      refine BoundedFormula.realize_inf.trans ?_
      have hk := (BoundedFormula.realize_not.trans (not_congr (eval_fact c a x))).and (h K x)
      simpa only [Finset.forall_mem_insert, ha, iff_false] using hk

private lemma support (a : Fact L Y) : ∃ s : Finset Y,
    ∀ (f : Y → Y), (∀ x ∈ s, f x = x) → (truth f a ↔ truth id a) := by
  classical
  cases a with
  | eq x y => exact ⟨{x,y}, fun f h => by simp [truth, h x (by simp), h y (by simp)]⟩
  | graph g x y =>
    refine ⟨insert y (Finset.univ.image x), fun f h => ?_⟩
    have hx : f ∘ x = x := funext fun j => h (x j) (by simp)
    simp [truth, hx, h y (by simp)]
  | rel r x =>
    refine ⟨Finset.univ.image x, fun f h => ?_⟩
    have hx : f ∘ x = x := funext fun j => h (x j) (by simp)
    simp [truth, hx]

lemma realize_finite [Nonempty Y] (same : Same L X Y) (t : Labels L Y) :
    ∃ f : Y → X, ∀ a ∈ t, truth f a ↔ truth id a := by
  classical
  choose s hs using (support (L := L) (Y := Y))
  let d := Classical.arbitrary Y
  let r := insert d (t.biUnion s)
  let e := Fintype.equivFin (↥r)
  let c := fun x : Y => e (if h : x ∈ r then ⟨x,h⟩ else ⟨d, Finset.mem_insert_self _ _⟩)
  let x := fun j => (e.symm j).val
  obtain ⟨φ, q, hφ⟩ := code c t
  have hx : sat φ x := by
    apply (hφ Y x).mpr
    intro a ha
    apply hs a
    intro b hb
    have hbr : b ∈ r := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
    simp [x, c, hbr]
  obtain ⟨y,hy⟩ := (same _ (.qf q)).mpr ⟨x,hx⟩
  exact ⟨y ∘ c, (hφ X y).mp hy⟩

abbrev Power (L : Language.{0,0}) (X Y : Type) :=
  (fine L Y : Filter (Labels L Y)).Product (fun _ => X)

theorem into_power [Nonempty X] [Nonempty Y] (same : Same L X Y) :
    Power L X Y ⊨ L.completeTheory X ∧ Nonempty (Y ↪[L] Power L X Y) := by
  choose f hf using realize_finite same
  constructor
  · constructor
    intro φ h
    exact (Ultraproduct.sentence_realize (u := fine L Y) (M := fun _ => X) φ).mpr
      (Eventually.of_forall fun _ => h)
  refine ⟨{ toFun := fun y => (fun t => f t y : Power L X Y)
            inj' := ?_
            map_fun' := ?_
            map_rel' := ?_ }⟩
  · intro a b he
    have ev : ∀ᶠ t in (fine L Y : Filter (Labels L Y)), f t a = f t b := Quotient.exact he
    obtain ⟨t, ht, heq⟩ := ((fine_mem (.eq a b : Fact L Y)).and ev).exists
    exact (hf t _ ht).mp heq
  · intro n g x
    refine Eq.trans ?_ (Ultraproduct.funMap_cast (u := fine L Y)
      (M := fun _ => X) g (fun j t => f t (x j))).symm
    apply Quotient.sound
    exact (fine_mem (.graph g x (funMap g x))).mono fun t ht => ((hf t _ ht).mpr rfl).symm
  · intro n r x
    let M := fun _ : Labels L Y => X
    letI := (fine L Y : Filter (Labels L Y)).productSetoid M
    refine Iff.trans (relMap_quotient_mk' ((fine L Y : Filter (Labels L Y)).productSetoid M)
      r (fun j t => f t (x j))) ?_
    have he := (fine_mem (.rel r x)).mono (fun t ht => hf t _ ht)
    exact ⟨fun hp => eventually_const.mp (Eventually.congr hp he),
      fun hp => he.mono (fun _ hi => hi.mpr hp)⟩

theorem reflect_of_complete [Nonempty X] [Nonempty Y] (e : X ↪[L] Y)
    (same : Same L X Y) (mc : ModelComplete (L.completeTheory X)) : Reflects e := by
  obtain ⟨hK, ⟨j⟩⟩ := into_power same
  letI : Nonempty (Power L X Y) := ⟨j (Classical.arbitrary Y)⟩
  obtain ⟨g,hg⟩ := mc X (Power L X Y) model_completeTheory hK (j.comp e)
  intro n p hp a h
  have hx := upward hp j (e ∘ a) h
  have he : j ∘ (e ∘ a) = g ∘ a := funext fun i => hg (a i)
  rw [he] at hx
  have ht := g.map_boundedFormula p (default : Empty → X) a
  rw [Subsingleton.elim (g ∘ (default : Empty → X)) default] at ht
  exact ht.mp hx

end Stationarity.Maximality
