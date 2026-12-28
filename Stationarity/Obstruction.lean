import Stationarity.Diagram

/-! From finite atomic realization to an explicit non-elementary embedding
between models of the same complete theory. -/

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace Stationarity
variable {L : Language.{0,0}} {H I Ω J : Type}

/-- Atomic diagrams in relational form, with graph equations for terms. -/
inductive Fact (L : Language.{0,0}) (H : Type) where
  | eq (x y : H)
  | graph {n} (g : L.Functions n) (x : Fin n → H) (y : H)
  | rel {n} (r : L.Relations n) (x : Fin n → H)

variable (A : Frame L H Ω J) (D : Filter Ω)

def holds (P : Set Ω → Prop) (f : H → H) : Fact L H → Prop
  | .eq x y => f x = f y
  | .graph g x y => A.ops g (f ∘ x) = f y
  | .rel r x => A.rel r (f ∘ x) P

/-- The set-theoretic input. Every finite signed diagram of a restriction
is realizable in the ground structure. Only the finitely many labels in
the diagram constrain f. No parameters of size aleph-one are fixed. -/
def RestrictionLaw : Prop :=
  ∀ B, Pos D B → ∀ t : Finset (Fact L H), ∃ f : H → H,
    ∀ a ∈ t, holds A (Pos D) f a ↔ holds A (restrictPos D B) id a

/-- An actual set of the structure having exactly the specified members,
each tested by the ideal predicate. -/
structure Family (E : L.Relations 2) (N : L.Relations 1) (S : I → Set Ω) where
  name : H
  row : I → H
  members : ∀ y P, A.rel E ![y,name] P ↔ ∃ i, y = row i
  ideal : ∀ i P, A.rel N ![row i] P ↔ ¬P (S i)

variable {A D} {E : L.Relations 2} {N : L.Relations 1} {S : I → Set Ω}

lemma stable (A : Frame L H Ω J) (D : Filter Ω)
    (hd : Pairwise (Function.onFun Disjoint S)) {u : Ultrafilter I} (hu : Avoids u J)
    (a : Fact L H) :
    ∀ᶠ i in (u : Filter I), holds A (restrictPos D (S i)ᶜ) id a ↔ holds A (Pos D) id a := by
  cases a with
  | eq | graph => exact Eventually.of_forall fun _ => Iff.rfl
  | rel r x =>
    obtain ⟨t, ht⟩ := A.small r x
    exact (typical hu hd D t).mono fun _ hi => ht _ _ hi

private lemma map_two {K : Type} (f : H → K) (x y : H) : f ∘ ![x,y] = ![f x, f y] := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

private lemma map_one {K : Type} (f : H → K) (x : H) : f ∘ ![x] = ![f x] := by
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

lemma moves (C : Family A E N S) (law : RestrictionLaw A D)
    (hd : Pairwise (Function.onFun Disjoint S)) (hc : ∀ i, Pos D (S i)ᶜ)
    {u : Ultrafilter I} (hu : Avoids u J) (t : Finset (Fact L H)) :
    ∃ f : H → H, (∀ a ∈ t, holds A (Pos D) f a ↔ holds A (Pos D) id a) ∧
      (bad E N).Realize (fun _ => (⟨f C.name⟩ : View A (Pos D))) := by
  classical
  have many : ∀ᶠ i in (u : Filter I), ∀ a ∈ t,
      holds A (restrictPos D (S i)ᶜ) id a ↔ holds A (Pos D) id a :=
    (eventually_all_finset t).mpr (fun a _ => stable A D hd hu a)
  obtain ⟨i, hi⟩ := many.exists
  let e : Fact L H := .rel E ![C.row i, C.name]
  let n : Fact L H := .rel N ![C.row i]
  obtain ⟨f, hf⟩ := law _ (hc i) (insert e (insert n t))
  refine ⟨f, fun a ha => (hf a (by simp [ha])).trans (hi a ha), ?_⟩
  have he := hf e (by simp)
  have hn := hf n (by simp)
  simp only [e, n, holds, map_two, map_one, id_eq, C.members, C.ideal] at he hn
  apply (bad_realize E N _).mpr
  refine ⟨⟨f (C.row i)⟩, ?_, ?_⟩
  · change A.rel E (View.val ∘ ![(⟨f (C.row i)⟩ : View A (Pos D)), ⟨f C.name⟩]) (Pos D)
    rw [map_two]
    exact he.mpr ⟨i,rfl⟩
  · change A.rel N (View.val ∘ ![(⟨f (C.row i)⟩ : View A (Pos D))]) (Pos D)
    rw [map_one]
    exact hn.mpr (cut_fails D _)

lemma ground (C : Family A E N S) (hp : ∀ i, Pos D (S i)) :
    ¬(bad E N).Realize (fun _ => (⟨C.name⟩ : View A (Pos D))) := by
  rw [bad_realize]
  rintro ⟨⟨y⟩, hy, hn⟩
  change A.rel E (View.val ∘ ![(⟨y⟩ : View A (Pos D)), ⟨C.name⟩]) (Pos D) at hy
  change A.rel N (View.val ∘ ![(⟨y⟩ : View A (Pos D))]) (Pos D) at hn
  rw [map_two, C.members] at hy
  rw [map_one] at hn
  obtain ⟨i, h⟩ := hy
  change y = C.row i at h
  subst y
  exact (C.ideal i _).mp hn (hp i)

abbrev Labels (L : Language.{0,0}) (H : Type) := Finset (Fact L H)
noncomputable def fine (L : Language.{0,0}) (H : Type) : Ultrafilter (Labels L H) := by
  classical
  exact Ultrafilter.of atTop

theorem fine_mem (a : Fact L H) : ∀ᶠ t in (fine L H : Filter (Labels L H)), a ∈ t := by
  classical
  apply Eventually.filter_mono (Ultrafilter.of_le atTop)
  exact (eventually_ge_atTop ({a} : Finset _)).mono fun _ h => h (Finset.mem_singleton_self a)

abbrev power (A : Frame L H Ω J) (D : Filter Ω) :=
  (fine L H : Filter (Labels L H)).Product (fun _ => View A (Pos D))

def liftDiagram (A : Frame L H Ω J) (D : Filter Ω) (f : Labels L H → H → H)
    (ok : ∀ t, ∀ a ∈ t, holds A (Pos D) (f t) a ↔ holds A (Pos D) id a) :
    View A (Pos D) ↪[L] power A D where
  toFun x := (fun t => (⟨f t x.val⟩ : View A (Pos D)) : power A D)
  inj' := by
    intro x y h
    have ev : ∀ᶠ t in (fine L H : Filter (Labels L H)),
        (⟨f t x.val⟩ : View A (Pos D)) = ⟨f t y.val⟩ := Quotient.exact h
    obtain ⟨t, ht, he⟩ := ((fine_mem (.eq x.val y.val : Fact L H)).and ev).exists
    have heq : x.val = y.val := (ok t _ ht).mp (congrArg View.val he)
    exact congrArg View.mk heq
  map_fun' := by
    intro n g x
    let z := View.val ∘ x
    refine Eq.trans ?_ (Ultraproduct.funMap_cast (u := fine L H)
      (M := fun _ => View A (Pos D)) g (fun j t => ⟨f t (z j)⟩)).symm
    apply Quotient.sound
    exact (fine_mem (.graph g z (A.ops g z))).mono fun t ht =>
      congrArg View.mk ((ok t _ ht).mpr rfl).symm
  map_rel' := by
    intro n r x
    let z := View.val ∘ x
    let M := fun _ : Labels L H => View A (Pos D)
    letI := (fine L H : Filter (Labels L H)).productSetoid M
    refine Iff.trans (relMap_quotient_mk' ((fine L H : Filter (Labels L H)).productSetoid M)
      r (fun j t => (⟨f t (z j)⟩ : M t))) ?_
    have he := (fine_mem (.rel r z)).mono (fun t ht => ok t _ ht)
    exact ⟨fun hp => eventually_const.mp (Eventually.congr hp he),
      fun hp => he.mono (fun _ hi => hi.mpr hp)⟩

/-- The target satisfies the *complete* theory. -/
theorem same_theory (A : Frame L H Ω J) (D : Filter Ω) [Nonempty H] :
    power A D ⊨ L.completeTheory (View A (Pos D)) := by
  letI : Nonempty (View A (Pos D)) := ⟨⟨Classical.arbitrary H⟩⟩
  constructor
  intro φ h
  exact (Ultraproduct.sentence_realize (u := fine L H) (M := fun _ => View A (Pos D))
    φ).mpr (Eventually.of_forall fun _ => h)

theorem obstruction (C : Family A E N S) (law : RestrictionLaw A D)
    (hd : Pairwise (Function.onFun Disjoint S)) (hp : ∀ i, Pos D (S i))
    (hc : ∀ i, Pos D (S i)ᶜ) (hu : ∃ u : Ultrafilter I, Avoids u J) :
    power A D ⊨ L.completeTheory (View A (Pos D)) ∧
    ∃ e : View A (Pos D) ↪[L] power A D, (bad E N).IsExistential ∧
      (bad E N).Realize (fun _ => e ⟨C.name⟩) ∧
      ¬(bad E N).Realize (fun _ => (⟨C.name⟩ : View A (Pos D))) := by
  letI : Nonempty H := ⟨C.name⟩
  letI : Nonempty (View A (Pos D)) := ⟨⟨C.name⟩⟩
  obtain ⟨u, hu⟩ := hu
  choose f ok good using moves C law hd hc hu
  refine ⟨same_theory A D, liftDiagram A D f ok, bad_existential E N, ?_, ground C hp⟩
  exact (Ultraproduct.realize_formula_cast (u := fine L H) (M := fun _ => View A (Pos D))
    (bad E N) (fun _ t => ⟨f t C.name⟩)).mpr (Eventually.of_forall good)

/-- All embeddings of nonempty models are elementary, for small structures.
Failure even at this one universe precludes full model completeness. -/
def ModelComplete (T : L.Theory) : Prop :=
  ∀ (M K : Type) [L.Structure M] [L.Structure K] [Nonempty M] [Nonempty K],
    M ⊨ T → K ⊨ T → ∀ e : M ↪[L] K, ∃ g : M ↪ₑ[L] K, ∀ x, e x = g x

theorem not_modelComplete (C : Family A E N S) (law : RestrictionLaw A D)
    (hd : Pairwise (Function.onFun Disjoint S)) (hp : ∀ i, Pos D (S i))
    (hc : ∀ i, Pos D (S i)ᶜ) (hu : ∃ u : Ultrafilter I, Avoids u J) :
    ¬ModelComplete (L.completeTheory (View A (Pos D))) := by
  intro h
  letI : Nonempty (View A (Pos D)) := ⟨⟨C.name⟩⟩
  obtain ⟨hK, e, _, yes, no⟩ := obstruction C law hd hp hc hu
  letI : Nonempty (power A D) := ⟨e ⟨C.name⟩⟩
  obtain ⟨g, hg⟩ := h (View A (Pos D)) (power A D) model_completeTheory hK e
  simp only [hg] at yes
  exact no ((g.map_formula (bad E N) (fun _ => ⟨C.name⟩)).mp yes)

end Stationarity
