import Stationarity.Comparison

/-! Model-theoretic implications for the repaired assertions. 'Possible'
ranges over worlds in one fixed signature. It need not be closed under
extensions. The distinguished good world supplies existential certificates. -/

open FirstOrder FirstOrder.Language
namespace Stationarity.Maximality
variable {L : Language.{0,0}} {X Y Z : Type}
    [L.Structure X] [L.Structure Y] [L.Structure Z]

def Consistent (L : Language.{0,0}) (X : Type) [L.Structure X] {n}
    (p : Matrix L n) :=
  ∃ (K : Type) (_ : L.Structure K) (_ : Nonempty K), Same L X K ∧ All K p

def ConsistencyTest (L : Language.{0,0}) (X : Type) [L.Structure X] :=
  ∀ {n} (p : Matrix L n), Test p → (All X p ↔ Consistent L X p)

abbrev Worlds (L : Language.{0,0}) := (K : Type) → L.Structure K → Prop

def ForcingTest (L : Language.{0,0}) (X : Type) [L.Structure X] (W : Worlds L) :=
  ∀ {n} (p : Matrix L n), Test p → (All X p ↔
    ∃ (K : Type) (s : L.Structure K) (_ : Nonempty K), W K s ∧ All K p)

lemma reflexive (L : Language.{0,0}) (X : Type) [L.Structure X] : Same L X X :=
  fun _ _ => Iff.rfl

/-- The Π₂ tests use actual first-order formulas, including their finite
tuples of bound variables. Same is agreement on existential sentences. -/
theorem corrected912 [Nonempty X] [Nonempty Y]
    (e : X ↪[L] Y) (W : Worlds L)
    (ground : W X inferInstance) (good : W Y inferInstance)
    (invariant : ∀ (K : Type) (s : L.Structure K), W K s → Same L X K)
    (cert : Certificates L Y) :
    (Reflects e ↔ ModelComplete (L.completeTheory X)) ∧
    (Reflects e ↔ ConsistencyTest L X) ∧
    (Reflects e ↔ ForcingTest L X W) ∧
    (Reflects e ↔ ∀ (K : Type) [L.Structure K] [Nonempty K], Same L X K →
      ∀ j : X ↪[L] K, Reflects j) := by
  have same : Same L X Y := fun p hp => invariant _ _ good p hp
  have mc : Reflects e ↔ ModelComplete (L.completeTheory X) :=
    ⟨fun r => model_complete (certificates_of_reflection r same cert),
      reflect_of_complete e same⟩
  refine ⟨mc, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intro r n p hp
    refine ⟨fun h => ⟨X, inferInstance, inferInstance, reflexive _ _, h⟩, ?_⟩
    rintro ⟨K, s, _, hK, hk⟩
    exact consistency_sound (certificates_of_reflection r same cert) hK hp hk
  · intro test
    have pi : PiTwoIn L Y X := fun p hp hy =>
      (test p hp).mpr ⟨Y, inferInstance, inferInstance, same, hy⟩
    intro n p hp a
    exact mc.mpr (model_complete (certificates_of_piTwo cert same pi)) p hp a
  · intro r n p hp
    refine ⟨fun h => ⟨X, inferInstance, inferInstance, ground, h⟩, ?_⟩
    rintro ⟨K,s,_,wk,hk⟩
    exact consistency_sound (certificates_of_reflection r same cert) (invariant _ s wk) hp hk
  · intro test
    have pi : PiTwoIn L Y X := fun p hp hy =>
      (test p hp).mpr ⟨Y, inferInstance, inferInstance, good, hy⟩
    intro n p hp a
    exact mc.mpr (model_complete (certificates_of_piTwo cert same pi)) p hp a
  · intro r K _ _ hK j
    exact reflect_of_complete j hK (mc.mp r)
  · intro r
    exact r Y same e

/-- A condition forces failure of a test on the decoded tuple. The forcing
truth lemma applies to each generic used for decoding. The final field
expresses the availability of a real predicate for the set of conditions,
together with existential verification of the iteration and decoding. -/
structure Reading (L : Language.{0,0}) (X : Type) [L.Structure X] (P Code : Type) where
  decodes : ∀ {n}, Code → (Fin n → X) → Prop
  generic : Code → P → Prop
  forcesFailure : ∀ {n}, Matrix L n → P → Prop
  total : ∀ {n} (x : Fin n → X), ∃ a, decodes a x
  truth : ∀ {n} (p : Matrix L n), Test p → ∀ a x, decodes a x →
    (¬sat p x ↔ ∃ b, generic a b ∧ forcesFailure p b)
  express : ∀ {n} (p : Matrix L n), Test p → ∃ q : Matrix L n, Test q ∧
    ∀ x, sat q x ↔ ∃ a b, decodes a x ∧ generic a b ∧ forcesFailure p b

theorem reading_certificates {P Code : Type} (r : Reading L X P Code) : Certificates L X := by
  intro n p hp
  obtain ⟨q,hq,h⟩ := r.express p hp
  refine ⟨q,hq,fun x => (h x).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,b,ha,hb,hf⟩
    exact (r.truth p hp a x ha).mpr ⟨b,hb,hf⟩
  · intro hn
    obtain ⟨a,ha⟩ := r.total x
    obtain ⟨b,hb,hf⟩ := (r.truth p hp a x ha).mp hn
    exact ⟨a,b,ha,hb,hf⟩

/-- The set-theoretic inputs are transfer of the reading scheme to the
capturing world and extraction of a capturing filter from SSP reflection.
The precipitousness conjunct can be retained on both sides. -/
theorem corrected56 [Nonempty X] [Nonempty Y] (e : X ↪[L] Y)
    (same : Same L X Y) (capture precipitous : Prop)
    (transfer : capture → ∃ P Code : Type, Nonempty (Reading L X P Code))
    (extract : Reflects e → capture) :
    (precipitous ∧ capture) ↔ (precipitous ∧ ModelComplete (L.completeTheory X)) := by
  constructor
  · rintro ⟨prec, cap⟩
    obtain ⟨_, _, ⟨r⟩⟩ := transfer cap
    exact ⟨prec, model_complete (reading_certificates r)⟩
  · exact fun h => ⟨h.1, extract (reflect_of_complete e same h.2)⟩

end Stationarity.Maximality
