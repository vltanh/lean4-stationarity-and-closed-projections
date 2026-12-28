import Stationarity.Transfer

/-! Existential certificates and Π₂ maximality in an arbitrary first-order
language. All variables here are finite tuples. Conjunction and disjunction
of existential tests abbreviate the usual prenex tests on nonempty models. -/
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace Stationarity.Maximality
variable {L : Language.{0,0}} {n : ℕ} {X Y Z : Type}
    [L.Structure X] [L.Structure Y] [L.Structure Z]

abbrev Matrix (L : Language.{0,0}) (n : ℕ) := L.BoundedFormula Empty n

inductive Test : {n : ℕ} → Matrix L n → Prop
  | qf {n} {p : Matrix L n} : p.IsQF → Test p
  | both {n} {p q : Matrix L n} : Test p → Test q → Test (p ⊓ q)
  | either {n} {p q : Matrix L n} : Test p → Test q → Test (p ⊔ q)
  | existsLast {n} {p : Matrix L (n+1)} : Test p → Test p.ex

abbrev sat (p : Matrix L n) (a : Fin n → X) := p.Realize default a

def Has (X : Type) [L.Structure X] (p : Matrix L n) := ∃ a : Fin n → X, sat p a
def All (X : Type) [L.Structure X] (p : Matrix L n) := ∀ a : Fin n → X, sat p a

def Same (L : Language.{0,0}) (X Y : Type) [L.Structure X] [L.Structure Y] :=
  ∀ {n} (p : Matrix L n), Test p → (Has X p ↔ Has Y p)

def Reflects (e : X ↪[L] Y) :=
  ∀ {n} (p : Matrix L n), Test p → ∀ a, sat p (e ∘ a) → sat p a

def Certificates (L : Language.{0,0}) (X : Type) [L.Structure X] :=
  ∀ {n} (p : Matrix L n), Test p → ∃ q : Matrix L n, Test q ∧
    ∀ a : Fin n → X, sat q a ↔ ¬sat p a

lemma upward {p : Matrix L n} (h : Test p) (e : X ↪[L] Y) (a : Fin n → X) :
    sat p a → sat p (e ∘ a) := by
  induction h with
  | qf h =>
    have r := h.realize_embedding e (v := (default : Empty → X)) (xs := a)
    rw [Subsingleton.elim (e ∘ (default : Empty → X)) default] at r
    exact r.mpr
  | both _ _ ih ik => exact fun hp =>
      BoundedFormula.realize_inf.mpr ((BoundedFormula.realize_inf.mp hp).imp (ih a) (ik a))
  | either _ _ ih ik => exact fun hp =>
      BoundedFormula.realize_sup.mpr ((BoundedFormula.realize_sup.mp hp).imp (ih a) (ik a))
  | existsLast _ ih =>
    intro hp
    obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.mp hp
    apply BoundedFormula.realize_ex.mpr
    refine ⟨e x, ?_⟩
    simpa only [sat, Fin.comp_snoc] using ih _ hx

lemma incompatible (same : Same L X Y) {p q : Matrix L n} (hp : Test p) (hq : Test q)
    (disj : ∀ a : Fin n → Y, sat q a ↔ ¬sat p a) :
    ∀ a : Fin n → X, sat q a → ¬sat p a := by
  intro a ha hb
  obtain ⟨b, h⟩ := (same _ (hp.both hq)).mp ⟨a, BoundedFormula.realize_inf.mpr ⟨hb,ha⟩⟩
  exact (disj b).mp (BoundedFormula.realize_inf.mp h).2 (BoundedFormula.realize_inf.mp h).1

theorem certificates_of_reflection {e : X ↪[L] Y} (reflect : Reflects e)
    (same : Same L X Y) (cert : Certificates L Y) : Certificates L X := by
  intro n p hp
  obtain ⟨q, hq, h⟩ := cert p hp
  exact ⟨q,hq,fun a => ⟨incompatible same hp hq h a, fun ha =>
    reflect _ hq a ((h _).mpr (fun k => ha (reflect _ hp a k)))⟩⟩

/-- Boolean combinations of existential sentences are determined by Same.
A failed Π₂ assertion has a witness to its existential obstruction. -/
theorem consistency_sound (cert : Certificates L X) (same : Same L X Y)
    {p : Matrix L n} (hp : Test p) (hy : All Y p) : All X p := by
  obtain ⟨q,hq,h⟩ := cert p hp
  intro a
  by_contra hn
  obtain ⟨b,hb⟩ := (same _ hq).mp ⟨a, (h a).mpr hn⟩
  obtain ⟨c,hc⟩ := (same _ (hp.both hq)).mpr
    ⟨b, BoundedFormula.realize_inf.mpr ⟨hy b, hb⟩⟩
  exact (h c).mp (BoundedFormula.realize_inf.mp hc).2 (BoundedFormula.realize_inf.mp hc).1

def PiTwoIn (L : Language.{0,0}) (Y X : Type) [L.Structure Y] [L.Structure X] :=
  ∀ {n} (p : Matrix L n), Test p → All Y p → All X p

theorem certificates_of_piTwo (cert : Certificates L Y) (same : Same L X Y)
    (pi : PiTwoIn L Y X) : Certificates L X := by
  intro n p hp
  obtain ⟨q,hq,h⟩ := cert p hp
  have cover : All Y (p ⊔ q) := fun b => BoundedFormula.realize_sup.mpr
    ((Classical.em (sat p b)).imp id (h b).mpr)
  exact ⟨q,hq,fun a => ⟨incompatible same hp hq h a, fun ha =>
    (BoundedFormula.realize_sup.mp (pi _ (hp.either hq) cover a)).resolve_left ha⟩⟩

/-- Eliminate arbitrary formulas using complements for existential tests. -/
theorem eliminate (cert : Certificates L X) (p : Matrix L n) :
    ∃ q : Matrix L n, Test q ∧ ∀ a : Fin n → X, sat q a ↔ sat p a := by
  classical
  induction p with
  | falsum => exact ⟨_, .qf .falsum, fun _ => Iff.rfl⟩
  | equal t u => exact ⟨_, .qf (BoundedFormula.IsAtomic.equal t u).isQF, fun _ => Iff.rfl⟩
  | rel r t => exact ⟨_, .qf (BoundedFormula.IsAtomic.rel r t).isQF, fun _ => Iff.rfl⟩
  | imp p q ih ik =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ik
    obtain ⟨c,hc,ec⟩ := cert a ha
    refine ⟨_,hc.either hb,fun x => ?_⟩
    rw [sat, BoundedFormula.realize_sup, sat, BoundedFormula.realize_imp]
    exact ((ec x).or (eb x)).trans (((not_congr (ea x)).or Iff.rfl).trans imp_iff_not_or.symm)
  | all p ih =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := cert a ha
    obtain ⟨c,hc,ec⟩ := cert _ hb.existsLast
    refine ⟨c,hc,fun x => (ec x).trans ?_⟩
    simp only [sat, BoundedFormula.realize_ex, BoundedFormula.realize_all, not_exists]
    exact forall_congr' (fun y => (not_congr ((eb _).trans (not_congr (ea _)))).trans not_not)

lemma transfer_iff (hy : Y ⊨ L.completeTheory X) {p q : Matrix L n}
    (eq : ∀ a : Fin n → X, sat p a ↔ sat q a) :
    ∀ b : Fin n → Y, sat p b ↔ sat q b := by
  have h : X ⊨ (p ⇔ q).alls :=
    BoundedFormula.realize_alls.mpr fun a => BoundedFormula.realize_iff.mpr (eq a)
  have k : Y ⊨ (p ⇔ q).alls := hy.realize_of_mem _ h
  exact fun b => BoundedFormula.realize_iff.mp (BoundedFormula.realize_alls.mp k b)

lemma map_matrix (cert : Certificates L X) (hy : Y ⊨ L.completeTheory X)
    (hz : Z ⊨ L.completeTheory X) (e : Y ↪[L] Z) (p : Matrix L n) (a : Fin n → Y) :
    sat p (e ∘ a) ↔ sat p a := by
  obtain ⟨q,hq,eq⟩ := eliminate cert p
  obtain ⟨r,hr,er⟩ := eliminate cert (∼p)
  refine ⟨fun h => ?_, fun h =>
    (transfer_iff hz eq _).mp (upward hq e a ((transfer_iff hy eq _).mpr h))⟩
  by_contra hn
  have neg := (transfer_iff hy er a).mpr (BoundedFormula.realize_not.mpr hn)
  exact (BoundedFormula.realize_not.mp ((transfer_iff hz er _).mp (upward hr e a neg))) h

lemma vars_to_matrix (p : L.Formula (Fin n)) (a : Fin n → X) :
    sat (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) p) a ↔ p.Realize a := by
  rw [sat, BoundedFormula.realize_relabel, Formula.Realize]
  rw [Subsingleton.elim (a ∘ Fin.natAdd n : Fin 0 → X) default]
  rfl

theorem model_complete (cert : Certificates L X) :
    ModelComplete (L.completeTheory X) := by
  intro Y Z _ _ _ _ hy hz e
  refine ⟨⟨e, ?_⟩,fun _ => rfl⟩
  intro n p a
  exact (vars_to_matrix p _).symm.trans
    ((map_matrix cert hy hz e _ a).trans (vars_to_matrix p a))

end Stationarity.Maximality
