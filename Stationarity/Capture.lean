import Stationarity.Corrected

/-! Reflect an individual canonical filter. The extension may have new
conditions and reals. An old dense set is represented in the extension by
its interpreted code, without assuming its old elements remain dense. -/
open FirstOrder FirstOrder.Language
namespace Stationarity.Maximality
variable {L : Language.{0,0}} {X Y P Q D I B R S : Type}
    [L.Structure X] [L.Structure Y]

/-- A pair of propositions is expressed by one existential formula, with
parameters transported by the specified embedding. -/
def Event (e : X ↪[L] Y) (old new : Prop) : Prop :=
  ∃ (n : ℕ) (p : Matrix L n) (a : Fin n → X), Test p ∧
    (sat p a ↔ old) ∧ (sat p (e ∘ a) ↔ new)

lemma Event.forward {e : X ↪[L] Y} {a b : Prop} (h : Event e a b) (ha : a) : b := by
  obtain ⟨_,_,x,hp,hx,hy⟩ := h
  exact hy.mp (upward hp e x (hx.mpr ha))

lemma Event.back {e : X ↪[L] Y} {a b : Prop} (h : Event e a b)
    (r : Reflects e) (hb : b) : a := by
  obtain ⟨_,_,x,hp,hx,hy⟩ := h
  exact hx.mp (r _ hp x (hy.mpr hb))

/-- P is the carrier of the order. D indexes the required dense sets,
I the old ordinals, B the old subsets to be recovered and R the reals.
'bit' is membership in a partial mark and 'decode' uses the union of marks. -/
structure System (P D I B R : Type) where
  le : P → P → Prop
  dense : D → P → Prop
  bit : P → I → Prop
  decode : (I → Prop) → R → B

namespace System
variable (u : System P D I B R)

def mark (G : P → Prop) (i : I) := ∃ p, G p ∧ u.bit p i

structure Generic (G : P → Prop) : Prop where
  inhabited : ∃ p, G p
  upward : ∀ p q, G p → u.le p q → G q
  directed : ∀ p q, G p → G q → ∃ r, G r ∧ u.le r p ∧ u.le r q
  meets : ∀ d, ∃ p, G p ∧ u.dense d p

def Codes (G : P → Prop) := ∀ b, ∃ r, u.decode (u.mark G) r = b
end System

/-- Only demands involving old labels have to be expressible. -/
structure Presentation (e : X ↪[L] Y) (u : System P D I B R) (v : System Q D I B S)
    (f : P → Q) (G : P → Prop) (J : Q → Prop) (a : I → Prop) : Prop where
  below : ∀ p q, u.le p q → v.le (f p) (f q)
  nonempty : Event e (∃ p, G p) (∃ p, J p)
  member : ∀ p, Event e (G p) (J (f p))
  common : ∀ p q, Event e (∃ r, G r ∧ u.le r p ∧ u.le r q)
    (∃ r, J r ∧ v.le r (f p) ∧ v.le r (f q))
  meet : ∀ d, Event e (∃ p, G p ∧ u.dense d p) (∃ p, J p ∧ v.dense d p)
  bits : ∀ i, Event e (u.mark G i) (v.mark J i)
  coding : ∀ b, Event e (∃ r, u.decode a r = b) (∃ r, v.decode a r = b)

variable {e : X ↪[L] Y} {u : System P D I B R} {v : System Q D I B S}
    {f : P → Q} {G : P → Prop} {J : Q → Prop} {a : I → Prop}

theorem reflect_generic (data : Presentation e u v f G J a) (r : Reflects e)
    (good : v.Generic J) (ma : v.mark J = a) (code : v.Codes J) :
    u.Generic G ∧ u.mark G = a ∧ u.Codes G := by
  have mark : u.mark G = a := by
    rw [← ma]
    exact funext fun i => propext ⟨(data.bits i).forward, (data.bits i).back r⟩
  refine ⟨⟨data.nonempty.back r good.inhabited, ?_, ?_,
    fun d => (data.meet d).back r (good.meets d)⟩, mark, ?_⟩
  · intro p q hp hpq
    exact (data.member q).back r
      (good.upward _ _ ((data.member p).forward hp) (data.below p q hpq))
  · intro p q hp hq
    exact (data.common p q).back r
      (good.directed _ _ ((data.member p).forward hp) ((data.member q).forward hq))
  · intro b
    rw [mark]
    apply (data.coding b).back r
    rw [← ma]
    exact code b

/-- Single-filter version of corrected56. The power set in the set-theoretic
application is represented by B. The coverage field follows there since a
generic extension contains its filter, its union of marks and all old reals. -/
theorem corrected56_filter [Nonempty X] [Nonempty Y] (same : Same L X Y)
    (data : Presentation e u v f G J a) (good : v.Generic J)
    (ma : v.mark J = a) (code : v.Codes J)
    (covers : (P → Prop) → Prop)
    (coverage : ∀ g, u.Generic g → u.Codes g → covers g)
    (transfer : ∀ g, u.Generic g → covers g →
      ∃ C T : Type, Nonempty (Reading L X C T)) :
    (∃ g, u.Generic g ∧ covers g) ↔ ModelComplete (L.completeTheory X) := by
  constructor
  · rintro ⟨g,hg,hc⟩
    obtain ⟨_,_,⟨reader⟩⟩ := transfer g hg hc
    exact model_complete (reading_certificates reader)
  · intro mc
    obtain ⟨hg,_,hc⟩ := reflect_generic data (reflect_of_complete e same mc) good ma code
    exact ⟨G,hg,coverage G hg hc⟩

end Stationarity.Maximality
