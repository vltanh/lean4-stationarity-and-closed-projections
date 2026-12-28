import Stationarity.Unary
import Stationarity.Boundary
import Stationarity.Capture

/-! Specializations to the unary ideal predicate and to countable tests.
The external hypothesis is universal invariance in a club extension,
with the restricted structure embedded in it. -/

open Filter FirstOrder FirstOrder.Language
namespace Stationarity
variable {L : Language.{0,0}} {H I Ω J : Type} {A : Frame L H Ω J}
    {D : Filter Ω} {S : I → Set Ω} {E : L.Relations 2} {N : L.Relations 1}

lemma complements [Nontrivial I] (hd : Pairwise (Function.onFun Disjoint S))
    (hp : ∀ i, Pos D (S i)) (i : I) : Pos D (S i)ᶜ := by
  obtain ⟨j, h⟩ := exists_ne i
  exact Frequently.mono (hp j) fun _ hx hy => Set.disjoint_left.mp (hd h) hx hy

theorem finite_tests [Infinite I] [Finite J] (C : Family A E N S)
    (ext : ClubExtensions A D) (hd : Pairwise (Function.onFun Disjoint S))
    (hp : ∀ i, Pos D (S i)) :
    ¬ModelComplete (L.completeTheory (View A (Pos D))) := by
  letI : Nonempty H := ⟨C.name⟩
  exact not_modelComplete C (restriction_of_extensions ext) hd hp
    (complements hd hp) (avoids_finite I J)

theorem countable_tests [Uncountable I] [Countable J] (C : Family A E N S)
    (ext : ClubExtensions A D) (hd : Pairwise (Function.onFun Disjoint S))
    (hp : ∀ i, Pos D (S i)) :
    ¬ModelComplete (L.completeTheory (View A (Pos D))) := by
  letI : Nonempty H := ⟨C.name⟩
  exact not_modelComplete C (restriction_of_extensions ext) hd hp
    (complements hd hp) (avoids_countable I J)

end Stationarity
