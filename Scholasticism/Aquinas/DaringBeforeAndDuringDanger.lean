import Scholasticism.Aquinas.MoralAnger
import Scholasticism.Aquinas.TheUnequalSignsOfFear

namespace Aquinas.DaringBeforeAndDuringDanger

/-- In the first explanation a person may overlook a difficulty at the outset.
The comparison concerns encountering this difficulty for the first time,
not a claim that prudence foresees every possible event. -/
theorem an_unforeseen_obstacle_can_reverse_the_initial_appearance_of_readiness
    {P : Type} (hasty steady : P) (missed considered surprised persists quick : P → Prop)
    (unseen : missed hasty) (examined : considered steady)
    (start : quick hasty ∧ ¬ quick steady) (unexpected : ∀ p, missed p → surprised p)
    (anticipated : ∀ p, considered p → ¬ surprised p) (holds : ∀ p, considered p → persists p)
    (retreat : surprised hasty → ¬ persists hasty) :
    (quick hasty ∧ ¬ persists hasty) ∧ (¬ quick steady ∧ persists steady) ∧
    ¬ (∀ p, quick p → persists p) := by
  have result := MoralDaring.surprise_distinguishes_rashness_from_fortitude missed considered surprised persists
    hasty steady unseen examined unexpected anticipated holds
  have falters := retreat result.1
  exact ⟨⟨start.1,falters⟩,⟨start.2,result.2.2⟩,fun all => falters (all hasty start.1)⟩

/-- The second explanation depends on what the person still wills. The
outcome can be uncertain for both people, while one still wills the good
for which an appropriate difficulty is borne. -/
theorem the_good_of_virtue_can_supply_a_reason_to_persist_after_expectations_change
    {T : Type} (early late : T) (expects willsGood hastyActs steadyActs : T → Prop)
    (first : expects early) (change : ¬ expects late) (ongoing : ∀ t, willsGood t)
    (onlyGround : ∀ t, hastyActs t ↔ expects t) (choice : ∀ t, willsGood t → steadyActs t) :
    (hastyActs early ∧ steadyActs early) ∧ (¬ hastyActs late ∧ steadyActs late) ∧ early ≠ late := by
  exact ⟨⟨(onlyGround early).mpr first,choice early (ongoing early)⟩,
    ⟨fun act => change ((onlyGround late).mp act),choice late (ongoing late)⟩,
    fun eq => change (eq ▸ first)⟩

/-- The first reply assigns distinct destinations to a reported withdrawal
of warmth. The same visible trembling is compatible with either route. -/
theorem an_initial_tremor_can_be_shared_by_the_bold_and_the_fearful
    {P : Type} (bold fearful : P) (towardHeart towardLower shakes : P → Prop)
    (first : towardHeart bold ∧ ¬ towardLower bold) (other : towardLower fearful ∧ ¬ towardHeart fearful)
    (fromHeart : ∀ p, towardHeart p → shakes p) (fromLower : ∀ p, towardLower p → shakes p) :
    (shakes bold ∧ shakes fearful) ∧ ¬ (∀ p, shakes p → towardHeart p) ∧
      ¬ (∀ p, shakes p → towardLower p) := by
  have sign := TheUnequalSignsOfFear.alternative_causes_of_a_bodily_sign_preclude_an_inference_to_one_route_from_the_sign_alone
    bold fearful towardHeart towardLower shakes first.1 other fromHeart fromLower
  exact ⟨sign.1,sign.2,fun all => first.2 (all bold sign.1.1)⟩

def measureOfDaring (limit difficulty : Nat) : Nat :=
  if difficulty ≤ limit then difficulty else 0

/-- Daring can be counted greater when a harder danger is actually faced.
Whether approach continues is a separate question: beyond the subject's
estimated power the necessary hope can disappear. The numbers model only
the distinction, and are not measurements proposed by Aquinas. -/
theorem a_more_difficult_object_can_measure_greater_daring_where_daring_still_occurs
    (limit : Nat) (nonzero : 0 < limit) :
    (∀ a b : Nat, a < b → b ≤ limit → measureOfDaring limit a < measureOfDaring limit b) ∧
    (0 < measureOfDaring limit limit ∧ measureOfDaring limit (limit + 1) = 0) ∧
    ¬ (∀ a b : Nat, a < b → measureOfDaring limit a ≤ measureOfDaring limit b) := by
  have small : ∀ a b : Nat, a < b → b ≤ limit → measureOfDaring limit a < measureOfDaring limit b := by
    intro a b less within
    have ha := Nat.le_trans (Nat.le_of_lt less) within
    simpa [measureOfDaring,ha,within] using less
  have before : measureOfDaring limit limit = limit := by simp [measureOfDaring]
  have after : measureOfDaring limit (limit + 1) = 0 := by simp [measureOfDaring]
  refine ⟨small,⟨before.symm ▸ nonzero,after⟩,?_⟩
  intro all
  have impossible := all limit (limit+1) (Nat.lt_succ_self limit)
  omega

/-- The last reply in I-II.45 refers the reader to I-II.46.1. The angry
case is conditioned on hope of redress. A second injured person can grieve
without this hope, and the conditional increase then yields no increase
of daring from anger in that case. -/
theorem a_wound_can_arouse_grief_without_the_anger_that_would_increase_daring
    {P : Type} (one other : P) (hurt grieves angry hopes raised : P → Prop)
    (injury : hurt one ∧ hurt other) (response : angry one)
    (grief : ∀ p, hurt p → grieves p) (needsHope : ∀ p, angry p → hopes p)
    (lost : ¬ hopes other) (effect : ∀ p, angry p → raised p) :
    (hurt one ∧ hopes one ∧ raised one) ∧ (grieves other ∧ ¬ angry other) ∧
    ¬ (∀ p, hurt p → angry p) := by
  have exclusion := MoralAnger.anger_requires_grief_and_prospective_redress hurt grieves angry hopes
    other injury.2 grief needsHope lost
  exact ⟨⟨injury.1,needsHope one response,effect one response⟩,exclusion,
    fun all => exclusion.2 (all other injury.2)⟩

end Aquinas.DaringBeforeAndDuringDanger
