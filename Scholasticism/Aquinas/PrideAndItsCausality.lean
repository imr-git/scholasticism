import Scholasticism.Aquinas.HumilityAndAspiration

namespace Aquinas.PrideAndItsCausality

/-- II-II.162.1, co.. Pride is identified as an inordinate desire of excellence through the proportion proper to the agent. -/
theorem aspiration_above_ones_due_measure_conflicts_with_right_reason
    {A : Type}
    (exceedsDueExcellence proportionate rightReason : A → Prop)
    (desire : A)
    (excess : exceedsDueExcellence desire)
    (defect : ∀ a, exceedsDueExcellence a → ¬ proportionate a)
    (norm : ∀ a, rightReason a → proportionate a) :
    ¬ rightReason desire := fun h => defect desire excess (norm desire h)

/-- II-II.162.2, co. A finite countermodel distinguishes possible causal influence over every kind of fault from actually causing every occurrence. -/
theorem possible_pride_in_every_kind_does_not_make_every_instance_proud :
    ∃ prideIn : Bool → Bool → Prop,
      (∀ kind, ∃ occasion, prideIn kind occasion) ∧
      ¬ (∀ kind occasion, prideIn kind occasion) :=
  ⟨fun _ occasion => occasion = true, (fun _ => ⟨true, rfl⟩),
   fun h => Bool.noConfusion (h true false)⟩

/-- II-II.162.3, co.. The article uses the irascible appetite broadly for orientation to an arduous good, including an intellectual desire. -/
theorem an_intellectual_desire_of_excellence_can_share_the_arduous_object
    {A : Type}
    (desiresDifficultExcellence broadIrascible bodilyPassion : A → Prop)
    (aspiration : A)
    (objectOfDesire : desiresDifficultExcellence aspiration)
    (genus : ∀ a, desiresDifficultExcellence a → broadIrascible a)
    (intellectual : ¬ bodilyPassion aspiration) :
    ∃ a, broadIrascible a ∧ ¬ bodilyPassion a := ⟨aspiration, genus aspiration objectOfDesire, intellectual⟩

/-- II-II.162.4, co.. One of Gregory’s distinctions concerns claiming to have from oneself a good genuinely possessed but received. -/
theorem a_real_gift_can_be_misjudged_as_to_its_source
    {G : Type}
    (possessed received claimsSelfOrigin : G → Prop)
    (gift : G)
    (reality : possessed gift)
    (origin : received gift)
    (mistaken : claimsSelfOrigin gift) :
    ∃ g, possessed g ∧ received g ∧ claimsSelfOrigin g := ⟨gift, reality, origin, mistaken⟩

/-- II-II.162.5, co.. Aquinas distinguishes a passing movement from the failure of subjection willed in pride properly so called. -/
theorem an_unconsented_proud_movement_lacks_a_condition_of_deliberate_contempt
    {A : Type}
    (proudMovement rationalConsent deliberateContempt : A → Prop)
    (impulse : A)
    (movement : proudMovement impulse)
    (sudden : ¬ rationalConsent impulse)
    (imputation : ∀ a, deliberateContempt a → rationalConsent a) :
    ∃ a, proudMovement a ∧ ¬ deliberateContempt a := ⟨impulse, movement, fun h => sudden (imputation impulse h)⟩

/-- II-II.162.6, co.. Aquinas ranks pride by its direct aversion from divine rule separately from the good to which the appetite turns. -/
theorem the_rank_assigned_to_pride_depends_on_aversion_as_a_formal_principle
    {A : Type}
    (directAversion formallyGrave : A → Prop)
    (pride : A)
    (orientation : directAversion pride)
    (criterion : ∀ a, directAversion a → formallyGrave a) :
    ∃ a, directAversion a ∧ formallyGrave a := ⟨pride, orientation, criterion pride orientation⟩

/-- II-II.162.7, co.. Aquinas calls pride first through what belongs to it in itself, an explanation compatible with another fault occurring first in an individual. -/
theorem priority_in_the_order_of_aversion_is_distinct_from_priority_in_time
    {A : Type}
    (firstByForm firstInTime : A → Prop)
    (cause : A)
    (explanatory : firstByForm cause)
    (temporalDistinction : ¬ firstInTime cause) :
    ¬ (∀ a, firstByForm a → firstInTime a) := fun h => temporalDistinction (h cause explanatory)

/-- II-II.162.8, co.. Gregory’s distinction between a ruler and subordinate vices turns on the different scope of their influence. -/
theorem a_common_influence_can_be_classified_outside_the_list_of_particular_capital_vices
    {V : Type}
    (generallyInfluential listedAsSubordinateCapital : V → Prop)
    (pride : V)
    (wide : generallyInfluential pride)
    (gregorianList : ¬ listedAsSubordinateCapital pride) :
    ∃ v, generallyInfluential v ∧ ¬ listedAsSubordinateCapital v := ⟨pride, wide, gregorianList⟩

end Aquinas.PrideAndItsCausality
