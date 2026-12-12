import Scholasticism.Aquinas.AnInjuryRememberedAndASecondOccasionOfAnger
import Scholasticism.Aquinas.WhatAngerHearsFromReason

import Scholasticism.Aquinas.HumanKnowledge

namespace Aquinas.TheTroubledEyeAndTheOpenlyAngryPerson

/-- The organ-independent act is distinguished from its exercise with sensory
assistance. The anger and its outward signs come from the preceding article. -/
theorem an_organ_independent_intellect_can_be_impeded_in_exercise_through_disordered_sensory_assistance
    {E : Type} (angry pressed pursues vehement heat outward sensesImpeded judgesFreely usesOrgan : E → Prop)
    (e : E) (passion : angry e) (present : ∀ x, angry x → pressed x)
    (redress : ∀ x, angry x → pursues x) (force : ∀ x, pressed x → vehement x)
    (body : ∀ x, pursues x → vehement x → heat x) (signs : ∀ x, heat x → outward x)
    (organs : ∀ x, heat x → sensesImpeded x) (needs : ∀ x, judgesFreely x → ¬ sensesImpeded x)
    (properAct : ¬ usesOrgan e) :
    (outward e ∧ ¬ judgesFreely e) ∧ ¬ usesOrgan e ∧ ¬ (∀ x, ¬ judgesFreely x → usesOrgan x) := by
  have disturbance := AnInjuryRememberedAndASecondOccasionOfAnger.a_present_wrong_can_explain_the_bodily_heat_of_a_vehement_pursuit_of_redress
    angry pressed pursues vehement heat outward e passion present redress force body signs
  have hindered := MoralAngerEffects.anger_can_disturb_judgment_indirectly heat sensesImpeded judgesFreely
    e disturbance.1 organs needs
  exact ⟨⟨disturbance.2, hindered⟩, properAct, fun h => properAct (h e hindered)⟩

/-- Recognition of a wrong can initiate the appetitive motion. The material
disturbance can then outrun the judgment about how far to go. -/
theorem the_comparison_that_initiates_anger_can_coexist_with_an_unfinished_judgment_about_measure
    {E : Type} (e : E) (angry seeks compares reasons completed : E → Prop) (chosen due : E → Nat)
    (passion : angry e) (redress : ∀ x, angry x → seeks x)
    (weighs : ∀ x, seeks x → compares x) (hears : ∀ x, compares x → reasons x)
    (excess : due e < chosen e) (rightMeasure : ∀ x, completed x → chosen x ≤ due x) :
    reasons e ∧ ¬ completed e ∧ ¬ (∀ x, compares x → completed x) := by
  have initial := WhatAngerHearsFromReason.a_comparison_of_redress_can_be_present_when_its_measure_is_excessive
    e angry seeks compares reasons chosen due passion redress weighs hears excess
  have rushed := fun h => initial.2.1 (rightMeasure e h)
  exact ⟨initial.1.2, rushed, fun h => rushed (h e initial.1.1)⟩

/-- A frank person may know how to conceal and choose disclosure. A disordered
one may be unable to plan concealment. Public conduct alone proves neither freedom nor impairment. -/
theorem publicly_shown_anger_does_not_identify_whether_discretion_or_frankness_explains_it
    {E : Type} (cannotPlan frank actsOpenly discerns : E → Prop) (rash forthright : E)
    (confused : cannotPlan rash ∧ ¬ discerns rash) (noble : frank forthright ∧ discerns forthright)
    (unplanned : ∀ x, cannotPlan x → actsOpenly x) (avowal : ∀ x, frank x → actsOpenly x) :
    (actsOpenly rash ∧ actsOpenly forthright) ∧
    ¬ (∀ x, actsOpenly x → discerns x) ∧ ¬ (∀ x, actsOpenly x → ¬ discerns x) := by
  have a := unplanned rash confused.1
  have b := avowal forthright noble.1
  exact ⟨⟨a, b⟩, fun h => confused.2 (h rash a), fun h => h forthright b noble.2⟩

/-- Honor followed by dishonor and wealth followed by loss heighten the initial
estimate by contrast and by surprise. That more vivid judgment can increase the
grief and anger even when the subsequent deliberation is less clear. -/
theorem contrast_and_surprise_can_sharpen_the_estimate_of_loss_while_anger_hinders_later_deliberation
    {E : Type} (e : E) (contrast surprise lossSalient grieves angry clearLater : E → Prop)
    (changes : contrast e ∧ surprise e) (estimate : ∀ x, contrast x → surprise x → lossSalient x)
    (sorrow : ∀ x, lossSalient x → grieves x) (motive : ∀ x, grieves x → angry x)
    (disturbance : ∀ x, angry x → ¬ clearLater x) :
    lossSalient e ∧ grieves e ∧ angry e ∧ ¬ clearLater e ∧ ¬ (∀ x, lossSalient x → clearLater x) := by
  have initial := estimate e changes.1 changes.2
  have hurt := sorrow e initial
  have reaction := motive e hurt
  have later := disturbance e reaction
  exact ⟨initial, hurt, reaction, later, fun h => later (h e initial)⟩

/-- In the Psalm lecture persecutors' anger, divine judgment and the speaker's
own corrective anger need not have the same bearer. In the third reading zeal can
cloud an eye which retains sight; blindness from vice would be a stronger claim. -/
theorem a_clouded_eye_in_the_psalm_lecture_need_not_entail_blindness_or_identify_the_bearer_of_anger
    {P : Type} (angeredAt affects : P → P → Prop) (seesClearly canSee : P → Prop)
    (speaker persecutor : P) (different : persecutor ≠ speaker)
    (external : angeredAt persecutor speaker ∧ affects persecutor speaker)
    (cloud : ¬ seesClearly speaker) (sight : canSee speaker) :
    (∃ p, p ≠ speaker ∧ angeredAt p speaker ∧ affects p speaker) ∧
    ¬ (∀ p, ¬ seesClearly p → ¬ canSee p) :=
  ⟨⟨persecutor, different, external⟩, fun h => h speaker cloud sight⟩

/-- The text describes the impairment as more manifest. Visibility alone cannot
rank the severity of the impairment against every other cause. -/
theorem grading_visibility_and_grading_severity_need_not_give_the_same_order :
    let evident := fun anger : Bool => if anger then 2 else 1
    let severity := fun anger : Bool => if anger then 1 else 2
    evident false < evident true ∧ severity true < severity false := by decide

/-- I.84.8 makes the intermediate step explicit: full judgment about material
things involves comparison with the things themselves. Sleep and inebriation
illustrate the argument insofar as they obstruct the relevant access. -/
theorem sleep_and_inebriation_illustrate_the_need_for_sensory_access_to_complete_a_judgment
    {E : Type} (perfect compares access : E → Prop) (sleeper drinker sober : E)
    (standard : ∀ x, perfect x → compares x) (empirical : ∀ x, compares x → access x)
    (asleep : ¬ access sleeper) (intoxicated : ¬ access drinker) (awake : perfect sober) :
    (¬ perfect sleeper ∧ ¬ perfect drinker) ∧ access sober ∧ sleeper ≠ sober := by
  have a := Prima.suspension_of_sense_limits_complete_judgment E sleeper perfect compares access standard empirical asleep
  have b := Prima.suspension_of_sense_limits_complete_judgment E drinker perfect compares access standard empirical intoxicated
  exact ⟨⟨a,b⟩, empirical sober (standard sober awake), fun h => a (h ▸ awake)⟩

end Aquinas.TheTroubledEyeAndTheOpenlyAngryPerson
