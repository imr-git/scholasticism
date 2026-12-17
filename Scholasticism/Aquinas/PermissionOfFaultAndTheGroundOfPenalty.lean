import Scholasticism.Aquinas.ThePlanAndTheTimeOfItsExecution

namespace Aquinas.Prima

/-- ST I. 23.3, arg. 1 The compatibility premise in the first objection. -/
theorem wisdoms_universal_love_excludes_reprobation_if_love_excludes_withholding_any_good
    (Kind : Type)
    (human existing loved reprobated : Kind → Prop)
    (created : ∀ x, human x → existing x)
    (wisdom : ∀ x, existing x → loved x)
    (exclusion : ∀ x, loved x → ¬ reprobated x)
    : ∀ x, human x → loved x ∧ ¬ reprobated x := fun x h => ⟨wisdom _ (created _ h),exclusion _ (wisdom _ (created _ h))⟩

/-- ST I. 23.3, arg. 2 The force of the words about Israel. -/
theorem the_inference_from_reprobation_to_causing_fault_requires_a_symmetry_rejected_by_the_reading_of_hosea
    (Kind : Type)
    (person : Kind)
    (reprobated faultFromGod faultFromSelf : Kind → Prop)
    (analogy : ∀ x, reprobated x → faultFromGod x)
    (israel : faultFromSelf person)
    (exclusiveAgency : ∀ x, faultFromSelf x → ¬ faultFromGod x)
    : ¬ reprobated person := fun r => exclusiveAgency _ israel (analogy _ r)

/-- ST I. 23.3, arg. 3 A person no one can correct. -/
theorem the_imputability_objection_needs_unconditional_inability_to_avoid_the_act_for_which_blame_is_given
    (Kind : Type)
    (reprobated avoidLoss avoidFault blamed : Kind → Prop)
    (fate : ∀ x, reprobated x → ¬ avoidLoss x)
    (transfer : ∀ x, avoidFault x → avoidLoss x)
    (responsibility : ∀ x, blamed x → avoidFault x)
    : ∀ x, reprobated x → ¬ blamed x := fun x h b => fate _ h (transfer _ (responsibility _ b))

/-- ST I. 23.3, s. c. Malachi’s comparison and its subjects. -/
theorem the_contrast_of_jacob_and_esau_gives_a_counterexample_to_uniform_favor_at_the_level_under_discussion
    (Person Kind : Type)
    (jacob esau : Person)
    (good : Kind)
    (favored : Person → Kind → Prop)
    (jacobFavored : favored jacob good)
    (esauPassedOver : ¬ favored esau good)
    : jacob ≠ esau ∧ ¬ (∀ x y g, favored x g → favored y g) := ⟨fun same => esauPassedOver (same ▸ jacobFavored),fun r => esauPassedOver (r _ _ _ jacobFavored)⟩

/-- ST I. 23.3, co. The two objects of reprobation. -/
theorem the_conjunction_of_permitted_fault_and_just_penalty_does_not_identify_permission_with_production_of_fault
    (Kind : Type)
    (falls culpable permits penalizes producesFault : Kind → Prop)
    (allow : ∀ x, falls x → permits x)
    (sentence : ∀ x, culpable x → penalizes x)
    (failure : ∃ x, falls x ∧ culpable x)
    (ownFault : ∀ x, culpable x → ¬ producesFault x)
    : ∃ x, permits x ∧ penalizes x ∧ ¬ producesFault x := by
  obtain ⟨x,allowed,fault,penalty⟩ := permission_of_fault_and_penalty_for_fault Kind falls culpable permits penalizes allow sentence failure
  exact ⟨x,allowed,penalty,ownFault _ fault⟩

/-- ST I. 23.3, ad 1 Some good for every creature. -/
theorem withholding_one_good_from_a_recipient_is_consistent_with_willing_a_different_good_to_that_recipient
    (Person Kind : Type)
    (person : Person)
    (good glory : Kind)
    (wills : Person → Kind → Prop)
    (benefit : wills person good)
    (limit : ¬ wills person glory)
    : good ≠ glory ∧ (∃ g, wills person g) ∧ ¬ (∀ g, wills person g) := ⟨fun same => limit (same ▸ benefit),⟨good,benefit⟩,fun all => limit (all _)⟩

/-- ST I. 23.3, ad 2 Withholding, choosing, and judging. -/
theorem a_fault_from_free_choice_can_ground_a_later_penalty_while_the_hardening_reading_assigns_no_impulse_to_sin
    (Kind : Type)
    (person : Kind)
    (withheld hardened impelled culpable penalized : Kind → Prop)
    (omission : withheld person)
    (hardening : ∀ x, withheld x → hardened x)
    (noImpulse : ¬ impelled person)
    (fault : culpable person)
    (justice : ∀ x, culpable x → penalized x)
    : (hardened person ∧ penalized person) ∧ ¬ (∀ x, hardened x → impelled x) := by
  have h := Lombard.foreseen_evil_and_uncompelled_hardening_limit_the_analogy_with_mercy person withheld hardened impelled culpable omission hardening noImpulse fault
  exact ⟨⟨h.1.1,justice _ h.1.2⟩,h.2⟩

/-- ST I. 23.3, ad 3 The final outcome and this particular sin. -/
theorem a_fixed_failure_to_attain_the_end_does_not_fix_which_particular_fault_occurs
    (Kind : Type)
    (actual alternative : Kind)
    (underDecree attains thisFault : Kind → Prop)
    (both : underDecree actual ∧ underDecree alternative)
    (condition : ∀ w, underDecree w → ¬ attains w)
    (chosen : thisFault actual)
    (avoidable : ¬ thisFault alternative)
    : (¬ attains actual ∧ ¬ attains alternative) ∧ ¬ (∀ w, underDecree w → thisFault w) ∧ actual ≠ alternative := ⟨⟨condition _ both.1,condition _ both.2⟩,fun r => avoidable (r _ both.2),fun same => avoidable (same ▸ chosen)⟩

end Aquinas.Prima
