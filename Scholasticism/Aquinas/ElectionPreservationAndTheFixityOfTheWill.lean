import Scholasticism.Aquinas.OriginalJusticeAsAGiftToNatureAndTheTimingOfInfusion

namespace Aquinas.Prima

/-- ST I. 100.2, arg. 1 Gregory on the persons who would be born. -/
theorem the_agent_of_redemption_and_the_act_of_redemption_can_specify_the_same_elect_without_specifying_their_condition_at_birth
    (Person : Type)
    (child : Person)
    (born byRedemption byRedeemer canSin : Person → Prop)
    (eligible : ∀ x, born x → byRedemption x)
    (reference : ∀ x, byRedemption x ↔ byRedeemer x)
    (caseAtBirth : born child ∧ canSin child)
    : (∀ x, born x → byRedeemer x) ∧ (byRedemption child ∧ byRedeemer child) ∧ ¬ (∀ x, born x → ¬ canSin x) := by
  have h := eligible _ caseAtBirth.1
  exact ⟨fun x hx => (reference x).1 (eligible x hx),⟨h,(reference _).1 h⟩,fun all => all _ caseAtBirth.1 caseAtBirth.2⟩

/-- ST I. 100.2, arg. 2 Anselm’s victory and the Summa’s wording. -/
theorem victory_in_a_trial_and_living_through_the_trial_introduce_different_descriptions_of_the_same_successful_resistance
    (Trial : Type)
    (endured failed : Trial)
    (lived resisted prevailed : Trial → Prop)
    (endurance : lived endured ∧ resisted endured)
    (loss : lived failed ∧ ¬ resisted failed)
    (victory : ∀ t, prevailed t ↔ (lived t ∧ resisted t))
    : (prevailed endured ∧ ¬ prevailed failed) ∧ (∀ t, prevailed t → lived t) ∧ ¬ (∀ t, lived t → prevailed t) := by
  have lossCase := fun h => loss.2 ((victory _).1 h).2
  exact ⟨⟨(victory _).2 endurance,lossCase⟩,fun x hx => ((victory x).1 hx).1,fun all => lossCase (all _ loss.1)⟩

/-- ST I. 100.2, arg. 3 Two strengths of necessity. -/
theorem an_inherited_need_of_help_for_return_is_compatible_with_a_return_on_an_assisted_course
    (Course : Type)
    (aided unaided : Course)
    (assistance returns : Course → Prop)
    (cases : assistance aided ∧ ¬ assistance unaided)
    (remedy : returns aided)
    (dependence : ∀ h, returns h → assistance h)
    : (returns aided ∧ ¬ returns unaided) ∧ ¬ (∀ h, ¬ returns h) := by
  exact ⟨⟨remedy,fun r => cases.2 (dependence _ r)⟩,fun h => h _ remedy⟩

/-- ST I. 100.2, arg. 4 The two premises of the angelic analogy. -/
theorem the_rule_that_a_parent_generates_offspring_of_the_same_nature_is_insufficient_for_transmission_of_every_personal_endowment
    (Person Gift : Type)
    (parent child : Person)
    (justice confirmation : Gift)
    (shares : Person → Person → Prop)
    (species : Gift → Prop)
    (has : Person → Gift → Prop)
    (birth : shares child parent)
    (endowed : has parent justice)
    (common : species justice)
    (transfer : ∀ x y g, shares x y → species g → has y g → has x g)
    (personal : has parent confirmation ∧ ¬ has child confirmation)
    : (has child justice ∧ ¬ has child confirmation) ∧ justice ≠ confirmation ∧ ¬ (∀ g, has parent g → has child g) := by
  have h := a_species_wide_gift_can_follow_a_shared_nature_even_when_a_parents_personal_characteristic_does_not Person Gift parent child justice confirmation shares species has birth endowed common transfer personal
  exact ⟨⟨h.1.1,personal.2⟩,h.1.2,h.2⟩

/-- ST I. 100.2, s. c. Augustine’s two conditions and his subsequent promise. -/
theorem augustines_two_clauses_on_parental_fault_and_personal_fault_leave_room_for_a_greater_security_at_the_end
    (Stage : Type)
    (early finalState : Stage)
    (inherited ownFaultPossible : Stage → Prop)
    (innocence : ¬ inherited early)
    (openChoice : ownFaultPossible early)
    (assurance : ¬ ownFaultPossible finalState)
    : early ≠ finalState ∧ ¬ (∀ s, ¬ inherited s → ¬ ownFaultPossible s) := by
  exact ⟨fun e => assurance (e ▸ openChoice),fun all => all _ innocence openChoice⟩

/-- ST I. 100.2, co. The time at which confirmation occurs. -/
theorem the_end_of_generation_at_the_vision_of_god_excludes_confirmed_posterity_by_an_ordinary_inheritance_from_a_generating_parent
    (Person : Type)
    (parent child : Person)
    (confirmed sees generates inherited : Person → Prop)
    (birth : generates parent)
    (common : ∀ x, confirmed x → sees x)
    (passage : ∀ x, sees x → ¬ generates x)
    (descent : inherited child → confirmed parent)
    : (¬ confirmed parent ∧ ¬ inherited child) ∧ ¬ (∃ p, generates p ∧ confirmed p) := by
  have h := origination_in_justice_does_not_entail_confirmation Person parent confirmed sees generates birth common passage
  exact ⟨⟨h,fun i => h (descent i)⟩,fun ⟨p,g,c⟩ => passage _ (common _ c) g⟩

/-- ST I. 100.2, co. Why vision settles adherence. -/
theorem the_appetites_orientation_toward_good_prevents_aversion_from_the_seen_divine_good_only_if_it_cannot_then_seem_to_lack_any_good
    (Act : Type)
    (aversion desired apparentBenefit absentFromSeenGood : Act → Prop)
    (choice : ∀ a, aversion a → desired a)
    (appetite : ∀ a, desired a → apparentBenefit a)
    (motive : ∀ a, aversion a → apparentBenefit a → absentFromSeenGood a)
    (vision : ∀ a, ¬ absentFromSeenGood a)
    : ¬ (∃ a, aversion a) ∧ (∀ a, aversion a → apparentBenefit a) := by
  exact ⟨fun ⟨a,h⟩ => vision _ (motive _ h (appetite _ (choice _ h))),fun a h => appetite _ (choice _ h)⟩

/-- ST I. 100.2, ad 1 A first reading of Gregory. -/
theorem a_person_can_be_free_of_a_contracted_fault_while_still_able_to_incur_a_fault_by_a_later_choice
    (Person Course : Type)
    (child : Person)
    (possibleFault : Person → Course → Prop)
    (contracted : Person → Prop)
    (innocence : ¬ contracted child)
    (option : ∃ h, possibleFault child h)
    : (¬ contracted child ∧ (∃ h, possibleFault child h)) ∧ ¬ (∀ p, ¬ contracted p → (∀ h, ¬ possibleFault p h)) := by
  obtain ⟨h,f⟩ := option
  exact ⟨⟨innocence,⟨h,f⟩⟩,fun all => all _ innocence _ f⟩

/-- ST I. 100.2, ad 1 A second reading of Gregory. -/
theorem universal_providential_preservation_on_the_realized_course_does_not_identify_preservation_with_an_intrinsic_inability_to_sin
    (Person Course : Type)
    (child : Person)
    (realized another : Course)
    (born : Person → Prop)
    (sins : Person → Course → Prop)
    (scope : born child)
    (kept : ∀ p, born p → ¬ sins p realized)
    (capacity : sins child another)
    : (∀ p, born p → ¬ sins p realized) ∧ another ≠ realized ∧ ¬ (∀ p, born p → (∀ h, ¬ sins p h)) := by
  exact ⟨kept,fun e => kept _ scope (e ▸ capacity),fun all => all _ scope _ capacity⟩

/-- ST I. 100.2, ad 2 How much the authority asserts. -/
theorem the_provisional_comparison_which_anselm_supports_by_an_argument_does_not_commit_him_to_asserting_every_supported_opinion
    (Claim : Type)
    (comparison : Claim)
    (reason proposed asserted : Claim → Prop)
    (argument : reason comparison)
    (mode : proposed comparison)
    (restraint : ∀ p, proposed p → ¬ asserted p)
    : (reason comparison ∧ ¬ asserted comparison) ∧ ¬ (∀ p, reason p → asserted p) := by
  have n := restraint _ mode
  exact ⟨⟨argument,n⟩,fun all => n (all _ argument)⟩

/-- ST I. 100.2, ad 3 Which necessities belong to the end. -/
theorem the_recovery_of_one_fallen_person_and_the_possible_lapse_of_one_wayfarer_exclude_transferring_the_final_stability_of_either_end_to_all
    (Person : Type)
    (penitent innocent : Person)
    (fallen just turnsGood turnsEvil : Person → Prop)
    (recovery : fallen penitent ∧ turnsGood penitent)
    (wayfarer : just innocent ∧ turnsEvil innocent)
    : ¬ (∀ p, fallen p → ¬ turnsGood p) ∧ ¬ (∀ p, just p → ¬ turnsEvil p) := by
  exact ⟨fun all => all _ recovery.1 recovery.2,fun all => all _ wayfarer.1 wayfarer.2⟩

/-- ST I. 100.2, ad 4 The difference after choice. -/
theorem the_angelic_account_of_fixed_adherence_does_not_establish_an_identical_continuation_for_a_human_who_has_chosen_the_same_end
    (Person Stage : Type)
    (angel human : Person)
    (first later : Stage)
    (holds judges : Person → Stage → Prop)
    (after : Stage → Stage → Prop)
    (choice : holds angel first)
    (time : after first later)
    (object : ∀ t, holds angel t → judges angel t)
    (stability : ∀ t v, judges angel t → after t v → judges angel v)
    (proportion : ∀ t v, holds angel t → judges angel v → after t v → holds angel v)
    (humanCase : holds human first ∧ ¬ holds human later)
    : (holds angel later ∧ ¬ holds human later) ∧ angel ≠ human ∧ ¬ (∀ p, holds p first → holds p later) := by
  have af := fixity_of_the_chosen_end_follows_from_the_content_held_in_apprehension_and_the_proportion_of_appetite_to_it Person Stage angel first later (fun _ t => holds angel t) (fun _ t => judges angel t) after choice time (fun _ t h => object t h) (fun _ t v h z => stability t v h z) (fun _ t v h j z => proportion t v h j z)
  exact ⟨⟨af.1.2,humanCase.2⟩,fun e => humanCase.2 (e ▸ af.1.2),fun all => humanCase.2 (all _ humanCase.1)⟩

end Aquinas.Prima
