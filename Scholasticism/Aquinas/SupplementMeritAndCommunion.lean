import Scholasticism.Aquinas.SupplementSensationAndAffliction

namespace Aquinas.Supplement

/-- ST Suppl. 71.1. Galatians 6 on sowing and reaping (objection 1). -/
theorem the_sowing_principle_excludes_harvesting_anothers_work_if_the_harvest_is_the_personal_lot_of_eternal_life
    (E : Type)
    (one other : E)
    (plantedBy reapedBy : E → E → Prop)
    (harvest : E)
    (personal : ∀ p, reapedBy harvest p → plantedBy harvest p)
    (onlyOthersWork : ¬ plantedBy harvest one)
    (otherSowed : plantedBy harvest other)
    : ¬ reapedBy harvest one ∧ plantedBy harvest other := ⟨fun h => onlyOthersWork (personal one h), otherSowed⟩

/-- ST Suppl. 71.1. Psalm 61 on justice according to works (objection 2). -/
theorem the_psalms_principle_of_personal_desert_blocks_credit_for_an_unrelated_act_if_all_benefit_is_an_award_for_ones_own_act
    (E : Type)
    (recipient work : E)
    (ownWork creditedAsDesert : E → E → Prop)
    (justice : ∀ p w, creditedAsDesert p w → ownWork p w)
    (notOwn : ¬ ownWork recipient work)
    : ¬ creditedAsDesert recipient work := fun h => notOwn (justice recipient work h)

/-- ST Suppl. 71.1. Praise and merit (objection 3). -/
theorem voluntary_action_as_a_condition_of_praise_does_not_by_itself_transfer_the_exclusion_of_praise_to_every_benefit
    (E : Type)
    (helper recipient : E)
    (praised gainsBenefit : E → Prop)
    (helperPraised : praised helper)
    (recipientCase : ¬ praised recipient ∧ gainsBenefit recipient)
    : ¬ (∀ p, gainsBenefit p → praised p) ∧ helper ≠ recipient := ⟨fun h => recipientCase.1 (h recipient recipientCase.2), fun e => recipientCase.1 (e ▸ helperPraised)⟩

/-- ST Suppl. 71.1. Ezekiel 18:20 and the alleged symmetry (objection 4). -/
theorem the_ezekiel_objection_requires_symmetry_between_imposing_a_loss_and_granting_a_benefit_to_another
    (E : Type)
    (recipient : E)
    (liableForAnother receivesUnowedGift : E → Prop)
    (justiceAndLiberality : ¬ liableForAnother recipient ∧ receivesUnowedGift recipient)
    : ¬ (∀ p, receivesUnowedGift p → liableForAnother p) := fun h => justiceAndLiberality.1 (h recipient justiceAndLiberality.2)

/-- ST Suppl. 71.1. Psalm 118:63 on participation (contrary argument 1). -/
theorem the_psalmists_profession_of_participation_supplies_a_counterexample_to_total_isolation_of_the_faithful
    (E : Type)
    (psalmist other : E)
    (participatesWith : E → E → Prop)
    (text : participatesWith psalmist other)
    : ¬ (∀ p q, ¬ participatesWith p q) := fun h => h psalmist other text

/-- ST Suppl. 71.1. The members of one Church (contrary argument 2). -/
theorem the_body_analogy_connects_two_members_to_mutual_help_through_their_common_bond_of_charity
    (E : Type)
    (one other body : E)
    (memberOf canHelp : E → E → Prop)
    (members : memberOf one body ∧ memberOf other body)
    (bodilyAnalogy : ∀ x y b, memberOf x b → memberOf y b → canHelp x y)
    : canHelp one other := bodilyAnalogy one other body members.1 members.2

inductive RouteOfSuffrage where | merit | petition
inductive ObjectOfSuffrage where | essentialStatus | incidentalGood
inductive PhaseOfRecipient where | wayfarer | departed
def availableFromAnother : RouteOfSuffrage → ObjectOfSuffrage → PhaseOfRecipient → Bool
  | .merit, .essentialStatus, _ => false
  | .petition, .essentialStatus, .wayfarer => true
  | .petition, .essentialStatus, .departed => false
  | _, .incidentalGood, _ => true
theorem anothers_merit_cannot_acquire_essential_status_whereas_petition_for_a_wayfarer_and_either_route_to_an_incidental_good_remain_open :
    (∀ phase, availableFromAnother .merit .essentialStatus phase = false) ∧
    availableFromAnother .petition .essentialStatus .wayfarer = true ∧
    (∀ route phase, availableFromAnother route .incidentalGood phase = true) := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  intro route phase
  cases route <;> cases phase <;> rfl

/-- ST Suppl. 71.1. The harvest in John 4:36 (reply 1). -/
theorem a_petition_for_grace_can_contribute_to_another_persons_final_good_through_that_persons_own_acts
    (E : Type)
    (petition grace personalAct harvest : E)
    (obtainsGrace enables merits : E → E → Prop)
    (links : obtainsGrace petition grace ∧ enables grace personalAct ∧ merits personalAct harvest)
    : ∃ g a, obtainsGrace petition g ∧ enables g a ∧ merits a harvest := ⟨grace, personalAct, links⟩

/-- ST Suppl. 71.1. The relation of a work to its beneficiary (reply 2). -/
theorem shared_charity_or_an_explicit_gift_can_supply_the_relation_under_which_anothers_satisfaction_is_accepted
    (E : Type)
    (work beneficiary : E)
    (offeredFor commonInCharity canCountFor : E → E → Prop)
    (relation : offeredFor work beneficiary ∨ commonInCharity work beneficiary)
    (gift : ∀ w p, offeredFor w p → canCountFor w p)
    (communion : ∀ w p, commonInCharity w p → canCountFor w p)
    : canCountFor work beneficiary := relation.elim (gift work beneficiary) (communion work beneficiary)

/-- ST Suppl. 71.1. The relation presupposed by praise (reply 3). -/
theorem anothers_distinct_act_can_be_a_ground_of_indirect_praise_when_the_person_advised_or_assisted_in_it
    (E : Type)
    (adviser work : E)
    (advises ownExecution indirectPraise : E → E → Prop)
    (caseGiven : advises adviser work ∧ ¬ ownExecution adviser work)
    (causalRole : ∀ p w, advises p w → indirectPraise p w)
    : indirectPraise adviser work ∧ ¬ ownExecution adviser work := ⟨causalRole adviser work caseGiven.1, caseGiven.2⟩

/-- ST Suppl. 71.1. Justice, deprivation and liberality (reply 4). -/
theorem a_voluntary_gift_can_increase_a_persons_holding_without_depriving_any_part_of_what_was_due_to_that_person
    (owed gift : Nat)
    (positiveGift : 0 < gift)
    : owed < owed + gift ∧ owed ≤ owed + gift := by omega

/-- ST Suppl. 71.2. The tribunal in 2 Corinthians 5:10 (objection 1). -/
theorem reward_measured_by_acts_during_embodied_life_does_not_exclude_a_later_help_grounded_in_a_capacity_acquired_there
    (E : Type)
    (life later : E)
    (acquiredEligibility exercisesBenefit : E → Prop)
    (groundedIn : E → E → Prop)
    (augustinianReading : acquiredEligibility life ∧ groundedIn later life)
    (present : exercisesBenefit later)
    : ∃ prior, acquiredEligibility prior ∧ groundedIn later prior ∧ exercisesBenefit later := ⟨life, augustinianReading.1, augustinianReading.2, present⟩

/-- ST Suppl. 71.2. Revelation 14:13 and works that follow (objection 2). -/
theorem works_that_follow_the_dead_need_not_exhaust_all_auxiliary_acts_later_offered_on_their_behalf
    (E : Type)
    (earlier later : E)
    (ownWork offeredFor : E → Prop)
    (difference : ownWork earlier ∧ ¬ ownWork later)
    (offering : offeredFor later)
    : ¬ (∀ w, offeredFor w → ownWork w) ∧ ownWork earlier := ⟨fun h => difference.2 (h later offering), difference.1⟩

/-- ST Suppl. 71.2. A closed path in Job 19 (objection 3). -/
theorem the_end_of_wayfaring_excludes_a_change_of_essential_status_under_the_principle_invoked_from_job
    (E : Type)
    (dead : E)
    (wayfarer canChangeStatus : E → Prop)
    (closure : ∀ p, canChangeStatus p → wayfarer p)
    (departed : ¬ wayfarer dead)
    : ¬ canChangeStatus dead := fun h => departed (closure dead h)

/-- ST Suppl. 71.2. Aristotle on intercourse between living and dead (objection 4). -/
theorem cessation_of_shared_civil_life_does_not_entail_cessation_of_every_bond_if_charity_survives_death
    (E : Type)
    (living dead : E)
    (civil spiritual : E → E → Prop)
    (distinction : ¬ civil living dead ∧ spiritual living dead)
    : ¬ (∀ x y, ¬ civil x y → ¬ spiritual x y) := fun h => h living dead distinction.1 distinction.2

/-- ST Suppl. 71.2. 2 Maccabees 12:46 (contrary argument 1). -/
theorem the_commendation_of_prayer_for_the_dead_supports_its_possible_use_if_the_commended_act_would_otherwise_be_futile
    (E : Type)
    (prayer : E)
    (commended canHelp : E → Prop)
    (maccabees : commended prayer)
    (reading : ∀ p, commended p → canHelp p)
    : canHelp prayer := reading prayer maccabees

/-- ST Suppl. 71.2. Prayer at the altar and the testimony to its history (contrary argument 2). -/
theorem the_concurrence_of_liturgical_testimonies_provides_one_common_practice_without_making_their_historical_claims_identical
    (E : Type)
    (augustine damascene dionysius practice : E)
    (witnesses : E → E → Prop)
    (testimonies : witnesses augustine practice ∧ witnesses damascene practice ∧ witnesses dionysius practice)
    : ∃ rite, witnesses augustine rite ∧ witnesses damascene rite ∧ witnesses dionysius rite := ⟨practice, testimonies⟩

theorem the_departed_case_in_the_previous_classification_allows_incidental_help_and_closes_both_routes_to_a_new_essential_status
    (route : RouteOfSuffrage) :
    availableFromAnother route .incidentalGood .departed = true ∧
    availableFromAnother route .essentialStatus .departed = false := by
  constructor
  · exact anothers_merit_cannot_acquire_essential_status_whereas_petition_for_a_wayfarer_and_either_route_to_an_incidental_good_remain_open.2.2 route _
  · cases route <;> rfl

/-- ST Suppl. 71.2. Two readings of Paul (reply 1). -/
theorem eligibility_acquired_in_life_and_the_later_timing_of_a_benefit_can_be_distinguished_from_the_final_award
    (eligibility aid finalJudgment : Nat)
    (order : eligibility < aid ∧ aid < finalJudgment)
    : eligibility < finalJudgment ∧ aid ≠ finalJudgment := ⟨Nat.lt_trans order.1 order.2, Nat.ne_of_lt order.2⟩

/-- ST Suppl. 71.2. The two explanations of Revelation (reply 2). -/
theorem a_work_done_for_a_recipient_can_belong_to_that_recipient_by_intention_without_having_been_performed_by_them
    (E : Type)
    (recipient act : E)
    (doneFor executedBy countsFor : E → E → Prop)
    (gift : doneFor act recipient ∧ ¬ executedBy act recipient)
    (attribution : ∀ a p, doneFor a p → countsFor a p)
    : countsFor act recipient ∧ ¬ executedBy act recipient := ⟨attribution act recipient gift.1, gift.2⟩

/-- ST Suppl. 71.2. A qualified sense of still being on the way (reply 3). -/
theorem a_fixed_final_destination_and_a_shortenable_delay_are_compatible_without_acquiring_a_new_status
    (E : Type)
    (one other : E)
    (destination delay : E → Nat)
    (fixed : destination one = destination other)
    (shortened : delay other < delay one)
    : destination one = destination other ∧ delay one ≠ delay other := ⟨fixed, Nat.ne_of_gt shortened⟩

/-- ST Suppl. 71.2. Aristotle’s reference class (reply 4). -/
theorem spiritual_communion_can_remain_when_the_shared_practices_of_civil_life_cease
    (E : Type)
    (living dead : E)
    (civilLife unitedInCharity : E → E → Prop)
    (civilCessation : ¬ civilLife living dead)
    (union : unitedInCharity living dead)
    : unitedInCharity living dead ∧ ¬ civilLife living dead := ⟨union, civilCessation⟩

end Aquinas.Supplement
