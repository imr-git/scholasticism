theory Aquinas_ElectionPreservationAndTheFixityOfTheWill
  imports Aquinas_OriginalJusticeAsAGiftToNatureAndTheTimingOfInfusion
begin

lemma the_agent_of_redemption_and_the_act_of_redemption_can_specify_the_same_elect_without_specifying_their_condition_at_birth:
  fixes child :: "'person"
    and born byRedemption byRedeemer canSin :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. born x \<longrightarrow> byRedemption x"
    "\<forall> x. byRedemption x \<longleftrightarrow> byRedeemer x"
    "born child \<and> canSin child"
  shows "(\<forall> x. born x \<longrightarrow> byRedeemer x) \<and> (byRedemption child \<and> byRedeemer child) \<and> \<not> (\<forall> x. born x \<longrightarrow> \<not> canSin x)"
  using assms by blast

lemma victory_in_a_trial_and_living_through_the_trial_introduce_different_descriptions_of_the_same_successful_resistance:
  fixes endured failed :: "'trial"
    and lived resisted prevailed :: "'trial \<Rightarrow> bool"
  assumes "lived endured \<and> resisted endured"
    "lived failed \<and> \<not> resisted failed"
    "\<forall> t. prevailed t \<longleftrightarrow> (lived t \<and> resisted t)"
  shows "(prevailed endured \<and> \<not> prevailed failed) \<and> (\<forall> t. prevailed t \<longrightarrow> lived t) \<and> \<not> (\<forall> t. lived t \<longrightarrow> prevailed t)"
  using assms by blast

lemma an_inherited_need_of_help_for_return_is_compatible_with_a_return_on_an_assisted_course:
  fixes aided unaided :: "'course"
    and assistance returns :: "'course \<Rightarrow> bool"
  assumes "assistance aided \<and> \<not> assistance unaided"
    "returns aided"
    "\<forall> h. returns h \<longrightarrow> assistance h"
  shows "(returns aided \<and> \<not> returns unaided) \<and> \<not> (\<forall> h. \<not> returns h)"
  using assms by blast

lemma the_rule_that_a_parent_generates_offspring_of_the_same_nature_is_insufficient_for_transmission_of_every_personal_endowment:
  fixes parent child :: "'person"
    and justice confirmation :: "'gift"
    and shares :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and species :: "'gift \<Rightarrow> bool"
    and has :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "shares child parent"
    "has parent justice"
    "species justice"
    "\<forall> x y g. shares x y \<longrightarrow> species g \<longrightarrow> has y g \<longrightarrow> has x g"
    "has parent confirmation \<and> \<not> has child confirmation"
  shows "(has child justice \<and> \<not> has child confirmation) \<and> justice \<noteq> confirmation \<and> \<not> (\<forall> g. has parent g \<longrightarrow> has child g)"
  using a_species_wide_gift_can_follow_a_shared_nature_even_when_a_parents_personal_characteristic_does_not[where parent=parent and child=child and justice=justice and personal=confirmation and shares=shares and species=species and has=has, OF assms] assms(5) by blast

lemma augustines_two_clauses_on_parental_fault_and_personal_fault_leave_room_for_a_greater_security_at_the_end:
  fixes early finalState :: "'stage"
    and inherited ownFaultPossible :: "'stage \<Rightarrow> bool"
  assumes "\<not> inherited early"
    "ownFaultPossible early"
    "\<not> ownFaultPossible finalState"
  shows "early \<noteq> finalState \<and> \<not> (\<forall> s. \<not> inherited s \<longrightarrow> \<not> ownFaultPossible s)"
  using assms by blast

lemma the_end_of_generation_at_the_vision_of_god_excludes_confirmed_posterity_by_an_ordinary_inheritance_from_a_generating_parent:
  fixes parent child :: "'person"
    and confirmed sees generates inherited :: "'person \<Rightarrow> bool"
  assumes "generates parent"
    "\<forall> x. confirmed x \<longrightarrow> sees x"
    "\<forall> x. sees x \<longrightarrow> \<not> generates x"
    "inherited child \<longrightarrow> confirmed parent"
  shows "(\<not> confirmed parent \<and> \<not> inherited child) \<and> \<not> (\<exists> p. generates p \<and> confirmed p)"
  using origination_in_justice_does_not_entail_confirmation[where infant=parent and confirmed=confirmed and seesEssence=sees and generativeState=generates, OF assms(1,2,3)] assms by blast

lemma the_appetites_orientation_toward_good_prevents_aversion_from_the_seen_divine_good_only_if_it_cannot_then_seem_to_lack_any_good:
  fixes aversion desired apparentBenefit absentFromSeenGood :: "'act \<Rightarrow> bool"
  assumes "\<forall> a. aversion a \<longrightarrow> desired a"
    "\<forall> a. desired a \<longrightarrow> apparentBenefit a"
    "\<forall> a. aversion a \<longrightarrow> apparentBenefit a \<longrightarrow> absentFromSeenGood a"
    "\<forall> a. \<not> absentFromSeenGood a"
  shows "\<not> (\<exists> a. aversion a) \<and> (\<forall> a. aversion a \<longrightarrow> apparentBenefit a)"
  using assms by blast

lemma a_person_can_be_free_of_a_contracted_fault_while_still_able_to_incur_a_fault_by_a_later_choice:
  fixes child :: "'person"
    and possibleFault :: "'person \<Rightarrow> 'course \<Rightarrow> bool"
    and contracted :: "'person \<Rightarrow> bool"
  assumes "\<not> contracted child"
    "\<exists> h. possibleFault child h"
  shows "(\<not> contracted child \<and> (\<exists> h. possibleFault child h)) \<and> \<not> (\<forall> p. \<not> contracted p \<longrightarrow> (\<forall> h. \<not> possibleFault p h))"
  using assms by blast

lemma universal_providential_preservation_on_the_realized_course_does_not_identify_preservation_with_an_intrinsic_inability_to_sin:
  fixes child :: "'person"
    and realized another :: "'course"
    and born :: "'person \<Rightarrow> bool"
    and sins :: "'person \<Rightarrow> 'course \<Rightarrow> bool"
  assumes "born child"
    "\<forall> p. born p \<longrightarrow> \<not> sins p realized"
    "sins child another"
  shows "(\<forall> p. born p \<longrightarrow> \<not> sins p realized) \<and> another \<noteq> realized \<and> \<not> (\<forall> p. born p \<longrightarrow> (\<forall> h. \<not> sins p h))"
  using assms by blast

lemma the_provisional_comparison_which_anselm_supports_by_an_argument_does_not_commit_him_to_asserting_every_supported_opinion:
  fixes comparison :: "'claim"
    and reason proposed asserted :: "'claim \<Rightarrow> bool"
  assumes "reason comparison"
    "proposed comparison"
    "\<forall> p. proposed p \<longrightarrow> \<not> asserted p"
  shows "(reason comparison \<and> \<not> asserted comparison) \<and> \<not> (\<forall> p. reason p \<longrightarrow> asserted p)"
  using assms by blast

lemma the_recovery_of_one_fallen_person_and_the_possible_lapse_of_one_wayfarer_exclude_transferring_the_final_stability_of_either_end_to_all:
  fixes penitent innocent :: "'person"
    and fallen just turnsGood turnsEvil :: "'person \<Rightarrow> bool"
  assumes "fallen penitent \<and> turnsGood penitent"
    "just innocent \<and> turnsEvil innocent"
  shows "\<not> (\<forall> p. fallen p \<longrightarrow> \<not> turnsGood p) \<and> \<not> (\<forall> p. just p \<longrightarrow> \<not> turnsEvil p)"
  using assms by blast

lemma the_angelic_account_of_fixed_adherence_does_not_establish_an_identical_continuation_for_a_human_who_has_chosen_the_same_end:
  fixes angel human :: "'person"
    and first later :: "'stage"
    and holds judges :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and after :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "holds angel first"
    "after first later"
    "\<forall> t. holds angel t \<longrightarrow> judges angel t"
    "\<forall> t v. judges angel t \<longrightarrow> after t v \<longrightarrow> judges angel v"
    "\<forall> t v. holds angel t \<longrightarrow> judges angel v \<longrightarrow> after t v \<longrightarrow> holds angel v"
    "holds human first \<and> \<not> holds human later"
  shows "(holds angel later \<and> \<not> holds human later) \<and> angel \<noteq> human \<and> \<not> (\<forall> p. holds p first \<longrightarrow> holds p later)"
  using fixity_of_the_chosen_end_follows_from_the_content_held_in_apprehension_and_the_proportion_of_appetite_to_it[where angel=angel and first=first and later=later and holds="\<lambda>p t. holds angel t" and judges="\<lambda>p t. judges angel t" and subsequent=after] assms by blast

end
