theory Deliberation_Promise_And_The_Scope_Of_A_Vow_Disputed
  imports Shared_Pasture_And_The_Titles_Of_Ecclesiastical_Goods_Disputed Vows_And_Promise Lombard_Separated_Spouses_Status_And_Vows_Arguments
begin

lemma the_objection_from_a_deliberated_purpose_turns_on_whether_the_definition_already_contains_a_promise:
  fixes settledPurpose includesUndertaking vow :: "'a \<Rightarrow> bool"
    and intention :: "'a"
  assumes "settledPurpose intention"
    "\<forall> a. settledPurpose a \<longrightarrow> includesUndertaking a"
    "\<forall> a. settledPurpose a \<longrightarrow> includesUndertaking a \<longrightarrow> vow a"
  shows "vow intention"
  using assms by blast

lemma an_etymology_from_the_will_specifies_the_sole_eliciting_power_only_under_an_additional_rule:
  fixes namedFromWill solelyInWill :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "namedFromWill vow"
    "\<forall> a. namedFromWill a \<longrightarrow> solelyInWill a"
  shows "solelyInWill vow"
  using assms by blast

lemma the_plough_objection_identifies_resolving_to_work_with_already_putting_a_hand_to_the_plough:
  fixes resolves alreadyBegun liableOnTurningBack :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "resolves work"
    "\<forall> a. resolves a \<longrightarrow> alreadyBegun a"
    "\<forall> a. alreadyBegun a \<longrightarrow> liableOnTurningBack a"
  shows "liableOnTurningBack work"
  using assms by blast

lemma ecclesiastes_names_failure_to_perform_a_vow_as_unfaithfulness_to_a_promise:
  fixes brokenVow unfulfilledPromise :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "brokenVow undertaking"
    "\<forall> a. brokenVow a \<longrightarrow> unfulfilledPromise a"
  shows "\<exists> a. brokenVow a \<and> unfulfilledPromise a"
  using assms by blast

lemma deliberation_grounding_a_settled_vow_does_not_eliminate_the_promise_by_which_it_is_confirmed:
  fixes vow promise purpose deliberated :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. vow a \<longrightarrow> promise a"
    "\<forall> a. promise a \<longrightarrow> purpose a"
    "\<forall> a. purpose a \<longrightarrow> deliberated a"
  shows "\<forall> a. vow a \<longrightarrow> promise a \<and> purpose a \<and> deliberated a"
  using assms by (rule a_vow_implies_purpose_and_prior_deliberation)

lemma the_will_can_move_reason_to_make_the_promise_without_being_the_immediate_power_that_orders_it:
  fixes movesTo elicits :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and will reason :: "'p"
    and promise :: "'a"
  assumes "movesTo will promise"
    "elicits reason promise"
    "will \<noteq> reason"
  shows "\<exists> p q. movesTo p promise \<and> elicits q promise \<and> p \<noteq> q"
  using assms by blast

lemma a_promise_can_begin_an_undertaking_before_the_deed_itself_is_done:
  fixes hasPromised undertakingBegun finished :: "'a \<Rightarrow> bool"
    and commitment :: "'a"
  assumes "hasPromised commitment"
    "\<forall> a. hasPromised a \<longrightarrow> undertakingBegun a"
    "\<not> finished commitment"
  shows "undertakingBegun commitment \<and> \<not> finished commitment"
  using assms by blast

lemma the_baptismal_promise_falls_outside_an_exhaustive_restriction_to_supererogatory_matter:
  fixes vowed necessaryForSalvation supererogatory :: "'a \<Rightarrow> bool"
    and baptismalPromise :: "'a"
  assumes "vowed baptismalPromise"
    "necessaryForSalvation baptismalPromise"
    "\<forall> a. necessaryForSalvation a \<longrightarrow> \<not> supererogatory a"
  shows "\<not> (\<forall> a. vowed a \<longrightarrow> supererogatory a)"
  using assms by blast

lemma mention_of_jephthah_among_the_faithful_does_not_by_itself_authorize_every_deed_in_his_narrative:
  fixes praisedForFaith :: "'p \<Rightarrow> bool"
    and performs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and permissible :: "'a \<Rightarrow> bool"
    and jephthah :: "'p"
    and wrongfulDeed :: "'a"
  assumes "praisedForFaith jephthah"
    "performs jephthah wrongfulDeed"
    "\<not> permissible wrongfulDeed"
  shows "\<not> (\<forall> p a. praisedForFaith p \<longrightarrow> performs p a \<longrightarrow> permissible a)"
  using assms by blast

lemma the_existence_of_an_imprudent_undertaking_distinguishes_what_is_in_fact_vowed_from_what_is_fitting_to_vow:
  fixes promised fittingMatter :: "'a \<Rightarrow> bool"
    and imprudentAct :: "'a"
  assumes "promised imprudentAct"
    "\<not> fittingMatter imprudentAct"
  shows "\<not> (\<forall> a. promised a \<longrightarrow> fittingMatter a)"
  using assms by blast

lemma deuteronomy_permits_omission_of_the_vow_before_it_is_made:
  fixes mayRefrain absolutelyRequired :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "mayRefrain undertaking"
    "\<forall> a. absolutelyRequired a \<longrightarrow> \<not> mayRefrain a"
  shows "\<not> absolutelyRequired undertaking"
  using assms by blast

lemma aquinas_can_include_the_common_baptismal_vow_even_where_its_good_is_necessary_for_salvation:
  fixes baptism :: "'a" and common particular vow renounces voluntary neededForSalvation :: "'a \<Rightarrow> bool"
  assumes baptismal: "common baptism" and renunciation: "renounces baptism"
    and inclusion: "\<forall>a. common a \<longrightarrow> vow a" and distinction: "\<forall>a. common a \<longrightarrow> \<not> particular a"
    and freedom: "voluntary baptism" and salvific: "neededForSalvation baptism"
  shows "(vow baptism \<and> renounces baptism \<and> voluntary baptism \<and> neededForSalvation baptism) \<and>
     \<not> (\<forall>a. vow a \<longrightarrow> \<not> neededForSalvation a)"
proof -
  have baptismalCase: "(vow baptism \<and> renounces baptism) \<and> \<not> (\<forall>a. vow a \<longrightarrow> particular a)"
    by (rule the_common_baptismal_renunciation_is_an_instance_of_a_vow[where baptism=baptism and common=common and particular=particular and vow=vow and renounces=renounces, OF baptismal renunciation inclusion distinction])
  from baptismalCase freedom salvific show ?thesis by blast
qed

lemma an_undertaking_with_an_open_outcome_does_not_bind_a_person_to_perform_an_intrinsically_wrong_act:
  fixes intrinsicallyWrong permitted obligatoryInFidelity :: "'a \<Rightarrow> bool"
    and outcome :: "'a"
  assumes "intrinsicallyWrong outcome"
    "\<forall> a. intrinsicallyWrong a \<longrightarrow> \<not> permitted a"
    "\<forall> a. obligatoryInFidelity a \<longrightarrow> permitted a"
  shows "\<not> obligatoryInFidelity outcome"
  using assms by blast

lemma a_vow_of_ascetic_practice_is_limited_by_the_requirement_of_reasonable_service:
  fixes measuredByReason virtuous fittingMatter :: "'a \<Rightarrow> bool"
    and burdensomePractice :: "'a"
  assumes "\<not> measuredByReason burdensomePractice"
    "\<forall> a. virtuous a \<longrightarrow> measuredByReason a"
    "\<forall> a. fittingMatter a \<longrightarrow> virtuous a"
  shows "\<not> fittingMatter burdensomePractice"
  using assms by blast

lemma the_objection_from_human_promises_equates_lack_of_a_civil_action_with_absence_of_any_obligation:
  fixes civilAction dutyOfFidelity :: "'a \<Rightarrow> bool"
    and simplePromise :: "'a"
  assumes "\<not> civilAction simplePromise"
    "\<forall> a. dutyOfFidelity a \<longrightarrow> civilAction a"
  shows "\<not> dutyOfFidelity simplePromise"
  using assms by blast

lemma a_monasterys_refusal_can_make_entry_at_that_particular_house_impossible:
  fixes acceptsApplicant applicantCanEnter :: "'h \<Rightarrow> bool"
    and house :: "'h"
  assumes "\<not> acceptsApplicant house"
    "\<forall> h. applicantCanEnter h \<longrightarrow> acceptsApplicant h"
  shows "\<not> applicantCanEnter house"
  using assms by blast

lemma the_objection_about_delay_assumes_all_binding_promises_are_due_for_immediate_performance:
  fixes dueNow bindingPromise :: "'a \<Rightarrow> bool"
    and conditionalVow :: "'a"
  assumes "\<not> dueNow conditionalVow"
    "\<forall> a. bindingPromise a \<longrightarrow> dueNow a"
  shows "\<not> bindingPromise conditionalVow"
  using assms by blast

lemma ecclesiastes_distinguishes_not_vowing_from_vowing_and_failing_to_render_what_was_promised:
  fixes validVow dueFulfillment :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "validVow undertaking"
    "\<forall> a. validVow a \<longrightarrow> dueFulfillment a"
  shows "dueFulfillment undertaking"
  using assms by blast

lemma a_natural_duty_of_fidelity_can_survive_the_absence_of_further_conditions_for_civil_enforcement:
  fixes madePromise naturalFidelity civilAction :: "'a \<Rightarrow> bool"
    and simplePromise :: "'a"
  assumes "madePromise simplePromise"
    "\<forall> a. madePromise a \<longrightarrow> naturalFidelity a"
    "\<not> civilAction simplePromise"
  shows "naturalFidelity simplePromise \<and> \<not> civilAction simplePromise"
  using assms by blast

datatype scope_of_entry_vow = Enter_Religious_Life | Enter_This_House
datatype religious_house = Originally_Preferred | Alternative_House

fun meets_principal_object :: "scope_of_entry_vow \<Rightarrow> religious_house \<Rightarrow> bool" where
  "meets_principal_object Enter_Religious_Life h = True"
| "meets_principal_object Enter_This_House h = (h = Originally_Preferred)"

lemma a_second_house_can_fulfill_a_general_vow_of_entry_but_not_a_vow_specifically_to_enter_the_first:
  "meets_principal_object Enter_Religious_Life Alternative_House \<and>
    \<not> meets_principal_object Enter_This_House Alternative_House"
  by simp

lemma a_vow_with_a_future_due_time_can_bind_before_immediate_performance_is_owed:
  fixes binds dueNow conditionSatisfied :: "'t \<Rightarrow> bool"
    and earlier :: "'t"
  assumes "binds earlier"
    "\<not> conditionSatisfied earlier"
    "\<forall> t. dueNow t \<longrightarrow> conditionSatisfied t"
  shows "binds earlier \<and> \<not> dueNow earlier"
  using assms by blast

lemma lombards_attestation_of_a_voluntary_divine_promise_can_be_wholly_inward:
  fixes v :: "'u" and inward outward :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and voluntary toGod concerningGod :: "'p \<Rightarrow> bool"
  assumes proper: "IsProperVow (\<lambda>u p. inward u p \<or> outward u p) voluntary toGod concerningGod v"
    and unspoken: "\<forall>p. \<not> outward v p"
  shows "\<exists>p. inward v p \<and> voluntary p \<and> toGod p \<and> concerningGod p"
proof -
  note attestation = a_proper_vow_attests_a_voluntary_promise_to_god_concerning_the_things_of_god[
    where attests="\<lambda>u p. inward u p \<or> outward u p" and v=v and voluntary=voluntary
    and toGod=toGod and concerningGod=concerningGod, OF proper]
  from attestation unspoken show ?thesis by blast
qed

end
