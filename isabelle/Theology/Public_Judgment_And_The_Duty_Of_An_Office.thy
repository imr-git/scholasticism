theory Public_Judgment_And_The_Duty_Of_An_Office
  imports Acting_For_The_Church_And_Retaining_Orders
begin

lemma augustines_rule_against_shunning_gods_sacrament_yields_permission_to_receive_here_only_under_an_additional_identification:
  fixes occasion :: "'a"
    and sacrament forbiddenToShun mustAcceptHere :: "'a \<Rightarrow> bool"
  assumes "sacrament occasion"
    "\<forall> a. sacrament a \<longrightarrow> forbiddenToShun a"
    "\<forall> a. forbiddenToShun a \<longrightarrow> mustAcceptHere a"
  shows "mustAcceptHere occasion"
  using assms by blast

lemma the_same_consecrated_gift_can_be_venerated_and_later_received_lawfully_after_the_first_ministers_administration_is_declined:
  fixes host :: "'h"
    and consecrated reserved adore licitHere licitLater :: "'h \<Rightarrow> bool"
  assumes "consecrated host"
    "reserved host"
    "\<not> licitHere host"
    "\<forall> h. consecrated h \<longrightarrow> adore h"
    "\<forall> h. consecrated h \<longrightarrow> reserved h \<longrightarrow> licitLater h"
  shows "(adore host \<and> \<not> licitHere host \<and> licitLater host) \<and> \<not> (\<forall> h. adore h \<longrightarrow> licitHere h)"
  using assms by blast

lemma the_objection_moves_from_the_figure_of_the_mystical_body_to_a_members_permission_to_share_in_a_particular_offering:
  fixes offering :: "'r"
    and containsBody figuresUnity permitted :: "'r \<Rightarrow> bool"
  assumes "containsBody offering"
    "\<forall> r. containsBody r \<longrightarrow> figuresUnity r"
    "\<forall> r. figuresUnity r \<longrightarrow> permitted r"
  shows "permitted offering"
  using assms by blast

lemma a_sacrament_can_signify_the_unity_which_its_unworthy_minister_or_recipient_fails_to_share_as_fruit:
  fixes minister :: "'p"
    and handlesTrueBody worthy enjoysUnity :: "'p \<Rightarrow> bool"
  assumes "handlesTrueBody minister"
    "\<not> worthy minister"
    "\<forall> p. enjoysUnity p \<longrightarrow> worthy p"
  shows "(handlesTrueBody minister \<and> \<not> enjoysUnity minister) \<and> \<not> (\<forall> p. handlesTrueBody p \<longrightarrow> enjoysUnity p)"
  by (rule augustines_condition_of_formed_faith_restricts_spiritual_eating_without_excluding_every_sacramental_reception[where person=minister and outward=handlesTrueBody and spiritual=enjoysUnity and formed=worthy, OF assms(1-3)])

lemma a_disciplinary_prohibition_for_a_lesser_fault_with_a_graver_unprohibited_case_challenges_a_rule_ordered_only_by_gravity:
  fixes lesser graver :: "'f"
    and moreGrave :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and hearingForbidden :: "'f \<Rightarrow> bool"
  assumes "moreGrave graver lesser"
    "\<not> hearingForbidden graver"
    "\<forall> a b. moreGrave a b \<longrightarrow> hearingForbidden b \<longrightarrow> hearingForbidden a"
  shows "\<not> hearingForbidden lesser"
  using assms by blast

lemma a_sentence_or_judicial_confession_or_indisputably_public_fact_supplies_the_notoriety_required_by_the_specific_prohibition:
  fixes publicCase hidden :: "'p"
    and convicted confessed manifest notorious barred :: "'p \<Rightarrow> bool"
  assumes "convicted publicCase \<or> confessed publicCase \<or> manifest publicCase"
    "\<forall> p. notorious p \<longleftrightarrow> (convicted p \<or> confessed p \<or> manifest p)"
    "\<not> convicted hidden \<and> \<not> confessed hidden \<and> \<not> manifest hidden"
    "\<forall> p. barred p \<longleftrightarrow> notorious p"
  shows "(barred publicCase \<and> \<not> barred hidden) \<and> publicCase \<noteq> hidden"
  using assms by metis

lemma gregorys_account_of_hermenegild_exhibits_a_refusal_of_a_specific_administration_that_is_compatible_with_devotion:
  fixes son :: "'p"
    and devoted offered accepts :: "'p \<Rightarrow> bool"
  assumes "devoted son"
    "offered son"
    "\<not> accepts son"
  shows "(devoted son \<and> offered son \<and> \<not> accepts son) \<and> \<not> (\<forall> p. devoted p \<longrightarrow> offered p \<longrightarrow> accepts p)"
  using assms by blast

lemma the_ministers_private_fault_and_the_public_ground_for_another_persons_withdrawal_can_have_different_extensions:
  fixes hidden sentenced :: "'p"
    and suspected condemned forbiddenToAttend wrongForMinister :: "'p \<Rightarrow> bool"
  assumes "suspected hidden"
    "\<not> condemned hidden"
    "wrongForMinister hidden"
    "condemned sentenced"
    "\<forall> p. forbiddenToAttend p \<longrightarrow> condemned p"
    "\<forall> p. condemned p \<longrightarrow> forbiddenToAttend p"
  shows "(wrongForMinister hidden \<and> \<not> forbiddenToAttend hidden) \<and> forbiddenToAttend sentenced \<and> \<not> (\<forall> p. wrongForMinister p \<longrightarrow> forbiddenToAttend p)"
proof -
  have h: "suspected hidden \<and> \<not> forbiddenToAttend hidden" by (rule private_suspicion_cannot_establish_the_public_prohibition_of_communion_with_a_minister[where minister=hidden and suspected=suspected and publiclyCondemned=condemned and forbiddenToAssist=forbiddenToAttend, OF assms(1,2,5)])
  from h assms(3,4,6) show ?thesis by blast
qed

lemma extending_the_recipient_based_condition_for_other_ministries_to_every_priestly_duty_would_exempt_an_unassigned_priest:
  fixes priest :: "'p"
    and assigned dutyToCelebrate owesRecipientService :: "'p \<Rightarrow> bool"
  assumes "\<not> assigned priest"
    "\<forall> p. owesRecipientService p \<longrightarrow> assigned p"
    "\<forall> p. dutyToCelebrate p \<longrightarrow> owesRecipientService p"
  shows "\<not> dutyToCelebrate priest"
  using assms by blast

lemma the_duty_attached_to_the_eucharistic_offering_can_bind_a_priest_who_lacks_a_charge_to_administer_other_sacraments:
  fixes priest :: "'p"
    and ordered assigned owesOffering owesParochialService :: "'p \<Rightarrow> bool"
  assumes "ordered priest"
    "\<not> assigned priest"
    "\<forall> p. ordered p \<longrightarrow> owesOffering p"
    "\<forall> p. owesParochialService p \<longrightarrow> assigned p"
  shows "(owesOffering priest \<and> \<not> owesParochialService priest) \<and> \<not> (\<forall> p. owesOffering p \<longrightarrow> assigned p)"
  using assms by blast

lemma the_no_conflict_rule_exempts_a_forbidden_priest_if_the_obligation_is_construed_as_celebrating_in_his_present_state:
  fixes priest :: "'p"
    and mayActNow mustActNow :: "'p \<Rightarrow> bool"
  assumes "\<not> mayActNow priest"
    "\<forall> p. mustActNow p \<longrightarrow> mayActNow p"
  shows "\<not> mustActNow priest"
  using assms by blast

lemma deprivation_by_sentence_and_fault_open_to_repentance_produce_different_results_for_the_present_obligation:
  fixes barred unbarred :: "'p"
    and sentence duty lostFruit pathByRepentance :: "'p \<Rightarrow> bool"
  assumes "sentence barred"
    "\<forall> p. sentence p \<longrightarrow> \<not> duty p \<and> lostFruit p"
    "\<not> sentence unbarred"
    "\<forall> p. \<not> sentence p \<longrightarrow> duty p \<and> pathByRepentance p"
  shows "(\<not> duty barred \<and> lostFruit barred) \<and> (duty unbarred \<and> pathByRepentance unbarred) \<and> barred \<noteq> unbarred"
  using assms by metis

lemma retained_priestly_dignity_in_a_physically_impeded_minister_challenges_an_unqualified_duty_of_immediate_exercise:
  fixes priest :: "'p"
    and ordered able obligedNow :: "'p \<Rightarrow> bool"
  assumes "ordered priest"
    "\<not> able priest"
    "\<forall> p. obligedNow p \<longrightarrow> able p"
  shows "(ordered priest \<and> \<not> obligedNow priest) \<and> \<not> (\<forall> p. ordered p \<longrightarrow> obligedNow p)"
  using assms by blast

lemma an_impediment_to_public_celebration_and_an_inability_to_celebrate_at_all_are_different_conditions_in_the_final_example:
  fixes restricted unable :: "'p"
    and ordered publicExercise privateExercise :: "'p \<Rightarrow> bool"
  assumes "ordered restricted \<and> ordered unable"
    "\<not> publicExercise restricted"
    "privateExercise restricted"
    "\<not> privateExercise unable"
  shows "(ordered restricted \<and> \<not> publicExercise restricted \<and> privateExercise restricted) \<and> (ordered unable \<and> \<not> privateExercise unable) \<and> restricted \<noteq> unable"
  using assms by metis

lemma the_prayer_weighing_neglect_more_gravely_than_fear_of_unworthiness_does_not_treat_refusal_on_that_ground_as_faultless:
  fixes unworthy neglect :: "'a"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and fault :: "'a \<Rightarrow> bool"
  assumes "graver neglect unworthy"
    "fault unworthy"
    "\<forall> a b. graver a b \<longrightarrow> fault b \<longrightarrow> fault a"
  shows "fault unworthy \<and> fault neglect"
  using assms by blast

lemma an_opportunity_to_offer_to_god_can_arise_without_parochial_charge_so_total_voluntary_refusal_leaves_a_duty_undischarged:
  fixes priest :: "'p"
    and hasGift occasion assigned owesSome neverCelebrates dischargesDuty :: "'p \<Rightarrow> bool"
  assumes "hasGift priest"
    "occasion priest"
    "\<not> assigned priest"
    "\<forall> p. hasGift p \<and> occasion p \<longrightarrow> owesSome p"
    "neverCelebrates priest"
    "\<forall> p. owesSome p \<longrightarrow> neverCelebrates p \<longrightarrow> \<not> dischargesDuty p"
  shows "(owesSome priest \<and> \<not> assigned priest) \<and> \<not> dischargesDuty priest"
proof -
  have no: "\<not> dischargesDuty priest" by (rule an_office_ordered_to_worship_precludes_a_permanent_voluntary_refusal_of_its_act[where priest=priest and canCelebrate="\<lambda>p. hasGift p \<and> occasion p" and owesSomeCelebration=owesSome and resolvesNeverToCelebrate=neverCelebrates and dischargesDuty=dischargesDuty], use assms in auto)
  from no assms(1-4) show ?thesis by blast
qed

end
