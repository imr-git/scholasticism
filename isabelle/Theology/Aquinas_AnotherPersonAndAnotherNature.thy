theory Aquinas_AnotherPersonAndAnotherNature
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments Lombard_Essence_And_Origin_Arguments Lombard_Predication_Arguments Aquinas_AThreefoldPersonalCountWithinOneNature
begin

lemma augustines_exclusion_of_diversity_would_preclude_another_subject_if_other_always_signified_another_essence:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and other diverse :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p q. other p q \<longrightarrow> nature p \<noteq> nature q"
    "\<forall> p q. nature p \<noteq> nature q \<longrightarrow> diverse p q"
    "\<not> diverse son father"
  shows "\<not> other son father \<and> \<not> (\<exists> p. p = son \<and> other p father)"
  using assms by blast

lemma a_difference_required_for_each_otherness_would_contradict_ambrose_only_if_it_were_a_substantial_difference:
  fixes son father :: "'person"
    and other :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and different :: "'kind \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p q. other p q \<longrightarrow> (\<exists> k. different k p q)"
    "\<forall> k p q. different k p q \<longrightarrow> nature p \<noteq> nature q"
    "nature son = nature father"
  shows "(\<not> (\<exists> k. different k son father)) \<and> \<not> other son father"
  using assms by blast

lemma deriving_alien_from_other_would_preclude_personal_otherness_under_hilarys_exclusion:
  fixes son father :: "'kind"
    and alien other :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> alien son father"
    "\<forall> p q. other p q \<longrightarrow> alien p q"
  shows "\<not> other son father \<and> \<not> (other son father \<and> son \<noteq> father)"
  using assms by blast

lemma equating_the_truth_conditions_of_alius_and_aliud_would_transfer_a_personal_distinction_to_nature:
  fixes son father :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and masculine neuter :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "masculine son father"
    "\<forall> p q. masculine p q \<longrightarrow> neuter p q"
    "\<forall> p q. neuter p q \<longrightarrow> nature p \<noteq> nature q"
  shows "neuter son father \<and> nature son \<noteq> nature father"
  using assms by auto

lemma the_fulgentian_distinction_of_three_whos_and_one_what_supplies_no_second_essence:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
    "nature father = nature son \<and> nature father = nature spirit"
  shows "\<forall> p. p = father \<or> p = son \<or> p = spirit \<longrightarrow> (\<exists> q. (q = father \<or> q = son \<or> q = spirit) \<and> q \<noteq> p \<and> nature q = nature p)"
  using assms by metis

lemma two_opposed_readings_of_other_are_excluded_by_the_same_case_of_generation_under_a_common_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and generates separated namedOther :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "generates father son"
    "\<forall> p. \<not> generates p p"
    "nature father = nature son"
    "\<forall> p q. separated p q \<longrightarrow> nature p \<noteq> nature q"
    "\<forall> p q. p \<noteq> q \<longrightarrow> namedOther p q"
  shows "(father \<noteq> son \<and> namedOther father son \<and> \<not> separated father son) \<and> \<not> (\<forall> p q. namedOther p q \<longrightarrow> nature p \<noteq> nature q) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q)"
  proof -
  note h = distinction_by_generation_permits_other_personal_designations_without_either_separation_or_another_divinity[where father=father and son=son and nature=nature and generates=generates and separated=separated and namedOther=namedOther, OF assms]
  have d: "father \<noteq> son" using assms(1,2) by blast
  show ?thesis using d h assms(3) by blast
qed

lemma separation_disparity_and_alienation_would_each_remove_a_different_confessed_perfection:
  fixes father son :: "'kind"
    and separate disparate alien :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and parts :: "'kind \<Rightarrow> bool"
    and equal alike :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> parts father"
    "equal father son"
    "alike father son"
    "\<forall> p q. separate p q \<longrightarrow> parts p"
    "\<forall> p q. disparate p q \<longrightarrow> \<not> equal p q"
    "\<forall> p q. alien p q \<longrightarrow> \<not> alike p q"
  shows "\<not> separate father son \<and> \<not> disparate father son \<and> \<not> alien father son"
  using assms by blast

lemma one_son_does_not_make_the_divine_nature_private_to_one_bearer_or_remove_the_order_of_origin:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and filial divine :: "'person \<Rightarrow> bool"
    and generates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "filial son \<and> (\<forall> p. filial p \<longrightarrow> p = son)"
    "generates father son"
    "\<forall> p q. generates p q \<longrightarrow> \<not> generates q p"
    "divine father \<and> divine son \<and> nature father = nature son"
  shows "(\<forall> p q. filial p \<longrightarrow> filial q \<longrightarrow> p = q) \<and> (\<exists> p q. divine p \<and> divine q \<and> p \<noteq> q \<and> nature p = nature q) \<and> \<not> generates son father"
  using assms by metis

lemma a_term_with_a_true_intended_referent_can_also_direct_a_hearer_to_a_rival_referent:
  fixes speaker hearer :: "'person"
    and name lord idol :: "'kind"
    and intends hears :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "signifies name lord \<and> signifies name idol"
    "lord \<noteq> idol"
    "intends speaker name = lord"
    "hears hearer name = idol"
  shows "(signifies name (intends speaker name) \<and> signifies name (hears hearer name)) \<and> intends speaker name \<noteq> hears hearer name \<and> \<not> (\<forall> p q. intends p name = hears q name)"
  proof -
  have d: "intends speaker name \<noteq> hears hearer name" using assms by simp
  have x: "\<not> (\<forall>p q. intends p name = hears q name)" using d by blast
  show ?thesis using assms(1,3,4) d x by simp
qed

lemma the_gloss_on_hosea_tests_whether_having_a_sound_sense_is_enough_to_license_a_public_use:
  fixes issi baali :: "'kind"
    and soundSense recallsIdol licensed :: "'kind \<Rightarrow> bool"
  assumes "soundSense issi \<and> soundSense baali"
    "\<not> recallsIdol issi \<and> recallsIdol baali"
    "\<forall> n. soundSense n \<longrightarrow> \<not> recallsIdol n \<longrightarrow> licensed n"
    "\<forall> n. recallsIdol n \<longrightarrow> \<not> licensed n"
  shows "(licensed issi \<and> \<not> licensed baali) \<and> (\<exists> n. soundSense n \<and> \<not> licensed n) \<and> \<not> (\<forall> n. soundSense n \<longrightarrow> licensed n)"
  using a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol[where issi=issi and baali=baali and canMeanHusband=soundSense and canRecallIdol=recallsIdol and permissibleInWorship=licensed, OF assms] assms(1) by blast

lemma distinction_of_hypostasis_suffices_for_personal_otherness_while_natural_diversity_requires_another_essence:
  fixes son father :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "opposed son father"
    "\<forall> p. \<not> opposed p p"
    "nature son = nature father"
  shows "(son \<noteq> father \<and> nature son = nature father) \<and> \<not> (\<forall> p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  using another_person_with_the_same_nature[where son=son and father=father and nature=nature and opposes=opposed, OF assms] assms(3) by blast

lemma a_relative_property_treated_as_a_form_can_distinguish_hypostases_with_one_substantial_form:
  fixes father son :: "'person"
    and property form :: "'person \<Rightarrow> 'kind"
  assumes "property father \<noteq> property son"
    "form father = form son"
  shows "father \<noteq> son \<and> \<not> (\<forall> p q. property p \<noteq> property q \<longrightarrow> form p \<noteq> form q)"
  using different_personal_properties_require_distinct_bearers[where father=father and son=son and characteristic=property, OF assms(1)] assms by blast

lemma the_sons_origin_from_the_father_gives_another_subject_without_supplying_a_stranger:
  fixes son father :: "'kind"
    and fromSource alike alien :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromSource son father"
    "\<forall> p. \<not> fromSource p p"
    "alike son father"
    "\<forall> p q. alien p q \<longrightarrow> \<not> alike p q"
  shows "(son \<noteq> father \<and> \<not> alien son father) \<and> \<not> (\<forall> p q. p \<noteq> q \<longrightarrow> alien p q)"
  proof -
  have d: "son \<noteq> father" using assms(1) assms(2)[rule_format, of father] by auto
  have a: "\<not> alien son father" using assms(3) assms(4)[rule_format, of son father] by blast
  have x: "\<not> (\<forall>p q. p \<noteq> q \<longrightarrow> alien p q)" using d a by blast
  show ?thesis by (rule conjI[OF conjI[OF d a] x])
qed

lemma different_answers_to_who_and_the_same_answer_to_what_support_alius_and_unum_in_this_construction:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and generates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "generates father son"
    "\<forall> p. \<not> generates p p"
    "nature son = nature father"
  shows "(son \<noteq> father \<and> nature son = nature father) \<and> (father \<noteq> son \<and> nature father = nature son)"
  using to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son[where father=father and son=son and nature=nature and begets=generates, OF assms] by auto

end
