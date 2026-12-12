theory Aquinas_TheLimitsOfNaturalJudgmentAndThePossibilityOfError
  imports Aquinas_TheTruthOfPredicationAndTheActThatGraspsIt
begin

lemma an_obstinate_judgment_can_support_the_existence_of_an_error_without_making_every_judgment_of_its_author_false:
  fixes rash sound :: "'kind"
    and judged obstinate falseJudgment :: "'kind \<Rightarrow> bool"
  assumes "judged rash \<and> obstinate rash \<and> judged sound \<and> \<not> falseJudgment sound"
    "\<forall> x. obstinate x \<longrightarrow> falseJudgment x"
  shows "(\<exists> x. judged x \<and> falseJudgment x) \<and> \<not> (\<forall> x. judged x \<longrightarrow> falseJudgment x)"
  using assms by blast

lemma acquiring_knowledge_of_a_hitherto_unknown_truth_does_not_establish_that_its_contrary_was_previously_believed:
  fixes mystery :: "'kind"
    and knewBefore learnedLater affirmedContrary :: "'kind \<Rightarrow> bool"
  assumes "\<not> knewBefore mystery \<and> learnedLater mystery"
    "\<not> affirmedContrary mystery"
  shows "(\<exists> x. \<not> knewBefore x \<and> learnedLater x) \<and> \<not> (\<forall> x. \<not> knewBefore x \<longrightarrow> affirmedContrary x)"
  using assms by blast

lemma the_loss_of_right_direction_toward_wisdom_is_compatible_with_the_retention_of_a_natural_intellectual_power:
  fixes fallen :: "'person"
    and fact :: "'kind"
    and naturalTruth :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and rightlyDirected :: "'person \<Rightarrow> bool"
  assumes "naturalTruth fact \<and> knows fallen fact"
    "\<not> rightlyDirected fallen"
  shows "(\<exists> p. naturalTruth p \<and> knows fallen p) \<and> \<not> (\<forall> a. (\<exists> p. naturalTruth p \<and> knows a p) \<longrightarrow> rightlyDirected a)"
  using assms by blast

lemma factivity_of_understanding_excludes_understanding_a_false_claim_and_leaves_open_believing_one:
  fixes item :: "'kind"
    and understands believes trueOf :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. understands x \<longrightarrow> trueOf x"
    "believes item \<and> \<not> trueOf item"
  shows "\<not> understands item \<and> \<not> (\<forall> x. believes x \<longrightarrow> understands x)"
  using assms by blast

lemma a_definition_can_fail_by_being_applied_to_another_subject_or_by_having_no_joint_instance:
  fixes correctSubject wrongSubject :: "'kind"
    and account fourFooted flying :: "'kind \<Rightarrow> bool"
  assumes "account correctSubject \<and> \<not> account wrongSubject"
    "\<forall> x. fourFooted x \<longrightarrow> \<not> flying x"
  shows "(\<exists> x. account x) \<and> (\<not> account wrongSubject \<and> correctSubject \<noteq> wrongSubject) \<and> \<not> (\<exists> x. fourFooted x \<and> flying x)"
  using assms by metis

lemma a_simple_object_that_is_either_grasped_as_it_is_or_wholly_missed_has_no_third_case_of_false_apprehension:
  fixes simple grasped correct :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. simple x \<longrightarrow> (grasped x \<and> correct x) \<or> \<not> grasped x"
  shows "\<forall> x. simple x \<longrightarrow> \<not> (grasped x \<and> \<not> correct x)"
  using assms by blast

lemma two_possible_divine_dispositions_with_the_same_natural_description_cannot_be_decided_by_a_rule_using_only_that_description:
  fixes ordinary extraordinary :: "'person"
    and naturalData :: "'person \<Rightarrow> 'kind"
    and disposition :: "'person \<Rightarrow> bool"
  assumes "naturalData ordinary = naturalData extraordinary"
    "\<not> disposition ordinary \<and> disposition extraordinary"
  shows "\<not> (\<exists>criterion :: 'kind \<Rightarrow> bool. \<forall> x. criterion (naturalData x) \<longleftrightarrow> disposition x)"
  using assms by metis

lemma the_resurrection_and_the_divinity_of_christ_refute_unconditional_denials_that_outstrip_the_natural_evidence:
  fixes deceased christ :: "'kind"
    and dead human willRise isGod :: "'kind \<Rightarrow> bool"
  assumes "dead deceased \<and> human christ"
    "willRise deceased \<and> isGod christ"
  shows "(\<not> (\<forall> x. dead x \<longrightarrow> \<not> willRise x) \<and> \<not> (\<forall> x. human x \<longrightarrow> \<not> isGod x)) \<and> (dead deceased \<and> human christ)"
  using assms by blast

lemma the_single_reply_distinguishes_a_defective_use_of_will_a_lack_of_revelation_and_a_fault_in_attributing_what_a_nature_does_not_determine:
  fixes undisclosed :: "'kind"
    and natural warranted extraordinary known wronglyAffirmed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. warranted p \<longrightarrow> natural p"
    "\<forall> p. extraordinary p \<longrightarrow> \<not> natural p"
    "extraordinary undisclosed"
    "\<not> wronglyAffirmed undisclosed"
    "\<forall> p. natural p \<longrightarrow> known p"
  shows "\<not> warranted undisclosed \<and> \<not> wronglyAffirmed undisclosed \<and> (\<forall> p. natural p \<longrightarrow> known p)"
  using natural_competence_does_not_warrant_a_supernatural_denial[where naturallyFollows=natural and warrantedNaturally=warranted and supernatural=extraordinary] assms by blast

end
