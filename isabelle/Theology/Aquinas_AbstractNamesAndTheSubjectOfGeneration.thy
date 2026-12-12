theory Aquinas_AbstractNamesAndTheSubjectOfGeneration
  imports Aquinas_TheReferenceOfGodInAGenerationStatement
begin

lemma augustines_two_occurrences_of_wisdom_can_identify_one_perfection_while_the_personal_origin_remains_directed:
  fixes father son :: "'person"
    and wisdom :: "'person \<Rightarrow> 'kind"
    and arises :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "arises son father"
    "\<forall> p. \<not> arises p p"
    "wisdom son = wisdom father"
  shows "(\<exists> p q. arises p q \<and> wisdom p = wisdom q \<and> p \<noteq> q) \<and> \<not> (\<forall> p q. arises p q \<longrightarrow> wisdom p \<noteq> wisdom q)"
  using two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication[where father=father and son=son and wisdom=wisdom and fromPerson=arises, OF assms] assms by blast

lemma transferring_the_birth_of_a_subject_to_every_inherent_item_would_include_the_nature_in_the_son:
  fixes son :: "'person"
    and deity :: "'kind"
    and inSubject :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and born :: "'person \<Rightarrow> bool"
    and comesToBe :: "'kind \<Rightarrow> bool"
  assumes "born son"
    "inSubject deity son"
    "\<forall> p n. born p \<longrightarrow> inSubject n p \<longrightarrow> comesToBe n"
  shows "comesToBe deity \<and> (\<exists> p. born p \<and> inSubject deity p)"
  using assms by blast

lemma unrestricted_substitution_of_names_with_the_same_signification_transfers_both_occurrences_in_a_generation_statement:
  fixes god essence :: "'kind"
    and signifies :: "'kind \<Rightarrow> 'person"
    and sentence :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "signifies god = signifies essence"
    "sentence god god"
    "\<forall> x y z. signifies x = signifies y \<longrightarrow> sentence x z \<longrightarrow> sentence y z"
    "\<forall> x y z. signifies x = signifies y \<longrightarrow> sentence z x \<longrightarrow> sentence z y"
  shows "sentence essence god \<and> sentence essence essence"
  using assms by metis

lemma the_objection_needs_a_rule_from_predication_to_personal_reference_before_fatherhood_can_transfer:
  fixes essence :: "'kind"
    and father :: "'person"
    and predicated canRefer :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> bool"
    and takesVerb :: "'kind \<Rightarrow> bool"
  assumes "predicated essence father"
    "acts father"
    "\<forall> n p. predicated n p \<longrightarrow> canRefer n p"
    "\<forall> n p. canRefer n p \<longrightarrow> acts p \<longrightarrow> takesVerb n"
  shows "canRefer essence father \<and> takesVerb essence"
  using assms by blast

lemma erasing_the_subject_supplied_by_thing_would_make_the_affirmative_and_negative_contradict_each_other:
  fixes personalThing essentialThing :: "'kind"
    and generating :: "'kind \<Rightarrow> bool"
  assumes "generating personalThing"
    "\<not> generating essentialThing"
  shows "personalThing \<noteq> essentialThing \<and> \<not> (\<forall> x y. generating x \<longrightarrow> \<not> generating y \<longrightarrow> x = y)"
  using assms by metis

lemma taking_the_whole_deity_as_the_direct_object_of_personal_origination_would_require_its_generation_or_spiration:
  fixes father :: "'person"
    and deity :: "'kind"
    and source generates spirates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "source father deity"
    "\<forall> p x. source p x \<longrightarrow> generates p x \<or> spirates p x"
  shows "(generates father deity \<or> spirates father deity) \<and> \<not> (\<not> generates father deity \<and> \<not> spirates father deity)"
  using assms by blast

lemma one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "begets father son"
    "nature father = nature son"
    "\<forall> n. \<not> produces n n"
  shows "begets father son \<and> \<not> produces (nature father) (nature son)"
  using substituting_the_same_reality_for_its_begetter_would_give_self_generation[where subject="nature father" and object="nature son" and generates=produces, OF assms(2,3)] assms by blast

lemma the_joachim_substitution_reported_by_aquinas_fails_when_one_pairs_the_same_nature_with_distinct_personal_subjects:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essentialBirth :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "begets father son"
    "nature father = nature son"
    "\<forall> x. \<not> essentialBirth x x"
  shows "(begets father son \<and> \<not> essentialBirth (nature father) (nature son)) \<and> \<not> (\<forall> p q. begets p q \<longrightarrow> essentialBirth (nature p) (nature q))"
  using one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation[where father=father and son=son and nature=nature and begets=begets and produces=essentialBirth, OF assms] by blast

lemma the_concrete_subject_can_name_the_generator_where_the_abstract_essence_cannot_identify_a_personal_offspring:
  fixes concrete abstract :: "'kind"
    and namesOffspring relative essential :: "'kind \<Rightarrow> bool"
  assumes "namesOffspring concrete"
    "essential abstract"
    "\<forall> n. namesOffspring n \<longrightarrow> relative n"
    "\<forall> n. relative n \<longrightarrow> \<not> essential n"
  shows "(namesOffspring concrete \<and> \<not> namesOffspring abstract) \<and> concrete \<noteq> abstract"
  using a_relative_offspring_term_cannot_name_nature_as_such[where occurrence=abstract and namesOffspring=namesOffspring and relative=relative and signifiesEssence=essential, OF assms(3,4,2)] assms by metis

lemma the_personal_exposition_of_essence_from_essence_keeps_the_origin_and_the_single_thing_communicated:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. \<not> begets p p"
    "nature son = nature father"
  shows "(begets father son \<and> son \<noteq> father) \<and> nature son = nature father \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q)"
  using to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son[where father=father and son=son and nature=nature and begets=begets, OF assms] assms by blast

lemma the_appeal_to_acts_of_subjects_supports_a_relative_order_among_abstract_expressions:
  fixes nature wisdom essence :: "'kind"
    and actLinked :: "'kind \<Rightarrow> bool"
    and closer :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actLinked nature \<and> actLinked wisdom"
    "\<not> actLinked essence"
    "\<forall> n m. actLinked n \<longrightarrow> \<not> actLinked m \<longrightarrow> closer n m"
  shows "closer nature essence \<and> closer wisdom essence \<and> \<not> (\<forall> n. actLinked n)"
  using assms by blast

lemma a_numerically_identical_nature_received_by_the_son_fails_the_condition_for_generation_even_by_accident:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and received newlyBegun bornDirect bornIncident :: "'kind \<Rightarrow> bool"
  assumes "nature son = nature father"
    "received (nature son)"
    "\<not> newlyBegun (nature father)"
    "\<forall> n. bornDirect n \<longrightarrow> newlyBegun n"
    "\<forall> n. bornIncident n \<longrightarrow> newlyBegun n"
  shows "(\<not> bornDirect (nature son) \<and> \<not> bornIncident (nature son)) \<and> \<not> (\<forall> n. received n \<longrightarrow> bornIncident n)"
  proof -
  have none: "\<not> newlyBegun (nature son)" using assms(1,3) by simp
  have inc: "\<not> bornIncident (nature son)" using none assms(5) by blast
  show ?thesis using received_in_birth_does_not_mean_itself_born[where godhead="nature son" and receivedInBirth=received and born=bornIncident, OF assms(2) inc] inc none assms(4) by blast
qed

lemma sameness_of_the_reality_signified_does_not_make_distinct_modes_of_speaking_interchangeable:
  fixes god essence :: "'kind"
    and signifies :: "'kind \<Rightarrow> 'person"
    and denotesBearer properSubject :: "'kind \<Rightarrow> bool"
  assumes "signifies god = signifies essence"
    "denotesBearer god \<and> \<not> denotesBearer essence"
    "\<forall> n. properSubject n \<longleftrightarrow> denotesBearer n"
  shows "properSubject god \<and> \<not> properSubject essence \<and> \<not> (\<forall> n m. signifies n = signifies m \<longrightarrow> (properSubject n \<longleftrightarrow> properSubject m))"
  using assms by metis

lemma identity_predication_and_universal_predication_do_not_have_the_same_rule_of_personal_reference:
  fixes essence universalName :: "'kind"
    and father individual :: "'person"
    and predicable stands :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and common :: "'kind \<Rightarrow> bool"
  assumes "predicable essence father \<and> \<not> stands essence father"
    "common universalName \<and> predicable universalName individual"
    "\<forall> n p. common n \<longrightarrow> predicable n p \<longrightarrow> stands n p"
  shows "stands universalName individual \<and> \<not> common essence \<and> \<not> (\<forall> n p. predicable n p \<longrightarrow> stands n p)"
  using assms by blast

lemma the_personal_subject_supplied_by_a_substantive_and_the_abstract_subject_can_receive_opposite_truth_values:
  fixes personalReading essentialReading :: "'kind"
    and subject :: "'kind \<Rightarrow> 'kind"
    and generating :: "'kind \<Rightarrow> bool"
  assumes "generating (subject personalReading)"
    "\<not> generating (subject essentialReading)"
  shows "subject personalReading \<noteq> subject essentialReading \<and> \<not> (\<exists> x. generating x \<and> \<not> generating x)"
  using assms by metis

lemma a_principle_of_all_the_other_persons_in_a_group_need_not_be_the_principle_of_himself:
  fixes father son spirit :: "'person"
    and member :: "'person \<Rightarrow> bool"
    and source :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. member p \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
    "source father son \<and> source father spirit"
    "\<not> source father father"
  shows "(\<forall> p. member p \<longrightarrow> p \<noteq> father \<longrightarrow> source father p) \<and> \<not> (\<forall> p. member p \<longrightarrow> source father p)"
  using assms by metis

lemma communicating_the_deity_in_two_personal_origins_does_not_produce_the_common_nature:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "originates father son"
    "originates father spirit"
    "\<forall> p q. originates p q \<longrightarrow> nature p = nature q"
    "\<forall> n. \<not> produces n n"
  shows "(nature father = nature son \<and> nature father = nature spirit) \<and> \<not> produces (nature father) (nature son) \<and> \<not> produces (nature father) (nature spirit)"
  using one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation[where father=father and son=son and nature=nature and begets=originates and produces=produces] one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation[where father=father and son=spirit and nature=nature and begets=originates and produces=produces] assms by blast

end
