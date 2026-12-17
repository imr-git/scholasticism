theory Aquinas_RestFromInstitutionAndTheActivityThatSustainsTheWorld
  imports Aquinas_TheIntegrityOfTheWorldAndItsUltimatePerfection
begin

lemma the_fathers_continuing_work_in_john_excludes_rest_from_every_activity_when_rest_is_read_without_a_restriction:
  fixes conserving :: "'kind"
    and continues :: "'kind \<Rightarrow> bool"
    and absoluteRest :: "bool"
  assumes "continues conserving"
    "absoluteRest \<longrightarrow> (\<forall> w. \<not> continues w)"
  shows "\<not> absoluteRest \<and> (\<exists> w. continues w)"
  using assms by blast

lemma rest_understood_only_as_recovery_from_motion_or_fatigue_cannot_apply_to_an_immutable_unwearied_creator:
  fixes moved labored rest :: "bool"
  assumes "\<not> moved"
    "\<not> labored"
    "rest \<longrightarrow> moved \<or> labored"
  shows "\<not> rest \<and> (rest \<longrightarrow> \<not> (rest \<longrightarrow> moved \<or> labored))"
  using assms by blast

lemma reading_every_divine_verb_as_causing_a_human_to_perform_its_action_would_misread_the_creation_clause:
  fixes creating :: "'kind"
    and attributedToGod humanEnabled :: "'kind \<Rightarrow> bool"
  assumes "attributedToGod creating"
    "\<not> humanEnabled creating"
  shows "(attributedToGod creating \<and> \<not> humanEnabled creating) \<and> \<not> (\<forall> a. attributedToGod a \<longrightarrow> humanEnabled a)"
  using assms by blast

lemma genesis_specifies_what_god_rests_from_and_john_can_specify_a_different_work_that_continues:
  fixes creatures creator :: "'person"
    and praise institute govern :: "'kind"
    and continues restsFrom :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "continues creatures praise"
    "\<forall> a w. restsFrom a w \<longleftrightarrow> \<not> continues a w"
    "\<not> continues creator institute"
    "continues creator govern"
  shows "(restsFrom creator institute \<and> \<not> restsFrom creator govern \<and> institute \<noteq> govern) \<and> \<not> (\<forall> w. restsFrom creator w)"
  proof -
  note h = the_unceasing_acclamation_in_revelation_illustrates_rest_with_respect_to_a_specified_work[where creatures=creatures and creator=creator and praise=praise and institute=institute and govern=govern and continues=continues and restsFrom=restsFrom, OF assms]
  show ?thesis using h by blast
qed

lemma rest_from_wholly_new_institution_and_rest_in_divine_sufficiency_follow_from_different_premises:
  fixes work :: "'kind"
    and subsequent instituted needed :: "'kind \<Rightarrow> bool"
    and enjoysSelf :: "bool"
  assumes "\<forall> x. subsequent x \<longrightarrow> instituted x"
    "enjoysSelf"
    "enjoysSelf \<longrightarrow> (\<forall> x. \<not> needed x)"
    "subsequent work"
  shows "(instituted work \<and> \<not> needed work) \<and> (\<not> (\<exists> x. subsequent x \<and> \<not> instituted x)) \<and> (\<forall> x. \<not> needed x)"
  proof -
  note h = seventh_day_rest_and_divine_sufficiency[where subsequent=subsequent and institutedInPrinciple=instituted and neededForBeatitude=needed and enjoysSelf=enjoysSelf, OF assms(1,2,3)]
  show ?thesis using h assms(1,4) by blast
qed

lemma eternal_self_enjoyment_can_be_described_after_the_completed_works_without_having_begun_after_them:
  fixes before after :: "'kind"
    and enjoysSelf completed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. enjoysSelf t"
    "\<not> completed before \<and> completed after"
  shows "(enjoysSelf before \<and> enjoysSelf after \<and> before \<noteq> after) \<and> \<not> (\<forall> t. enjoysSelf t \<longrightarrow> completed t)"
  using assms by blast

lemma continuing_to_sustain_what_was_already_instituted_is_required_by_a_creatures_subsistence_on_the_seventh_day:
  fixes creature house :: "'person"
    and seventh :: "'kind"
    and subsists sustained established attended :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subsists creature seventh"
    "\<forall> k t. subsists k t \<longrightarrow> sustained k t"
    "\<forall> k. \<not> established k seventh"
    "subsists house seventh"
    "\<not> attended house seventh"
  shows "(sustained creature seventh \<and> \<not> established creature seventh) \<and> (subsists house seventh \<and> \<not> attended house seventh) \<and> \<not> (\<forall> k. \<not> sustained k seventh)"
  proof -
  note h = the_builders_departure_from_a_standing_house_does_not_model_the_creators_withdrawal_from_a_subsisting_creature[where creature=creature and house=house and seventh=seventh and subsists=subsists and sustained=sustained and established=established and attendedByBuilder=attended, OF assms]
  show ?thesis using h by blast
qed

lemma cessation_of_initial_production_and_absence_of_outward_need_do_not_require_a_prior_bodily_effort:
  fixes institutes outwardNeed fatigue :: "bool"
  assumes "\<not> institutes"
    "\<not> outwardNeed"
    "\<not> fatigue"
  shows "(\<not> institutes \<and> \<not> outwardNeed) \<and> \<not> ((\<not> institutes \<and> \<not> outwardNeed) \<longrightarrow> fatigue)"
  using assms by blast

lemma the_creatures_rest_caused_by_god_can_be_a_second_sense_because_god_himself_is_already_the_object_of_both_rests:
  fixes god human :: "'kind"
    and enjoys :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and grantsRest :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "enjoys god god"
    "grantsRest god human"
    "\<forall> x y. grantsRest x y \<longrightarrow> enjoys y x"
    "human \<noteq> god"
  shows "(enjoys god god \<and> enjoys human god \<and> human \<noteq> god) \<and> (\<exists> x. x \<noteq> god \<and> enjoys x god)"
  using assms by blast

end
