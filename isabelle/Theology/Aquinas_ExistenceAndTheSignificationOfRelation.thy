theory Aquinas_ExistenceAndTheSignificationOfRelation
  imports Lombard_Predication_Arguments Aquinas_TheRealGroundOfRelativeNames
begin

lemma a_difference_of_predication_in_augustine_would_separate_realities_if_each_reality_had_only_one_mode:
  fixes fatherhood essence :: "'kind"
    and reality :: "'kind \<Rightarrow> 'kind"
    and saidRelatively :: "'kind \<Rightarrow> bool"
  assumes "saidRelatively fatherhood \<and> \<not> saidRelatively essence"
    "\<forall> p q. reality p = reality q \<longrightarrow> saidRelatively p \<longrightarrow> saidRelatively q"
  shows "reality fatherhood \<noteq> reality essence"
  using assms by auto

lemma a_second_reality_would_follow_from_the_master_servant_example_if_whatever_is_unexpressed_were_another_thing:
  fixes absolute relativeTerm :: "'kind"
    and signified reality :: "'kind \<Rightarrow> 'kind"
  assumes "signified absolute \<noteq> signified relativeTerm"
    "\<forall> a b. signified a \<noteq> signified b \<longrightarrow> reality a \<noteq> reality b"
  shows "absolute \<noteq> relativeTerm \<and> reality absolute \<noteq> reality relativeTerm"
  using assms by auto

lemma the_absolute_would_be_relative_if_identity_of_being_transferred_the_formal_definition_of_relation:
  fixes relativeTerm essence :: "'kind"
    and denotes :: "'kind \<Rightarrow> 'kind"
    and towardsAnother :: "'kind \<Rightarrow> bool"
  assumes "towardsAnother relativeTerm"
    "\<not> towardsAnother essence"
    "\<forall> n m. denotes n = denotes m \<longrightarrow> towardsAnother n \<longrightarrow> towardsAnother m"
  shows "denotes relativeTerm \<noteq> denotes essence"
  using assms by auto

lemma the_worship_attested_in_the_trinity_preface_excludes_treating_personal_property_as_a_creature:
  fixes property essence :: "'kind"
    and creature worshipped :: "'kind \<Rightarrow> bool"
  assumes "worshipped property"
    "\<forall> x. creature x \<longrightarrow> \<not> worshipped x"
    "\<forall> x. x \<noteq> essence \<longrightarrow> creature x"
  shows "\<not> creature property \<and> property = essence"
  using assms by blast

lemma the_french_profession_excludes_an_eternal_property_attending_god_as_an_additional_reality:
  fixes god :: "'kind"
    and attends eternal personalProperty :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. eternal x \<longrightarrow> attends x \<longrightarrow> x = god"
    "\<forall> x. personalProperty x \<longrightarrow> eternal x \<and> attends x"
  shows "(\<forall> x. personalProperty x \<longrightarrow> x = god) \<and> \<not> (\<exists> x. personalProperty x \<and> x \<noteq> god)"
  using assms by auto

lemma the_subject_of_a_created_relation_and_its_distinct_correlative_have_different_functions:
  fixes paternity father child :: "'kind"
    and bearer terminus :: "'kind \<Rightarrow> 'kind"
  assumes "bearer paternity = father"
    "terminus paternity = child"
    "father \<noteq> child"
  shows "bearer paternity \<noteq> terminus paternity \<and> \<not> (\<forall> r. bearer r = terminus r)"
  using assms by auto

lemma simplicity_removes_an_additional_act_of_being_without_removing_the_reference_to_an_opposite:
  fixes rel essence :: "'kind"
    and intrinsic :: "'kind \<Rightarrow> bool"
    and reality account :: "'kind \<Rightarrow> 'kind"
    and mentionsOpposite :: "'kind \<Rightarrow> bool"
  assumes "intrinsic rel"
    "\<forall> x. intrinsic x \<longrightarrow> reality x = reality essence"
    "mentionsOpposite (account rel)"
    "\<not> mentionsOpposite (account essence)"
  shows "(reality rel = reality essence \<and> account rel \<noteq> account essence) \<and> \<not> (\<forall> n m. reality n = reality m \<longrightarrow> account n = account m)"
  proof -
  have same: "reality rel = reality essence" using assms(1,2) by blast
  have h: "reality rel = reality essence \<and> account rel \<noteq> account essence" by (rule one_reality_under_absolute_and_relative_accounts[where essence=essence and relationTerm=rel and reality=reality and account=account and impliesOpposite=mentionsOpposite, OF same assms(3,4)])
  show ?thesis using h by blast
qed

lemma eternal_relative_predication_supplies_a_counterinstance_to_the_inference_from_nonessential_mode_to_accident:
  fixes paternity :: "'kind"
    and relative accidental absolute :: "'kind \<Rightarrow> bool"
    and present :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "relative paternity"
    "\<forall> t. present paternity t"
    "\<forall> p. accidental p \<longrightarrow> (\<exists> t. \<not> present p t)"
    "\<forall> p. relative p \<longrightarrow> \<not> absolute p"
  shows "(\<exists> p. relative p \<and> \<not> accidental p \<and> \<not> absolute p) \<and> \<not> (\<forall> p. relative p \<longrightarrow> absolute p \<or> accidental p)"
  using the_eternal_paternal_relation_refutes_the_claim_that_every_relation_is_an_accident[where paternity=paternity and relative=relative and accidental=accidental and present=present, OF assms(1-3)] assms(4) by blast

lemma simplifying_all_intrinsic_descriptions_leaves_the_reference_to_another_as_the_second_mode:
  fixes trueOfGod intrinsic pointsOut :: "'kind \<Rightarrow> bool"
    and being :: "'kind \<Rightarrow> 'kind"
    and god :: "'kind"
  assumes "\<forall> x. trueOfGod x \<longrightarrow> intrinsic x \<or> pointsOut x"
    "\<forall> x. intrinsic x \<longrightarrow> being x = god"
  shows "\<forall> x. trueOfGod x \<longrightarrow> being x = god \<or> pointsOut x"
  using assms by auto

lemma an_additional_perfection_unexpressed_by_a_relative_name_need_not_introduce_an_additional_referent:
  fixes relativeName absoluteName perfection :: "'kind"
    and denotes :: "'kind \<Rightarrow> 'kind"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "denotes relativeName = denotes absoluteName"
    "signifies absoluteName perfection"
    "\<not> signifies relativeName perfection"
  shows "relativeName \<noteq> absoluteName \<and> \<not> (\<forall> n m. denotes n = denotes m \<longrightarrow> (\<forall> f. signifies m f \<longrightarrow> signifies n f))"
  using assms by auto

lemma the_limit_of_a_name_cannot_be_imputed_to_the_perfection_of_its_referent:
  fixes wisdom :: "'kind"
    and namesSubstance definesNature signifiesSubsistence :: "'kind \<Rightarrow> bool"
    and subjectSubsists :: "'kind \<Rightarrow> bool"
  assumes "namesSubstance wisdom"
    "\<not> definesNature wisdom"
    "subjectSubsists wisdom"
    "\<not> signifiesSubsistence wisdom"
  shows "\<not> (\<forall> n. namesSubstance n \<longrightarrow> definesNature n) \<and> \<not> (\<forall> n. subjectSubsists n \<longrightarrow> signifiesSubsistence n)"
  using imperfect_signification_can_reach_the_divine_subject_without_a_definition_of_its_nature[where wisdom=wisdom and refersToSubstance=namesSubstance and expressesDefinition=definesNature, OF assms(1,2)] assms(3,4) by blast

end
