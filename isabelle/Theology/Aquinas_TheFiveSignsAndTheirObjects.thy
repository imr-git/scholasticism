theory Aquinas_TheFiveSignsAndTheirObjects
  imports Aquinas_FreedomOfChoiceAndTheScopeOfImpeccability
begin

lemma a_parallel_between_will_and_knowledge_excludes_signs_only_if_their_roles_in_effecting_works_are_identical:
  fixes knowledge will :: "'kind"
    and personallyNamedBySigns :: "'kind \<Rightarrow> bool"
  assumes "personallyNamedBySigns will \<longrightarrow> personallyNamedBySigns knowledge"
    "\<not> personallyNamedBySigns knowledge"
  shows "\<not> personallyNamedBySigns will"
  using assms by auto

lemma the_dilemma_from_falsity_and_superfluity_depends_on_an_exhaustive_account_of_what_a_sign_does:
  fixes candidate :: "'kind"
    and agrees falseSign redundant admissible :: "'kind \<Rightarrow> bool"
  assumes "agrees candidate \<or> \<not> agrees candidate"
    "\<forall> x. agrees x \<longrightarrow> redundant x"
    "\<forall> x. \<not> agrees x \<longrightarrow> falseSign x"
    "\<forall> x. falseSign x \<or> redundant x \<longrightarrow> \<not> admissible x"
  shows "\<not> admissible candidate"
  using assms by auto

lemma the_plural_in_the_greek_and_latin_psalter_cannot_count_distinct_divine_volitions_if_the_will_is_one:
  fixes x y :: "'kind"
    and calledWill essentialWill :: "'kind \<Rightarrow> bool"
  assumes "calledWill x \<and> calledWill y \<and> x \<noteq> y"
    "\<forall> a b. essentialWill a \<longrightarrow> essentialWill b \<longrightarrow> a = b"
  shows "\<not> (\<forall> a. calledWill a \<longrightarrow> essentialWill a)"
  using assms by auto

lemma a_divine_command_can_receive_the_name_of_will_by_customary_signification:
  fixes command :: "'person"
    and volition :: "'kind"
    and signs discloses calledByName :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "discloses command volition"
    "\<forall> x f. discloses x f \<longrightarrow> signs x f"
    "\<forall> x f. signs x f \<longrightarrow> calledByName x f"
  shows "signs command volition \<and> calledByName command volition"
  using signs_receive_the_name_of_the_act[where command=command and volition=volition and signs=signs and conventionallyDiscloses=discloses and figurativelyNamed=calledByName, OF assms] .

lemma lombards_distinction_between_a_temporal_sign_and_the_eternal_good_pleasure_explains_how_the_sign_can_take_its_name:
  fixes command goodPleasure :: "'kind"
    and eternal :: "'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "signifies command goodPleasure"
    "\<not> eternal command"
    "eternal goodPleasure"
  shows "signifies command goodPleasure \<and> command \<noteq> goodPleasure"
  using a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct[where sign=command and goodPleasure=goodPleasure and eternal=eternal and signifies=signifies, OF assms] .

lemma knowledge_of_an_unexecuted_work_exposes_the_asymmetry_between_cognition_and_effective_willing:
  fixes project :: "'kind"
    and known willed made :: "'kind \<Rightarrow> bool"
  assumes "known project"
    "\<not> made project"
    "\<forall> x. willed x \<longrightarrow> made x"
  shows "known project \<and> \<not> willed project \<and> \<not> (\<forall> x. known x \<longrightarrow> willed x)"
  using assms by auto

lemma calling_a_punishment_anger_does_not_entail_a_divine_passion:
  fixes punishment :: "'kind"
    and calledAnger literalAnger involvesPassion :: "'kind \<Rightarrow> bool"
  assumes "calledAnger punishment"
    "\<forall> x. literalAnger x \<longrightarrow> involvesPassion x"
    "\<not> involvesPassion punishment"
  shows "calledAnger punishment \<and> \<not> literalAnger punishment"
  using assms by auto

lemma overlap_between_a_command_and_an_operation_refutes_disjointness_of_the_underlying_objects:
  fixes good fault :: "'kind"
    and commanded effected prohibited permitted :: "'kind \<Rightarrow> bool"
  assumes "commanded good \<and> effected good"
    "prohibited fault \<and> permitted fault"
  shows "\<not> (\<forall> x. commanded x \<longrightarrow> \<not> effected x) \<and> \<not> (\<forall> x. prohibited x \<longrightarrow> \<not> permitted x)"
  using assms by auto

lemma effective_operation_excludes_signification_only_if_proper_and_figurative_ascription_have_disjoint_objects:
  fixes effect :: "'kind"
    and operated effectivelyWilled manifested :: "'kind \<Rightarrow> bool"
  assumes "operated effect"
    "\<forall> x. operated x \<longrightarrow> effectivelyWilled x"
    "\<forall> x. effectivelyWilled x \<longrightarrow> \<not> manifested x"
  shows "\<not> manifested effect"
  using assms by auto

lemma the_narrower_range_of_a_precept_would_preclude_a_common_classification_only_under_a_uniform_domain_rule:
  fixes plant :: "'kind"
    and operatedOn commanded rational :: "'kind \<Rightarrow> bool"
  assumes "operatedOn plant \<and> \<not> rational plant"
    "\<forall> x. commanded x \<longrightarrow> rational x"
  shows "\<not> (\<forall> x. operatedOn x \<longrightarrow> commanded x)"
  using assms by auto

lemma many_ways_of_missing_the_good_do_not_by_themselves_count_modes_of_moral_direction:
  fixes firstFault secondFault :: "'kind"
    and directiveFor :: "'kind \<Rightarrow> 'kind"
  assumes "firstFault \<noteq> secondFault"
    "directiveFor firstFault = directiveFor secondFault"
  shows "\<not> (\<forall> x y. directiveFor x = directiveFor y \<longrightarrow> x = y)"
  using assms by auto

lemma the_two_ways_of_manifesting_will_branch_into_operation_permission_precept_prohibition_and_counsel:
  fixes sign own addressed direct indirect binding persuasive positive negative :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. sign x \<longrightarrow> own x \<or> addressed x"
    "\<forall> x. own x \<longrightarrow> direct x \<or> indirect x"
    "\<forall> x. addressed x \<longrightarrow> binding x \<or> persuasive x"
    "\<forall> x. binding x \<longrightarrow> positive x \<or> negative x"
  shows "\<forall> x. sign x \<longrightarrow> direct x \<or> indirect x \<or> positive x \<or> negative x \<or> persuasive x"
  using five_signs_from_modes_of_manifestation[where sign=sign and own=own and directed=addressed and direct=direct and indirect=indirect and binding=binding and persuasive=persuasive and positive=positive and negative=negative, OF assms] .

lemma the_second_arrangement_distinguishes_present_operation_or_permission_from_future_directives:
  fixes presentGood presentFault futureFault necessaryGood furtherGood :: "'kind"
    and operation permission prohibition command counsel :: "'kind \<Rightarrow> bool"
    and present future good required :: "'kind \<Rightarrow> bool"
  assumes "(present presentGood \<and> good presentGood) \<and> (present presentFault \<and> \<not> good presentFault) \<and> (future futureFault \<and> \<not> good futureFault) \<and> (future necessaryGood \<and> good necessaryGood \<and> required necessaryGood) \<and> (future furtherGood \<and> good furtherGood \<and> \<not> required furtherGood)"
    "\<forall> x. present x \<longrightarrow> (good x \<longrightarrow> operation x) \<and> (\<not> good x \<longrightarrow> permission x)"
    "\<forall> x. future x \<longrightarrow> (\<not> good x \<longrightarrow> prohibition x) \<and> (good x \<longrightarrow> required x \<longrightarrow> command x) \<and> (good x \<longrightarrow> \<not> required x \<longrightarrow> counsel x)"
  shows "operation presentGood \<and> permission presentFault \<and> prohibition futureFault \<and> command necessaryGood \<and> counsel furtherGood"
  using assms(1) assms(2)[rule_format,of presentGood] assms(2)[rule_format,of presentFault] assms(3)[rule_format,of futureFault] assms(3)[rule_format,of necessaryGood] assms(3)[rule_format,of furtherGood] by blast

lemma one_event_can_receive_a_command_and_an_operation_from_different_modes_of_declaration:
  fixes command operation :: "'kind"
    and target :: "'kind \<Rightarrow> 'kind"
  assumes "command \<noteq> operation"
    "target command = target operation"
  shows "\<not> (\<forall> x y. target x = target y \<longrightarrow> x = y)"
  using assms by auto

lemma a_divine_operation_can_be_both_a_sign_and_the_object_of_effective_willing_while_a_directive_can_be_unfulfilled:
  fixes completed commanded :: "'kind"
    and operated directive sign effective :: "'kind \<Rightarrow> bool"
  assumes "operated completed \<and> directive commanded \<and> \<not> effective commanded"
    "\<forall> x. operated x \<longrightarrow> sign x \<and> effective x"
    "\<forall> x. directive x \<longrightarrow> sign x"
  shows "(\<exists> x. sign x \<and> effective x) \<and> (\<exists> x. sign x \<and> \<not> effective x)"
  using assms by auto

lemma a_rational_agents_mastery_of_its_own_acts_explains_the_additional_modes_of_direction:
  fixes plant :: "'kind"
    and required forbidden counseled selfDirecting :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. required x \<or> forbidden x \<or> counseled x \<longrightarrow> selfDirecting x"
    "\<not> selfDirecting plant"
  shows "\<not> required plant \<and> \<not> forbidden plant \<and> \<not> counseled plant"
  using assms by auto

lemma the_distinction_between_necessary_and_additional_goods_explains_command_and_counsel:
  fixes needed better smallHarm :: "'kind"
    and neededForFruition improvesAttainment lesserHarm command counselToSeek counselToAvoid :: "'kind \<Rightarrow> bool"
  assumes "neededForFruition needed \<and> improvesAttainment better \<and> lesserHarm smallHarm"
    "\<forall> x. neededForFruition x \<longrightarrow> command x"
    "\<forall> x. improvesAttainment x \<longrightarrow> counselToSeek x"
    "\<forall> x. lesserHarm x \<longrightarrow> counselToAvoid x"
  shows "command needed \<and> counselToSeek better \<and> counselToAvoid smallHarm"
  using assms by auto

end
