theory Aquinas_WhatIsCreatedAndThatByWhichItExists
  imports Aquinas_TheRealRelationOfTheCreatedSubject
begin

lemma making_the_act_of_being_the_independently_created_subject_conflicts_with_its_nonsubsistence_in_the_creature:
  fixes actOfBeing :: "'kind"
    and calledFirst createdSubject subsists :: "'kind \<Rightarrow> bool"
  assumes "calledFirst actOfBeing"
    "\<forall> x. calledFirst x \<longrightarrow> createdSubject x"
    "\<not> subsists actOfBeing"
  shows "(createdSubject actOfBeing \<and> \<not> subsists actOfBeing) \<and> \<not> (\<forall> x. createdSubject x \<longrightarrow> subsists x)"
  using assms by blast

lemma a_whole_requires_preexisting_material_for_its_creation_only_if_its_constituents_must_precede_the_whole:
  fixes whole :: "'kind"
    and constituents preexisting :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and created :: "'kind \<Rightarrow> bool"
  assumes "\<exists> p. constituents p whole"
    "\<forall> p w. constituents p w \<longrightarrow> preexisting p w"
    "\<forall> w p. created w \<longrightarrow> \<not> preexisting p w"
  shows "(\<exists> p. preexisting p whole) \<and> \<not> created whole"
  using assms by blast

lemma the_material_needed_for_a_later_generation_is_the_only_created_thing_only_if_that_later_need_exhausts_the_earlier_production:
  fixes matter composite :: "'kind"
    and presupposedByGeneration producedFirst :: "'kind \<Rightarrow> bool"
  assumes "presupposedByGeneration matter \<and> \<not> presupposedByGeneration composite"
    "\<forall> x. presupposedByGeneration x \<longrightarrow> producedFirst x"
  shows "producedFirst matter \<and> ((\<forall> x. producedFirst x \<longrightarrow> presupposedByGeneration x) \<longrightarrow> \<not> producedFirst composite)"
  using assms by blast

lemma heaven_and_earth_supply_examples_of_subsisting_composites_named_in_the_creation_narrative:
  fixes heaven earth :: "'kind"
    and created subsists composite :: "'kind \<Rightarrow> bool"
  assumes "created heaven \<and> created earth"
    "(subsists heaven \<and> composite heaven) \<and> (subsists earth \<and> composite earth)"
  shows "(\<exists> w. created w \<and> subsists w \<and> composite w) \<and> (created earth \<and> composite earth)"
  using assms by blast

lemma a_subsistent_material_thing_can_be_properly_created_while_its_inherent_form_is_concreated:
  fixes thing whiteness :: "'kind"
    and subsists properlyCreated inherent concreated :: "'kind \<Rightarrow> bool"
  assumes "properlyCreated thing"
    "inherent whiteness"
    "\<forall> x. properlyCreated x \<longrightarrow> subsists x"
    "\<forall> x. inherent x \<longrightarrow> \<not> subsists x"
    "\<forall> x. inherent x \<longrightarrow> concreated x"
  shows "(properlyCreated thing \<and> subsists thing) \<and> (concreated whiteness \<and> \<not> properlyCreated whiteness) \<and> thing \<noteq> whiteness"
  using what_is_created_properly_and_what_is_concreated[where subsists=subsists and createdProperly=properlyCreated and accessory=inherent, OF assms(3,4)] assms by metis

lemma the_respect_under_which_a_thing_is_visible_need_not_be_the_subsistent_thing_that_is_seen:
  fixes body :: "'person"
    and color :: "'kind"
    and qualificationOf :: "'person \<Rightarrow> 'kind"
    and seen :: "'person \<Rightarrow> bool"
    and subsistentQuality :: "'kind \<Rightarrow> bool"
  assumes "seen body \<and> qualificationOf body = color"
    "\<not> subsistentQuality color"
  shows "(seen body \<and> qualificationOf body = color) \<and> \<not> (\<forall> p. seen p \<longrightarrow> subsistentQuality (qualificationOf p))"
  using assms by metis

lemma a_universal_account_of_what_creation_reaches_and_being_participated_in_the_first_grade_have_different_extensions:
  fixes mind body :: "'person"
    and creature highestGrade reachesBeing inFirstOrder :: "'person \<Rightarrow> bool"
  assumes "(creature mind \<and> highestGrade mind) \<and> (creature body \<and> \<not> highestGrade body)"
    "\<forall> x. creature x \<longrightarrow> reachesBeing x"
    "\<forall> x. inFirstOrder x \<longleftrightarrow> creature x \<and> highestGrade x"
  shows "(reachesBeing mind \<and> inFirstOrder mind) \<and> (reachesBeing body \<and> \<not> inFirstOrder body) \<and> \<not> (\<forall> x. reachesBeing x \<longrightarrow> inFirstOrder x)"
  using assms by blast

lemma the_whole_and_each_of_its_constituents_can_begin_together_without_a_preexisting_ingredient:
  fixes body :: "'person"
    and beginsWhole :: "'person \<Rightarrow> nat"
    and beginsPart :: "'kind \<Rightarrow> nat"
    and belongs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<exists> p. belongs p body"
    "\<forall> p. belongs p body \<longrightarrow> beginsPart p = beginsWhole body"
  shows "(\<exists> p. belongs p body \<and> beginsPart p = beginsWhole body) \<and> \<not> (\<exists> p. belongs p body \<and> beginsPart p < beginsWhole body)"
  using assms by (metis less_irrefl)

lemma the_only_source_of_matter_and_the_only_product_of_that_source_are_different_claims:
  fixes creation :: "'person"
    and matter whole :: "'kind"
    and producedBy :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "producedBy matter creation"
    "\<forall> s. producedBy matter s \<longrightarrow> s = creation"
    "producedBy whole creation"
    "whole \<noteq> matter"
  shows "(\<forall> s. producedBy matter s \<longrightarrow> s = creation) \<and> (producedBy matter creation \<and> \<not> (\<forall> x. producedBy x creation \<longrightarrow> x = matter))"
  using assms by blast

end
