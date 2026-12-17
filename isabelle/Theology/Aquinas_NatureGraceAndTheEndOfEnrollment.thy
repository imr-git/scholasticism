theory Aquinas_NatureGraceAndTheEndOfEnrollment
  imports Aquinas_TheTwoAdventsAndThePriorGift
begin

lemma identifying_the_book_with_every_life_known_would_include_divine_life_itself:
  fixes divineLife :: "'kind"
    and knownLife inBook createdGlory :: "'kind \<Rightarrow> bool"
  assumes "knownLife divineLife"
    "\<forall> x. knownLife x \<longrightarrow> inBook x"
    "\<not> createdGlory divineLife"
  shows "inBook divineLife \<and> \<not> (\<forall> x. inBook x \<longrightarrow> createdGlory x)"
  using assms by auto

lemma a_common_divine_source_extends_the_name_to_created_nature_only_if_the_source_sets_the_scope_of_enrollment:
  fixes glory nature :: "'kind"
    and fromGod inBook :: "'kind \<Rightarrow> bool"
  assumes "fromGod glory \<and> fromGod nature"
    "inBook glory"
    "\<forall> a b. fromGod a \<longrightarrow> fromGod b \<longrightarrow> inBook a \<longrightarrow> inBook b"
  shows "inBook nature"
  using assms by auto

lemma choice_of_judas_for_the_twelve_is_insufficient_for_unqualified_enrollment_to_glory:
  fixes judas :: "'kind"
    and calledToOffice selectedForGlory :: "'kind \<Rightarrow> bool"
  assumes "calledToOffice judas"
    "\<not> selectedForGlory judas"
  shows "(\<exists> x. calledToOffice x) \<and> \<not> (\<forall> x. calledToOffice x \<longrightarrow> selectedForGlory x)"
  using assms by auto

lemma present_grace_without_eventual_glory_excludes_identifying_the_strict_register_with_current_grace:
  fixes disciple :: "'kind"
    and justNow charity perseveres finallyGood glory strict :: "'kind \<Rightarrow> bool"
  assumes "justNow disciple"
    "\<forall> x. justNow x \<longrightarrow> charity x"
    "\<not> finallyGood disciple"
    "\<forall> x. perseveres x \<longrightarrow> finallyGood x"
    "\<forall> x. glory x \<longrightarrow> finallyGood x"
    "\<forall> x. strict x \<longrightarrow> glory x"
  shows "(charity disciple \<and> \<not> strict disciple) \<and> \<not> (\<forall> x. charity x \<longrightarrow> strict x)"
  using once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude[where disciple=disciple and justNow=justNow and hasCharity=charity and perseveres=perseveres and finallyGood=finallyGood and broughtToBeatitude=glory, OF assms(1-5)] assms(6) by blast

lemma the_enrollment_analogy_selects_the_final_supernatural_end_and_excludes_a_distinct_preparatory_means:
  fixes person :: "'person"
    and glory means :: "'kind"
    and inscribed :: "'person \<Rightarrow> bool"
    and goal :: "'person \<Rightarrow> 'kind"
    and aboveNature final :: "'kind \<Rightarrow> bool"
  assumes "inscribed person"
    "\<forall> x. inscribed x \<longrightarrow> aboveNature (goal x) \<and> final (goal x)"
    "\<forall> f. aboveNature f \<longrightarrow> final f \<longrightarrow> f = glory"
    "means \<noteq> glory"
  shows "goal person = glory \<and> means \<noteq> goal person"
  using the_office_of_the_enrolled_is_glory[where glory=glory and inscribed=inscribed and principalGoal=goal and supernatural=aboveNature and finalGoal=final, OF assms(2,3)] assms(1,4) by force

lemma a_naturally_possessed_perfection_is_outside_election_as_an_additional_end:
  fixes god human :: "'person"
    and life sense :: "'kind"
    and natural selected :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "natural god life"
    "natural human sense"
    "\<forall> p g. selected p g \<longrightarrow> \<not> natural p g"
  shows "\<not> selected god life \<and> \<not> selected human sense"
  using assms by auto

lemma natural_life_can_be_a_known_gift_while_falling_outside_the_proper_register:
  fixes person :: "'person"
    and life :: "'kind"
    and natural elected registered gift :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "natural person life"
    "gift person life"
    "\<forall> p g. elected p g \<longrightarrow> \<not> natural p g"
    "\<forall> p g. registered p g \<longrightarrow> elected p g"
  shows "gift person life \<and> \<not> registered person life"
  using assms by auto

lemma present_direction_through_grace_can_be_recorded_under_a_qualification_that_falls_short_of_final_election:
  fixes person :: "'kind"
    and grace directed qualifiedEntry strict glory :: "'kind \<Rightarrow> bool"
  assumes "grace person"
    "\<forall> x. grace x \<longrightarrow> directed x"
    "\<forall> x. directed x \<longrightarrow> qualifiedEntry x"
    "\<forall> x. strict x \<longrightarrow> glory x"
    "\<not> glory person"
  shows "(directed person \<and> qualifiedEntry person) \<and> \<not> strict person \<and> \<not> (\<forall> x. qualifiedEntry x \<longrightarrow> strict x)"
  using assms by auto

end
