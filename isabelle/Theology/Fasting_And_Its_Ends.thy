theory Fasting_And_Its_Ends
  imports Abstinence_And_Food
begin

lemma an_act_of_fasting_can_be_ordered_to_a_morally_good_end:
  fixes undertakenForContemplation rationallyForDueGood virtuousInThisUse :: "'a \<Rightarrow> bool"
    and fast :: "'a"
  assumes "undertakenForContemplation fast"
    "\<forall> a. undertakenForContemplation a \<longrightarrow> rationallyForDueGood a"
    "\<forall> a. rationallyForDueGood a \<longrightarrow> virtuousInThisUse a"
  shows "virtuousInThisUse fast"
  using assms by blast

lemma fasting_is_attributed_to_abstinence_by_its_proximate_matter:
  fixes measuresFood actOfAbstinence servesFurtherEnd :: "'a \<Rightarrow> bool"
    and fast :: "'a"
  assumes "measuresFood fast"
    "servesFurtherEnd fast"
    "\<forall> a. measuresFood a \<longrightarrow> actOfAbstinence a"
  shows "actOfAbstinence fast \<and> servesFurtherEnd fast"
  using assms by blast

lemma a_general_reason_for_fasting_does_not_fix_all_its_observances:
  fixes meetsGeneralAim fixedByStatute :: "'d \<Rightarrow> bool"
    and chosen alternative :: "'d"
  assumes "meetsGeneralAim chosen \<and> meetsGeneralAim alternative"
    "fixedByStatute chosen \<and> \<not> fixedByStatute alternative"
  shows "(\<exists> d. meetsGeneralAim d \<and> fixedByStatute d) \<and> (\<exists> d. meetsGeneralAim d \<and> \<not> fixedByStatute d)"
  using assms by blast

lemma an_evident_exception_to_a_common_fast_can_fall_outside_the_lawgivers_intention:
  fixes evidentImpediment intendedSubject obligedInThisCase :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "evidentImpediment person"
    "\<forall> p. evidentImpediment p \<longrightarrow> \<not> intendedSubject p"
    "\<forall> p. obligedInThisCase p \<longrightarrow> intendedSubject p"
  shows "\<not> obligedInThisCase person"
  using assms by blast

lemma preparation_for_easter_gives_a_reason_for_a_seasonal_fast:
  fixes beforePaschalBaptism seasonOfPreparation fittingForPenitentialFast :: "'t \<Rightarrow> bool"
    and lent :: "'t"
  assumes "beforePaschalBaptism lent"
    "\<forall> t. beforePaschalBaptism t \<longrightarrow> seasonOfPreparation t"
    "\<forall> t. seasonOfPreparation t \<longrightarrow> fittingForPenitentialFast t"
  shows "fittingForPenitentialFast lent"
  using assms by blast

lemma the_historical_meal_rule_answers_two_distinct_conditions:
  fixes reducesOccasions preservesSustenance fitsBothEnds :: "'r \<Rightarrow> bool"
    and rule :: "'r"
  assumes "reducesOccasions rule"
    "preservesSustenance rule"
    "\<forall> r. reducesOccasions r \<longrightarrow> preservesSustenance r \<longrightarrow> fitsBothEnds r"
  shows "fitsBothEnds rule"
  using assms by blast

lemma a_liturgical_hour_can_have_both_disciplinary_and_commemorative_grounds:
  fixes laterThanCustom recallsPassion :: "'t \<Rightarrow> bool"
    and ninth :: "'t"
  assumes "laterThanCustom ninth"
    "recallsPassion ninth"
  shows "\<exists> t. laterThanCustom t \<and> recallsPassion t"
  using assms by blast

lemma the_historical_food_selection_depends_on_a_further_empirical_comparison:
  fixes judgedEspeciallyAttractive singledOutByDiscipline :: "'g \<Rightarrow> bool"
    and food :: "'g"
  assumes "judgedEspeciallyAttractive food"
    "\<forall> g. judgedEspeciallyAttractive g \<longrightarrow> singledOutByDiscipline g"
  shows "\<exists> g. judgedEspeciallyAttractive g \<and> singledOutByDiscipline g"
  using assms by blast

end
