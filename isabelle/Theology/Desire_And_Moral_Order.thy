theory Desire_And_Moral_Order
  imports Virginity_And_Purpose
begin

lemma the_restricted_sense_of_lust_depends_on_the_intensity_of_its_proper_pleasure:
  fixes stronglyAbsorbsDesire canLoosenRationalControl specialMatter :: "'a \<Rightarrow> bool"
    and pleasure :: "'a"
  assumes "stronglyAbsorbsDesire pleasure"
    "\<forall> a. stronglyAbsorbsDesire a \<longrightarrow> canLoosenRationalControl a"
    "\<forall> a. canLoosenRationalControl a \<longrightarrow> specialMatter a"
  shows "specialMatter pleasure"
  using assms by blast

lemma sexual_activity_can_be_well_ordered_in_the_authors_teleology:
  fixes forFittingGenerativeEnd dueCircumstances morallyDisordered :: "'a \<Rightarrow> bool"
    and unionAct :: "'a"
  assumes "forFittingGenerativeEnd unionAct"
    "dueCircumstances unionAct"
    "\<forall> a. forFittingGenerativeEnd a \<longrightarrow> dueCircumstances a \<longrightarrow> \<not> morallyDisordered a"
  shows "\<not> morallyDisordered unionAct"
  using assms by blast

lemma importance_to_the_common_good_does_not_exempt_an_act_from_due_order:
  fixes importantToCommonGood requiresOrder lacksDueOrder defective :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "importantToCommonGood act"
    "\<forall> a. importantToCommonGood a \<longrightarrow> requiresOrder a"
    "lacksDueOrder act"
    "\<forall> a. requiresOrder a \<longrightarrow> lacksDueOrder a \<longrightarrow> defective a"
  shows "defective act"
  using assms by blast

lemma intense_attraction_can_make_one_end_explanatory_of_many_other_acts:
  fixes seeksAsMeans :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and motivatedBy :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and endOfPleasure :: "'e"
    and deed :: "'a"
  assumes "seeksAsMeans deed endOfPleasure"
    "\<forall> a e. seeksAsMeans a e \<longrightarrow> motivatedBy a e"
  shows "\<exists> e. seeksAsMeans deed e \<and> motivatedBy deed e"
  using assms by blast

lemma intense_absorption_can_disable_practical_consideration:
  fixes absorbedInPleasure obstructsDeliberation impairsPracticalJudgment :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "absorbedInPleasure act"
    "\<forall> a. absorbedInPleasure a \<longrightarrow> obstructsDeliberation a"
    "\<forall> a. obstructsDeliberation a \<longrightarrow> impairsPracticalJudgment a"
  shows "impairsPracticalJudgment act"
  using assms by blast

end
