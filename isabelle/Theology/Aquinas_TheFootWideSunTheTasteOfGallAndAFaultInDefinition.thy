theory Aquinas_TheFootWideSunTheTasteOfGallAndAFaultInDefinition
  imports Aquinas_SocratesIsWhiteAndTheCompositionOfIntellectualJudgment
begin

lemma locating_a_false_composition_in_the_mind_gives_an_instance_of_intellectual_error_without_making_bare_apprehension_false:
  fixes combination :: "'act"
    and intellectual falseAct bare :: "'act \<Rightarrow> bool"
  assumes "intellectual combination \<and> falseAct combination"
    "\<not> bare combination"
  shows "(\<exists> a. intellectual a \<and> falseAct a) \<and> \<not> (\<forall> a. intellectual a \<longrightarrow> falseAct a \<longrightarrow> bare a)"
  using assms by blast

lemma an_error_in_opinion_or_reasoning_suffices_for_a_fallible_intellectual_operation:
  fixes opinion inference :: "'act"
    and opines reasons intellectual mistaken :: "'act \<Rightarrow> bool"
  assumes "opines opinion \<and> reasons inference"
    "mistaken opinion \<and> mistaken inference"
    "\<forall> a. opines a \<or> reasons a \<longrightarrow> intellectual a"
  shows "(intellectual opinion \<and> mistaken opinion) \<and> (intellectual inference \<and> mistaken inference) \<and> \<not> (\<forall> a. intellectual a \<longrightarrow> \<not> mistaken a)"
  using assms by blast

lemma an_error_in_choosing_a_supposed_good_is_an_intellectual_error_of_application_when_a_judgment_directs_the_choice:
  fixes choice :: "'course"
    and approves trulyGood judgesIntellectually :: "'course \<Rightarrow> bool"
  assumes "approves choice"
    "\<not> trulyGood choice"
    "\<forall> x. approves x \<longrightarrow> judgesIntellectually x"
  shows "(judgesIntellectually choice \<and> approves choice \<and> \<not> trulyGood choice) \<and> \<not> (\<forall> x. approves x \<longrightarrow> trulyGood x)"
  using assms by blast

lemma mistaking_an_object_in_some_respect_excludes_understanding_it_in_that_respect_without_excluding_every_other_grasp:
  fixes essence application :: "'respect"
    and mistaken understands :: "'respect \<Rightarrow> bool"
  assumes "understands essence"
    "mistaken application"
    "\<forall> r. mistaken r \<longrightarrow> \<not> understands r"
  shows "(understands essence \<and> \<not> understands application) \<and> essence \<noteq> application \<and> \<not> ((\<exists> r. mistaken r) \<longrightarrow> (\<forall> r. \<not> understands r))"
  using assms by blast

lemma a_common_colour_can_be_correctly_sensed_while_gall_is_mistaken_for_honey:
  fixes gall honey :: "'substance"
    and appearance :: "'substance \<Rightarrow> 'colour"
    and isHoney :: "'substance \<Rightarrow> bool"
  assumes "appearance gall = appearance honey"
    "\<not> isHoney gall \<and> isHoney honey"
  shows "gall \<noteq> honey \<and> \<not> (\<exists> decide. \<forall> x. decide (appearance x) \<longleftrightarrow> isHoney x)"
  using assms by metis

lemma the_apparent_size_of_the_sun_and_the_positive_judgment_about_its_size_can_disagree:
  fixes sun :: "'body"
    and apparent measured affirmed :: "'body \<Rightarrow> nat"
  assumes "apparent sun = 1"
    "1 < measured sun"
    "affirmed sun = measured sun"
  shows "(apparent sun \<noteq> measured sun \<and> affirmed sun \<noteq> apparent sun) \<and> \<not> (\<forall> x. apparent x = affirmed x)"
  proof -
  have n: "apparent sun \<noteq> measured sun" using assms by linarith
  show ?thesis using n assms by metis
qed

lemma truth_preserved_through_a_valid_demonstration_depends_on_the_truth_of_its_starting_points_and_the_validity_of_its_steps:
  fixes principle intermediate conclusion :: "'claim"
    and trueOf :: "'claim \<Rightarrow> bool"
    and follows :: "'claim \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes "trueOf principle"
    "follows principle intermediate \<and> follows intermediate conclusion"
    "\<forall> p q. follows p q \<longrightarrow> trueOf p \<longrightarrow> trueOf q"
  shows "(trueOf intermediate \<and> trueOf conclusion) \<and> \<not> (follows principle intermediate \<and> follows intermediate conclusion \<and> \<not> trueOf conclusion)"
  using assms by blast

lemma a_sound_account_of_circle_can_yield_a_false_definition_when_predicated_of_triangle:
  fixes circle triangle :: "'shape"
    and definitionOf :: "'shape \<Rightarrow> 'shape"
    and applies :: "'shape \<Rightarrow> 'shape \<Rightarrow> bool"
  assumes "circle \<noteq> triangle"
    "\<forall> x y. applies (definitionOf x) y \<longrightarrow> x = y"
    "applies (definitionOf circle) circle"
  shows "(applies (definitionOf circle) circle \<and> \<not> applies (definitionOf circle) triangle) \<and> \<not> (\<forall> x. applies (definitionOf circle) x)"
  proof -
  note h = a_false_definition_can_arise_by_assigning_it_to_another_kind[where circle=circle and triangle=triangle and definitionOf=definitionOf and applies=applies, OF assms(1,2)]
  show ?thesis using h assms by blast
qed

lemma the_winged_rational_animal_conclusion_requires_a_material_incompatibility_among_its_alleged_defining_marks:
  fixes animal rational winged :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. animal x \<longrightarrow> rational x \<longrightarrow> \<not> winged x"
  shows "\<not> (\<exists> x. animal x \<and> rational x \<and> winged x) \<and> (\<forall> x. animal x \<longrightarrow> winged x \<longrightarrow> \<not> rational x)"
  using assms by blast

lemma a_false_affirmation_can_lie_in_the_mind_even_if_both_terms_it_joins_have_been_correctly_grasped:
  fixes gall honey :: "'term"
    and understood :: "'term \<Rightarrow> bool"
    and assertsIdentical :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
  assumes "understood gall \<and> understood honey"
    "assertsIdentical gall honey"
    "gall \<noteq> honey"
  shows "(understood gall \<and> understood honey \<and> gall \<noteq> honey) \<and> \<not> (\<forall> x y. assertsIdentical x y \<longrightarrow> x = y)"
  using assms by blast

lemma a_false_application_can_enter_a_reasoning_process_even_where_the_general_implication_is_true:
  fixes item :: "'thing"
    and belongs hasProperty judgedMember :: "'thing \<Rightarrow> bool"
  assumes "\<forall> x. belongs x \<longrightarrow> hasProperty x"
    "judgedMember item"
    "\<not> belongs item \<and> \<not> hasProperty item"
  shows "(belongs item \<longrightarrow> hasProperty item) \<and> \<not> (\<forall> x. judgedMember x \<longrightarrow> belongs x) \<and> \<not> (\<forall> x. judgedMember x \<longrightarrow> hasProperty x)"
  using assms by blast

lemma disorder_in_the_application_to_an_appetible_object_is_compatible_with_a_correct_grasp_of_its_general_description:
  fixes goodCourse proposed :: "'course"
    and realizes takenToRealize :: "'course \<Rightarrow> bool"
    and knownGood :: "bool"
  assumes "knownGood"
    "realizes goodCourse"
    "takenToRealize proposed \<and> \<not> realizes proposed"
  shows "knownGood \<and> goodCourse \<noteq> proposed \<and> \<not> (\<forall> x. takenToRealize x \<longrightarrow> realizes x)"
  using assms by blast

end
