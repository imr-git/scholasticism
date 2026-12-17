theory Aquinas_ExistingAndUnderstandingWhatCanBe
  imports Aquinas_TheIntellectualSubjectAndItsActOfThinking
begin

lemma the_living_beings_existence_and_one_kind_of_vital_operation_are_identified_only_if_every_way_of_living_is_that_existence:
  fixes thinking existing :: "'kind"
    and vital :: "'kind \<Rightarrow> bool"
  assumes "vital thinking"
    "\<forall> x. vital x \<longrightarrow> x = existing"
  shows "thinking = existing \<and> (\<forall> x. vital x \<longrightarrow> x = thinking)"
  using assms by metis

lemma different_effects_of_one_form_require_a_difference_in_respect_when_the_effect_is_fixed_by_form_and_respect:
  fixes form :: "'person"
    and existence knowing :: "'kind"
    and result :: "'person \<Rightarrow> 'kind \<Rightarrow> nat"
  assumes "result form existence \<noteq> result form knowing"
  shows "existence \<noteq> knowing \<and> \<not> (\<forall> x y. result form x = result form y)"
  using assms by metis

lemma the_rectilinear_circular_and_spiral_motions_of_intellect_name_operations_with_a_different_account_from_being:
  fixes act existence :: "'kind"
    and intellectualMotion :: "'kind \<Rightarrow> bool"
  assumes "intellectualMotion act"
    "\<not> intellectualMotion existence"
  shows "act \<noteq> existence \<and> \<not> (\<forall> x. x = act \<longleftrightarrow> x = existence)"
  using assms by metis

lemma cutting_in_a_patient_and_the_being_of_the_cutter_can_be_distinguished_by_the_terminus_in_which_each_is_realized:
  fixes cutter patient :: "'person"
    and cutting existence :: "'kind"
    and terminus :: "'kind \<Rightarrow> 'person"
  assumes "terminus cutting = patient"
    "terminus existence = cutter"
    "patient \<noteq> cutter"
  shows "cutting \<noteq> existence \<and> terminus cutting \<noteq> terminus existence"
  using assms by metis

lemma the_openness_of_intellectual_operation_and_the_specific_determination_of_created_existence_yield_different_predicates:
  fixes angel :: "'person"
    and being thinking :: "'person \<Rightarrow> 'kind"
    and openInScope :: "'kind \<Rightarrow> bool"
  assumes "openInScope (thinking angel)"
    "\<not> openInScope (being angel)"
  shows "(thinking angel \<noteq> being angel \<and> openInScope (thinking angel)) \<and> \<not> (\<forall> x. openInScope x)"
  using bounded_created_existence_and_intentional_scope[where angel=angel and being=being and understanding=thinking and openInScope=openInScope] assms by blast

lemma the_general_object_of_sight_can_range_over_all_colours_while_leaving_other_truths_outside_its_range:
  fixes colour otherTruth :: "'kind"
    and trueObject visible withinSight withinIntellect :: "'kind \<Rightarrow> bool"
  assumes "trueObject colour \<and> visible colour \<and> trueObject otherTruth \<and> \<not> visible otherTruth"
    "\<forall> x. withinSight x \<longleftrightarrow> visible x"
    "\<forall> x. trueObject x \<longrightarrow> withinIntellect x"
  shows "(withinSight colour \<and> withinIntellect colour) \<and> (withinIntellect otherTruth \<and> \<not> withinSight otherTruth)"
  using assms by blast

lemma the_divine_acts_of_understanding_and_willing_coincide_with_being_under_the_pure_actuality_premise:
  fixes being knowing willing :: "'kind"
    and potentialTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and unrestricted :: "'kind \<Rightarrow> bool"
  assumes "knowing \<noteq> being \<longrightarrow> potentialTo being knowing"
    "willing \<noteq> being \<longrightarrow> potentialTo being willing"
    "\<forall> f. \<not> potentialTo being f"
    "unrestricted being"
  shows "(knowing = being \<and> willing = being) \<and> (knowing = willing \<and> unrestricted knowing)"
  using the_divine_act_of_understanding_is_substance[where intellectAct=knowing and substance=being and potentialTo=potentialTo] assms by metis

lemma nutrition_can_manifest_life_in_a_subject_that_does_not_exercise_intellectual_activity:
  fixes plant angel :: "'kind"
    and nourishes understands alive :: "'kind \<Rightarrow> bool"
  assumes "nourishes plant \<and> \<not> understands plant"
    "understands angel"
    "\<forall> x. nourishes x \<longrightarrow> alive x"
    "\<forall> x. understands x \<longrightarrow> alive x"
  shows "(alive plant \<and> alive angel) \<and> \<not> (\<forall> x. alive x \<longrightarrow> understands x)"
  using assms by blast

lemma the_angels_own_essence_can_ground_its_self_knowledge_without_grounding_all_knowledge_within_its_intellectual_range:
  fixes self other :: "'kind"
    and known throughSelf :: "'kind \<Rightarrow> bool"
  assumes "known self \<and> throughSelf self"
    "known other \<and> \<not> throughSelf other"
  shows "(self \<noteq> other \<and> throughSelf self) \<and> \<not> (\<forall> x. known x \<longrightarrow> throughSelf x)"
  using assms by metis

end
