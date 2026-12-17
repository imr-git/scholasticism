theory Aquinas_FromEmbodiedUnderstandingToTheOrderOfAgents
  imports Aquinas_SecondaryAgents
begin

lemma theological_relevance_and_allocation_to_the_first_part_are_distinct_for_acts_of_appetite:
  fixes understanding appetite :: "'kind"
    and relevant moral here secondPart :: "'kind \<Rightarrow> bool"
  assumes "relevant understanding \<and> relevant appetite"
    "moral appetite"
    "\<forall> x. moral x \<longrightarrow> secondPart x"
    "\<forall> x. secondPart x \<longrightarrow> \<not> here x"
    "here understanding"
  shows "(relevant appetite \<and> secondPart appetite \<and> \<not> here appetite) \<and> \<not> (\<forall> x. relevant x \<longrightarrow> here x) \<and> understanding \<noteq> appetite"
  using assms by metis

lemma an_organ_can_be_a_prerequisite_of_an_intellectual_act_even_when_its_proper_operation_is_outside_the_direct_inquiry:
  fixes learner :: "'person"
    and nature :: "'kind"
    and understands considers turns :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and direct prerequisite :: "'kind \<Rightarrow> bool"
    and intellect sense :: "'kind"
  assumes "understands learner nature"
    "\<forall> x f. understands x f \<longrightarrow> considers x f"
    "\<forall> x f. considers x f \<longrightarrow> turns x f"
    "turns learner nature \<longrightarrow> prerequisite sense"
    "direct intellect \<and> \<not> direct sense"
  shows "(turns learner nature \<and> prerequisite sense) \<and> \<not> (\<forall> t. prerequisite t \<longrightarrow> direct t)"
  using embodied_understanding_requires_a_return_to_phantasms[where mind=learner and nature=nature and understands=understands and considersInParticular=considers and turnsToImage=turns, OF assms(1-3)] assms(4,5) by blast

lemma being_made_to_the_image_of_god_can_supply_an_end_of_production_without_equality_with_the_exemplar:
  fixes human god :: "'kind"
    and resembles derived image perfect equal :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and reachesEnd :: "'kind \<Rightarrow> bool"
  assumes "resembles human god"
    "derived human god"
    "\<forall> x y. resembles x y \<longrightarrow> derived x y \<longrightarrow> image x y"
    "\<forall> x y. perfect x y \<longrightarrow> equal x y"
    "\<not> equal human god"
    "\<forall> x. image x god \<longrightarrow> reachesEnd x"
  shows "(reachesEnd human \<and> image human god \<and> \<not> perfect human god) \<and> \<not> (\<forall> x. reachesEnd x \<longrightarrow> perfect x god)"
  using derivative_likeness_can_be_an_imperfect_image[where human=human and god=god and resembles=resembles and fromExemplar=derived and image=image and perfect=perfect and equalInPerfection=equal, OF assms(1-5)] assms(6) by blast

lemma one_effect_of_governance_can_be_the_work_of_a_created_agent_and_of_the_one_that_sustains_its_power:
  fixes god agent :: "'person"
    and effect :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and sustains :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and actsThrough :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "acts agent effect"
    "sustains god agent"
    "\<forall> x y e. sustains x y \<longrightarrow> acts y e \<longrightarrow> actsThrough x y e"
  shows "(acts agent effect \<and> actsThrough god agent effect) \<and> \<not> (\<forall> e. acts agent e \<longrightarrow> \<not> actsThrough god agent e)"
  using operative_secondary_causality_depends_on_a_sustained_power[where god=god and agent=agent and effect=effect and actsOn=acts and suppliesPower=sustains and actsThrough=actsThrough, OF assms] by blast

lemma the_spiritual_and_bodily_constitution_of_a_human_agent_requires_a_third_case_beside_the_two_pure_ones:
  fixes angel body human :: "'kind"
    and spiritual corporeal :: "'kind \<Rightarrow> bool"
  assumes "spiritual angel \<and> \<not> corporeal angel"
    "corporeal body \<and> \<not> spiritual body"
    "spiritual human \<and> corporeal human"
  shows "(human \<noteq> angel \<and> human \<noteq> body) \<and> \<not> (\<forall> x. (spiritual x \<and> \<not> corporeal x) \<or> (corporeal x \<and> \<not> spiritual x))"
  using assms by metis

lemma the_established_direction_of_illumination_distinguishes_an_ordered_pair_of_angels_and_excludes_mutual_illumination_in_that_respect:
  fixes higher lower :: "'kind"
    and superior illuminates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "illuminates higher lower"
    "\<forall> x y. illuminates x y \<longrightarrow> superior x y"
    "\<forall> x y. superior x y \<longrightarrow> \<not> superior y x"
  shows "(superior higher lower \<and> \<not> illuminates lower higher) \<and> higher \<noteq> lower"
  using angelic_illumination_obeys_the_order_of_intellectual_rank[where higher=higher and lower=lower and superior=superior and illuminates=illuminates] assms by metis

lemma a_human_agents_teaching_can_depend_on_the_pupils_own_inference_without_making_the_teacher_the_subject_of_that_act:
  fixes pupil teacher :: "'person"
    and premise conclusion :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and presents canInfer :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows pupil premise"
    "presents teacher premise conclusion"
    "\<forall> p q. presents teacher p q \<longrightarrow> canInfer pupil p q"
    "\<forall> x p q. knows x p \<longrightarrow> canInfer x p q \<longrightarrow> knows x q"
    "pupil \<noteq> teacher"
  shows "(presents teacher premise conclusion \<and> knows pupil conclusion) \<and> (\<exists> x y. x \<noteq> y \<and> presents y premise conclusion \<and> knows x conclusion)"
  using a_teacher_can_supply_the_order_by_which_a_learner_demonstrates[where pupil=pupil and teacher=teacher and premise=premise and conclusion=conclusion and knows=knows and showsConnection=presents and canInfer=canInfer, OF assms(1-4)] assms(2,5) by blast

lemma the_generative_principle_assumed_in_the_question_need_not_be_a_determinate_member_of_the_parent:
  fixes material member :: "'kind"
    and nutritive determinate potential generative :: "'kind \<Rightarrow> bool"
  assumes "nutritive material"
    "potential material"
    "\<forall> x. potential x \<longrightarrow> \<not> determinate x"
    "\<forall> x. nutritive x \<longrightarrow> potential x \<longrightarrow> generative x"
    "determinate member"
  shows "(generative material \<and> \<not> determinate material) \<and> material \<noteq> member"
  using the_generative_material_is_potential_to_the_whole_in_aquinas_account[where material=material and fromNutrition=nutritive and determinateMember=determinate and potentialToWhole=potential and suitableAsSeed=generative, OF assms(1-4)] assms(5) by metis

end
