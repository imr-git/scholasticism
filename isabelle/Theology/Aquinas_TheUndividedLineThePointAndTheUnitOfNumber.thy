theory Aquinas_TheUndividedLineThePointAndTheUnitOfNumber
  imports Aquinas_UnderstandingOneConclusionFromProximateAndFirstCauses
begin

lemma a_principle_required_for_a_completed_explanation_need_not_be_the_first_event_of_discovery:
  fixes initial finished :: "'stage"
    and recordsEffect knowsCause knowsWhy :: "'stage \<Rightarrow> bool"
  assumes "recordsEffect initial \<and> \<not> knowsCause initial"
    "knowsWhy finished"
    "\<forall> s. knowsWhy s \<longrightarrow> knowsCause s"
  shows "(recordsEffect initial \<and> \<not> knowsWhy initial) \<and> knowsCause finished \<and> initial \<noteq> finished"
  using assms by blast

lemma using_points_as_ends_of_a_finite_line_and_units_as_a_measure_gives_two_specific_definitional_dependencies:
  fixes segment number divisible :: "'account"
    and point unit :: "'element"
    and uses :: "'account \<Rightarrow> 'element \<Rightarrow> bool"
  assumes "uses segment point"
    "uses number unit"
    "\<not> uses divisible point"
  shows "(uses segment point \<and> uses number unit) \<and> segment \<noteq> divisible \<and> \<not> (\<forall> a. uses a point)"
  using assms by blast

lemma sharing_simplicity_with_a_power_does_not_suffice_to_be_its_first_known_object:
  fixes sight hearing colour :: "'thing"
    and commonPower :: "'thing \<Rightarrow> bool"
    and properTo :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "commonPower sight \<and> commonPower hearing"
    "\<not> commonPower colour"
    "properTo sight colour \<and> \<not> properTo sight hearing"
  shows "(properTo sight colour \<and> \<not> properTo sight hearing) \<and> \<not> commonPower colour \<and> \<not> (\<forall> x p. commonPower x \<longrightarrow> commonPower p \<longrightarrow> properTo x p)"
  using assms by blast

lemma the_indivisible_defined_by_removing_parts_depends_in_knowledge_on_what_part_means:
  fixes point part :: "'concept"
    and privative uses prior :: "'concept \<Rightarrow> 'concept \<Rightarrow> bool"
  assumes "privative point part"
    "\<forall> x y. privative x y \<longrightarrow> uses x y"
    "\<forall> x y. uses x y \<longrightarrow> prior y x"
  shows "prior part point \<and> uses point part"
  proof -
  note h = a_privative_definition_presupposes_knowledge_of_its_positive_term[where point=point and part=part and privativelyDefinedThrough=privative and priorInKnowledge=prior and usesInAccount=uses, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_line_unbroken_in_act_can_have_two_equal_potential_parts:
  fixes halfLength :: "nat"
    and actuallyCut :: "bool"
  assumes "0 < halfLength"
    "\<not> actuallyCut"
  shows "\<not> actuallyCut \<and> (\<exists> left right. 0 < left \<and> left = right \<and> left + right = halfLength + halfLength \<and> left < halfLength + halfLength)"
  proof -
  have n: "halfLength < halfLength + halfLength" using assms by simp
  show ?thesis using assms n by blast
qed

lemma grasping_a_species_as_one_object_precedes_articulating_its_parts_as_parts_of_its_definition:
  fixes early late :: "'stage"
    and recognizesWhole knowsElements knowsElementsAsParts :: "'stage \<Rightarrow> bool"
  assumes "recognizesWhole early \<and> knowsElements early \<and> \<not> knowsElementsAsParts early"
    "knowsElementsAsParts late"
    "\<forall> s. knowsElementsAsParts s \<longrightarrow> recognizesWhole s"
  shows "(recognizesWhole early \<and> \<not> knowsElementsAsParts early) \<and> recognizesWhole late \<and> \<not> (\<forall> s. knowsElements s \<longrightarrow> knowsElementsAsParts s)"
  using assms by blast

lemma the_order_for_a_privatively_conceived_point_cannot_be_transferred_to_a_whole_grasped_before_division:
  fixes whole analysis part point :: "'concept"
    and prior :: "'concept \<Rightarrow> 'concept \<Rightarrow> bool"
  assumes "prior whole analysis"
    "prior part point"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "(prior whole analysis \<and> \<not> prior analysis whole) \<and> (prior part point \<and> \<not> prior point part) \<and> \<not> (whole = point \<and> analysis = part)"
  using assms by blast

lemma learning_a_cause_from_an_observed_effect_can_precede_the_return_from_that_cause_to_an_explanation_of_the_effect:
  fixes effect cause :: "'object"
    and discovery explains :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "discovery effect cause"
    "explains cause effect"
    "\<forall> x y. discovery x y \<longrightarrow> \<not> discovery y x"
  shows "(discovery effect cause \<and> explains cause effect) \<and> \<not> (\<forall> x y. explains x y \<longrightarrow> discovery x y)"
  using assms by blast

lemma a_boundary_of_a_segment_and_a_point_marked_on_a_closed_line_have_different_roles:
  fixes startPoint mark :: "'point"
    and onLoop :: "'point \<Rightarrow> bool"
    and beforeOnLoop beforeOnSegment :: "'point \<Rightarrow> 'point \<Rightarrow> bool"
  assumes "onLoop mark"
    "\<forall> x. onLoop x \<longrightarrow> (\<exists> y. beforeOnLoop y x)"
    "\<not> (\<exists> y. beforeOnSegment y startPoint)"
  shows "(\<exists> y. beforeOnLoop y mark) \<and> \<not> (\<forall> x. (\<exists> y. beforeOnSegment y x))"
  using assms by blast

lemma one_measures_a_number_without_belonging_to_every_account_of_divisibility:
  fixes unitSize :: "nat"
  assumes "0 < unitSize"
  shows "unitSize + unitSize + unitSize = 3 * unitSize \<and> unitSize < 3 * unitSize"
  using assms by linarith

lemma an_object_is_known_through_its_likeness_in_the_knower_rather_than_merely_through_resembling_the_knowing_power:
  fixes hearing colour :: "'object"
    and resemblesSight presentedByVisualSpecies :: "'object \<Rightarrow> bool"
  assumes "resemblesSight hearing \<and> \<not> resemblesSight colour"
    "\<not> presentedByVisualSpecies hearing \<and> presentedByVisualSpecies colour"
  shows "\<not> (\<forall> x. resemblesSight x \<longrightarrow> presentedByVisualSpecies x) \<and> \<not> (\<forall> x. presentedByVisualSpecies x \<longrightarrow> resemblesSight x)"
  using assms by blast

end
