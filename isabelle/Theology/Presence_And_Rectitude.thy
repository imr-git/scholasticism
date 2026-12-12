theory Presence_And_Rectitude
  imports Delight_And_Its_Object The_Object_Of_Vision
begin

lemma holding_the_divine_good_present_can_coexist_with_a_finite_light_of_vision:
  fixes p :: "'p" and created exhaustive unlimited present holds :: "'p \<Rightarrow> bool"
  assumes finite_light: "\<forall>x. created x \<longrightarrow> \<not> unlimited x" and adequacy: "\<forall>x. exhaustive x \<longrightarrow> unlimited x"
    and creature: "created p" and attained: "present p" and possession: "\<And>x. present x \<Longrightarrow> holds x"
  shows "holds p \<and> \<not> exhaustive p \<and> \<not> (\<forall>x. holds x \<longrightarrow> exhaustive x)"
  using vision_falls_short_of_comprehension[where created=created and comprehends=exhaustive and unlimitedLight=unlimited, OF finite_light adequacy]
    creature attained possession by blast

lemma two_operations_leave_room_for_a_relation_to_the_good_already_present:
  shows "\<exists>hasPower :: bool \<Rightarrow> bool. \<exists>actOf :: bool \<Rightarrow> bool. \<exists>attains :: bool \<Rightarrow> unit \<Rightarrow> bool.
    (\<forall>x. hasPower x) \<and> actOf True \<noteq> actOf False \<and> (\<forall>a. a = actOf True \<or> a = actOf False) \<and> attains (actOf True) ()"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ "\<lambda>a _. a"], auto)

lemma the_prize_of_the_completed_spiritual_race_supplies_the_relevant_sense_of_grasping:
  fixes p :: "'p" and crown :: "'g" and finishes happy :: "'p \<Rightarrow> bool" and reserved paid grasps :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "finishes p" "\<And>x. finishes x \<Longrightarrow> reserved x crown" "\<And>x. paid x crown \<Longrightarrow> happy x" "\<And>x. paid x crown \<Longrightarrow> grasps x crown"
  shows "reserved p crown \<and> (paid p crown \<longrightarrow> happy p \<and> grasps p crown)" using assms by blast

lemma pursuit_of_the_loved_last_end_selects_the_relation_of_hope:
  fixes s :: "'s" and present impossible hopeful seeks :: "'s \<Rightarrow> bool"
  assumes "\<And>t. present t \<or> impossible t \<or> hopeful t" "\<And>t. present t \<Longrightarrow> \<not> seeks t" "\<And>t. impossible t \<Longrightarrow> \<not> seeks t" "seeks s"
  shows "hopeful s \<and> \<not> present s \<and> \<not> impossible s" using assms by blast

lemma the_three_aspects_of_beatitude_complete_distinct_relations_to_the_end:
  fixes earlier later :: "'s" and hopes happy knowledge present loved vision holds rejoices :: "'s \<Rightarrow> bool"
  assumes expectation: "hopes earlier" and absence: "\<And>t. hopes t \<Longrightarrow> \<not> present t" and blessed: "happy later"
    and completion: "\<forall>t. happy t \<longrightarrow> knowledge t \<and> present t \<and> loved t" and sight: "\<forall>t. knowledge t \<longrightarrow> vision t"
    and grasp: "\<forall>t. present t \<longrightarrow> holds t" and rest: "\<forall>t. present t \<longrightarrow> loved t \<longrightarrow> rejoices t"
  shows "earlier \<noteq> later \<and> \<not> hopes later \<and> vision later \<and> holds later \<and> rejoices later"
  using vision_comprehension_fruition[where happy=happy and perfectKnowledge=knowledge and present=present and loved=loved and
    vision=vision and comprehension=holds and fruition=rejoices, OF completion sight grasp rest blessed]
    expectation absence blessed completion by blast

lemma a_single_appetite_can_love_and_hope_then_possess_and_rejoice_in_the_same_good:
  fixes start finish :: "'s" and g :: "'g" and loves hopes sees present joys :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
  assumes initial: "loves start g \<and> hopes start g" and later: "loves finish g \<and> sees finish g"
    and absence: "\<And>t a. hopes t a \<Longrightarrow> \<not> present t a" and sight: "\<And>t a. sees t a \<Longrightarrow> present t a"
    and repose: "\<And>t a. loves t a \<Longrightarrow> present t a \<Longrightarrow> joys t a" and object: "\<And>t a. joys t a \<Longrightarrow> present t a"
  shows "loves start g \<and> \<not> joys start g \<and> present finish g \<and> joys finish g"
  using charity_rejoices_in_the_same_beloved_good_that_vision_makes_present[where p=finish and g=g and loves=loves and sees=sees and present=present and rejoices=joys,
    OF later[THEN conjunct1] later[THEN conjunct2] sight repose object] initial absence by blast

lemma knowledge_of_an_ordinary_truth_by_an_impure_knower_does_not_supply_a_vision_of_goodness:
  fixes p :: "'p" and truth god :: "'g" and knows :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and upright :: "'p \<Rightarrow> bool"
  assumes "knows p truth" "\<not> upright p" "\<And>x. knows x god \<Longrightarrow> upright x"
  shows "truth \<noteq> god \<and> \<not> knows p god \<and> \<not> (\<forall>x y. knows x y \<longrightarrow> upright x)" using assms by blast

lemma every_volition_can_have_prior_understanding_while_a_volition_precedes_final_vision:
  shows "\<exists>intellectual voluntary :: nat \<Rightarrow> bool. intellectual 0 \<and> voluntary 1 \<and> intellectual 2 \<and>
    (\<forall>a. voluntary a \<longrightarrow> (\<exists>i. intellectual i \<and> i < a)) \<and> \<not> (\<forall>i w. intellectual i \<longrightarrow> voluntary w \<longrightarrow> i < w)"
  by (rule exI[of _ "\<lambda>n :: nat. n = 0 \<or> n = 2"], rule exI[of _ "\<lambda>n :: nat. n = 1"], auto)

lemma arrival_can_discharge_an_instrument_of_motion_while_due_order_persists:
  fixes vessel dueOrder :: "'m" and toEnd neededAtEnd :: "'m \<Rightarrow> bool"
  assumes "toEnd vessel" "\<not> neededAtEnd vessel" "toEnd dueOrder" "neededAtEnd dueOrder"
  shows "vessel \<noteq> dueOrder \<and> (\<exists>m. toEnd m \<and> \<not> neededAtEnd m) \<and> \<not> (\<forall>m. toEnd m \<longrightarrow> \<not> neededAtEnd m)" using assms by blast

lemma the_promise_to_the_pure_and_the_requirement_of_holiness_have_distinct_directions:
  fixes pure holy sees upright :: "'p \<Rightarrow> bool"
  assumes "\<And>x. pure x \<Longrightarrow> sees x" "\<And>x. \<not> holy x \<Longrightarrow> \<not> sees x" "\<And>x. holy x \<Longrightarrow> upright x"
  shows "(\<forall>x. pure x \<longrightarrow> sees x \<and> upright x) \<and> (\<forall>x. sees x \<longrightarrow> upright x)" using assms by blast

lemma rectitude_preparing_for_attainment_and_rectitude_in_vision_require_two_arguments:
  fixes earlier later :: "'s" and attains :: "'s \<Rightarrow> 's \<Rightarrow> bool" and disposed happy sees upright :: "'s \<Rightarrow> bool"
    and loves ordered :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
  assumes arrival: "attains earlier later" and preparation: "\<And>s t. attains s t \<Longrightarrow> disposed s" and disposition: "\<And>s. disposed s \<Longrightarrow> upright s"
    and blessed: "happy later" and vision: "\<forall>s. happy s \<longrightarrow> sees s" and goodness: "\<forall>s g. sees s \<longrightarrow> loves s g \<longrightarrow> ordered s g"
    and rectitude: "\<forall>s. (\<forall>g. loves s g \<longrightarrow> ordered s g) \<longrightarrow> upright s"
  shows "upright earlier \<and> upright later \<and> (\<forall>g. loves later g \<longrightarrow> ordered later g)"
  using vision_orders_the_will[where happy=happy and seesGoodness=sees and upright=upright and loves=loves and ordered=ordered,
    OF vision goodness rectitude blessed] arrival preparation disposition blessed vision goodness by blast

lemma holding_what_is_seen_needs_no_object_besides_the_good_seen_and_enjoyed:
  fixes p :: "'p" and g :: "'g" and sees enjoys present holds :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "sees p g" "enjoys p g" "\<And>x y. sees x y \<Longrightarrow> present x y" "\<And>x y. present x y \<Longrightarrow> holds x y"
  shows "\<exists>y. sees p y \<and> enjoys p y \<and> holds p y" using assms by blast

lemma a_promise_of_vision_to_the_pure_by_itself_leaves_its_converse_open:
  shows "\<exists>pure sees :: bool \<Rightarrow> bool. (\<forall>x. pure x \<longrightarrow> sees x) \<and> pure True \<and> sees False \<and> \<not> pure False"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>_. True"], simp)

end
