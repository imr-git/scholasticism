theory Aquinas_TheBelieversAwarenessOfFaithAndThePhysiciansReasonForGivingMedicine
  imports Aquinas_SocratesKnowingThatHeThinksAndTheInquiryIntoWhatAMindIs Lombard_Faith_Assent_And_Understanding_Arguments
begin

lemma the_faith_the_believer_now_sees_in_himself_can_be_directed_to_an_object_that_he_does_not_see:
  fixes faith article :: "'item"
    and seen believed :: "'item \<Rightarrow> bool"
  assumes "seen faith"
    "believed article"
    "\<forall> x. believed x \<longrightarrow> \<not> seen x"
  shows "(seen faith \<and> \<not> seen article) \<and> faith \<noteq> article \<and> (\<exists> x. believed x \<and> \<not> seen x)"
  proof -
  note h = awareness_of_ones_own_faith_does_not_make_its_object_visible[where habit=faith and article=article and seen=seen and believed=believed, OF assms]
  show ?thesis using h assms by blast
qed

lemma both_a_habit_and_a_sensible_likeness_can_be_present_to_the_knower_without_both_being_its_present_object:
  fixes habit species :: "'item"
    and interior attended operative :: "'item \<Rightarrow> bool"
  assumes "interior habit \<and> operative habit \<and> \<not> attended habit"
    "interior species"
  shows "(interior species \<and> interior habit \<and> operative habit) \<and> \<not> (\<forall> x. interior x \<longrightarrow> attended x)"
  using assms by blast

lemma a_disposition_enabling_an_act_of_knowledge_need_not_be_the_better_known_object_of_that_act:
  fixes habit conclusion :: "'item"
    and enables :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and attended :: "'item \<Rightarrow> bool"
  assumes "enables habit conclusion"
    "attended conclusion \<and> \<not> attended habit"
  shows "habit \<noteq> conclusion \<and> \<not> (\<forall> x y. enables x y \<longrightarrow> attended y \<longrightarrow> attended x)"
  using assms by blast

lemma the_activity_considered_in_defining_a_power_also_supplies_the_explanatory_route_to_a_disposition_for_that_activity:
  fixes object act power habit :: "'item"
    and prior :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "prior object act"
    "prior act power"
    "prior act habit"
    "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
  shows "(prior object power \<and> prior object habit) \<and> prior act habit"
  using assms by blast

lemma perceiving_an_act_characteristic_of_a_habit_can_reveal_its_possession_before_a_complete_definition_is_available:
  fixes habit :: "'habit"
    and deed :: "'act"
    and produces :: "'habit \<Rightarrow> 'act \<Rightarrow> bool"
    and noticed :: "'act \<Rightarrow> bool"
    and characteristic :: "'act \<Rightarrow> 'habit \<Rightarrow> bool"
    and recognized defined :: "'habit \<Rightarrow> bool"
  assumes "produces habit deed"
    "noticed deed"
    "characteristic deed habit"
    "\<forall> h d. produces h d \<longrightarrow> noticed d \<longrightarrow> characteristic d h \<longrightarrow> recognized h"
    "\<not> defined habit"
  shows "(recognized habit \<and> \<not> defined habit) \<and> \<not> (\<forall> h. recognized h \<longrightarrow> defined h)"
  proof -
  note h = a_habit_is_detected_through_its_characteristic_act[where habit=habit and act=deed and produces=produces and perceived=noticed and attributable=characteristic and recognized=recognized, OF assms(1-4)]
  show ?thesis using h assms(5) by blast
qed

lemma a_believers_inward_awareness_of_assent_can_disclose_faith_without_a_visible_bodily_sign:
  fixes silent :: "'occasion"
    and perceivesBelieving knowsFaith outward :: "'occasion \<Rightarrow> bool"
  assumes "perceivesBelieving silent"
    "\<not> outward silent"
    "\<forall> s. perceivesBelieving s \<longrightarrow> knowsFaith s"
  shows "(knowsFaith silent \<and> \<not> outward silent) \<and> \<not> (\<forall> s. knowsFaith s \<longrightarrow> outward s)"
  using assms by blast

lemma the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act:
  fixes habit triangle :: "'item"
    and used attended :: "'item \<Rightarrow> bool"
  assumes "used habit \<and> \<not> attended habit"
    "attended triangle"
  shows "habit \<noteq> triangle \<and> (\<exists> x. used x \<and> \<not> attended x) \<and> \<not> (\<forall> x. used x \<longrightarrow> attended x)"
  using assms by blast

lemma health_sought_for_life_and_health_produced_by_medicine_reverse_the_rank_of_the_other_term_in_desire:
  fixes life health medicine :: "'good"
    and desired :: "'good \<Rightarrow> nat"
    and forEnd producedBy :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes "forEnd health life"
    "producedBy health medicine"
    "\<forall> x y. forEnd x y \<longrightarrow> desired x < desired y"
    "desired medicine < desired health"
  shows "(desired medicine < desired health \<and> desired health < desired life) \<and> \<not> (\<forall> x y. producedBy x y \<longrightarrow> desired x < desired y)"
  proof -
  have rising: "desired health < desired life" using assms by blast
  have noTransfer: "\<not> (\<forall>x y. producedBy x y \<longrightarrow> desired x < desired y)" using assms(2,4) less_asym by blast
  show ?thesis using assms(4) rising noTransfer by blast
qed

end
