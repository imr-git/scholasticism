theory The_Wound_Of_The_Heart
  imports Moral_Sorrow Moral_Passivity
begin

lemma an_injury_to_life_can_be_the_same_object_for_touch_and_for_interior_grief:
  assumes "againstLife wound" "touch wound" "internalAppraisal wound" "\<And>g. againstLife g \<Longrightarrow> touch g \<Longrightarrow> bodily g"
    "\<And>g. againstLife g \<Longrightarrow> internalAppraisal g \<Longrightarrow> interior g"
  shows "(bodily wound \<and> interior wound) \<and> \<not> (\<forall>g. interior g \<longrightarrow> \<not> againstLife g)"
  using assms by blast

lemma the_same_appetite_can_be_affected_through_the_body_and_in_its_own_right:
  fixes directRank mediatedRank directSteps mediatedSteps :: nat
  assumes "againstBody wound" "\<And>x. againstBody x \<Longrightarrow> againstAppetite x" "\<And>x. againstAppetite x \<Longrightarrow> distresses x"
    "directSteps = 0" "mediatedSteps = 1" "directSteps < mediatedSteps \<Longrightarrow> mediatedRank < directRank"
  shows "(againstAppetite wound \<and> distresses wound) \<and> mediatedRank < directRank"
  using assms by auto

lemma grasping_a_loss_through_a_likeness_does_not_make_the_likeness_the_loss_mourned:
  fixes clarity grasps :: "nat \<Rightarrow> nat"
  assumes "represents image thing" "harm thing" "\<not> harm image" "\<And>x y. represents x y \<Longrightarrow> harm y \<Longrightarrow> mourned y"
    "\<And>x. mourned x \<Longrightarrow> harm x" "clarity outer < clarity inner"
    "\<And>a b. clarity a < clarity b \<Longrightarrow> grasps a < grasps b"
  shows "(mourned thing \<and> \<not> mourned image \<and> image \<noteq> thing) \<and> grasps outer < grasps inner"
  using assms by auto

lemma every_tactile_wound_can_reach_an_interior_appraisal_but_the_converse_fails:
  assumes contact: "touch wound" and ext: "\<forall>g. touch g \<longrightarrow> interiorAppraisal g"
    and grasp: "interiorAppraisal loss" and beyond: "\<not> touch loss"
  shows "(interiorAppraisal wound \<and> interiorAppraisal loss \<and> wound \<noteq> loss) \<and>
    \<not> (\<forall>g. interiorAppraisal g \<longrightarrow> touch g)"
  using interior_apprehension_wider_than_touch[where touch=touch and interior=interiorAppraisal and loss=loss, OF ext grasp beyond] contact grasp beyond by blast

lemma the_possible_inward_reception_of_every_wound_does_not_make_every_wound_actually_grieved:
  "\<exists>(wound::bool \<Rightarrow> bool) possible actual (a::bool \<Rightarrow> nat) (b::bool \<Rightarrow> nat).
    (\<forall>x. wound x \<longrightarrow> possible x) \<and> (\<forall>x. actual x \<longrightarrow> possible x) \<and>
    (\<exists>x. wound x \<and> \<not> actual x) \<and> a False < a True \<and> b True < b False"
  by (rule exI[of _ Not], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id],
    rule exI[of _ "\<lambda>x. if x then 1 else 0"], rule exI[of _ "\<lambda>x. if x then 0 else 1"]) (simp add: all_bool_eq ex_bool_eq)

lemma accepting_one_pain_to_avoid_another_allows_interior_joy_or_a_compounded_grief:
  fixes external total :: "'e \<Rightarrow> nat"
  assumes "bodily accepted \<and> safeguards accepted" "\<And>e. safeguards e \<Longrightarrow> inwardJoy e"
    "bodily resisted \<and> inwardGrief resisted" "\<And>e. bodily e \<Longrightarrow> inwardGrief e \<Longrightarrow> external e < total e"
  shows "(bodily accepted \<and> inwardJoy accepted) \<and> external resisted < total resisted"
  using assms by blast

lemma the_bodily_effect_of_contact_does_not_measure_the_inward_gravity_of_every_pain:
  fixes physicalInner physicalOuter inwardOuter inwardInner :: nat
  assumes mind: "\<not> organic will" and touch: "organic sense" and required: "\<forall>f. proper f \<longrightarrow> organic f"
    and contact: "corruptsInContact" and bodily: "corruptsInContact \<Longrightarrow> organic sense \<Longrightarrow> physicalInner < physicalOuter"
    and depth: "inwardOuter < inwardInner"
  shows "(\<not> proper will \<and> physicalInner < physicalOuter) \<and>
    \<not> (physicalInner < physicalOuter \<longrightarrow> inwardInner < inwardOuter)"
proof -
  have conclusion: "organic sense \<and> \<not> proper will"
    by (rule proper_passion_requires_an_organic_change[where organChangeRequired=organic and properPassion=proper and will=will and sensitive=sense, OF mind touch required])
  have effect: "physicalInner < physicalOuter" using bodily contact conclusion by blast
  have contrary: "\<not> inwardInner < inwardOuter" using depth by simp
  from conclusion effect contrary show ?thesis by blast
qed

lemma the_parallel_members_of_sirachs_proverb_give_a_ranking_under_an_exegetical_premise:
  fixes rankOfMalice :: "'m \<Rightarrow> nat" and rankOfWound :: "'w \<Rightarrow> nat" and corresponds :: "'m \<Rightarrow> 'w"
  assumes h_heart: "corresponds named = heart" and h_body: "corresponds other = bodily"
    and h_reading: "rankOfMalice other < rankOfMalice named"
    and h_parallel: "\<And>a b. rankOfMalice a < rankOfMalice b \<Longrightarrow> rankOfWound (corresponds a) < rankOfWound (corresponds b)"
  shows "rankOfWound bodily < rankOfWound heart \<and> bodily \<noteq> heart"
proof -
  have r: "rankOfWound bodily < rankOfWound heart" using h_parallel[OF h_reading] h_heart h_body by simp
  from r show ?thesis by auto
qed


end
