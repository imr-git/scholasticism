theory Contemplating_An_Evil_And_Delighting_In_Truth
  imports What_Joy_And_Sorrow_Are_About Enjoying_The_End_And_Judging_The_Will The_Breadth_Of_The_Heart_And_The_Thirst_Of_Wisdom
begin

lemma the_sin_considered_can_move_a_penitent_to_sorrow_while_consideration_remains_a_good:
  fixes sin act :: "'g" and contraryToLove grieves inquiryIntoTruth trueConsideration intellectualGood :: "'g \<Rightarrow> bool"
  assumes "contraryToLove sin" "\<And>x. contraryToLove x \<Longrightarrow> grieves x" "inquiryIntoTruth act"
    "\<And>x. inquiryIntoTruth x \<Longrightarrow> trueConsideration x" "\<And>x. trueConsideration x \<Longrightarrow> intellectualGood x"
    "\<And>x. intellectualGood x \<Longrightarrow> \<not> contraryToLove x" "grieves sin \<Longrightarrow> repents"
  shows "(grieves sin \<and> repents) \<and> (intellectualGood act \<and> \<not> contraryToLove act) \<and> sin \<noteq> act"
  using assms by auto

lemma a_contrast_that_gives_knowledge_of_its_opposite_need_not_divide_the_science:
  fixes science :: "'g \<Rightarrow> 'k" and physical contrast :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and contrary :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes h_physical: "physical hot cold" and byContrast: "\<And>x y. physical x y \<Longrightarrow> contrast x y"
    and inquiry: "\<And>x y. contrast x y \<Longrightarrow> science x = science y" and h_distinct: "\<forall>k. \<not> contrary k k"
  shows "(physical hot cold \<and> \<not> contrary (science hot) (science cold)) \<and>
    \<not> (\<forall>x y. physical x y \<longrightarrow> contrary (science x) (science y))"
proof -
  have same: "science hot = science cold" using inquiry byContrast h_physical by blast
  have "\<not> contrary (science hot) (science cold)"
    by (rule no_per_se_contrary_to_delight_in_contemplating[where knowledgeOf=science and contrary=contrary and x=hot and y=cold, OF same h_distinct])
  with h_physical show ?thesis by blast
qed

lemma the_pleasure_of_knowing_can_outlast_lack_while_drinking_as_relief_requires_thirst:
  assumes lesson: "learns pupil \<and> pleasant pupil" and vision: "contemplates thinker" and possession: "known thinker"
    and joy: "\<forall>a. contemplates a \<longrightarrow> pleasant a" and novelty: "\<forall>a. learns a \<longrightarrow> \<not> known a"
    and h_drink: "relief \<Longrightarrow> thirst" and quenched: "\<not> thirst"
  shows "(\<exists>a. pleasant a \<and> \<not> learns a) \<and> \<not> relief \<and> \<not> (\<forall>a. pleasant a \<longrightarrow> learns a)"
  using joy_in_learning_and_joy_in_contemplating_a_known_truth_need_not_be_the_same_kind_of_change[where pupil=pupil and thinker=thinker and learns=learns and pleasant=pleasant and contemplates=contemplates and known=known, OF lesson vision possession joy novelty] h_drink quenched by blast

lemma displacement_of_a_higher_inquiry_and_disordered_affection_are_distinct_objections_to_an_exercise:
  assumes "considersTrue lesser \<and> considersTrue other" "\<And>a. considersTrue a \<Longrightarrow> worthwhile a"
    "takesSlot lesser higher" "\<And>a. takesSlot a higher \<Longrightarrow> unfitting a"
    "disordered other" "\<And>a. disordered a \<Longrightarrow> unfitting a"
  shows "(worthwhile lesser \<and> unfitting lesser) \<and> (worthwhile other \<and> unfitting other) \<and>
    \<not> (\<forall>a. unfitting a \<longrightarrow> \<not> worthwhile a)"
  using assms by blast

lemma the_sense_organ_can_tire_in_the_service_of_a_mind_which_has_no_bodily_organ:
  assumes "uses mind sense" "\<not> organ mind" "organ sense" "bitter sense \<or> prolonged sense"
    "\<And>f. organ f \<Longrightarrow> bitter f \<Longrightarrow> directlyAfflicted f" "\<And>f. organ f \<Longrightarrow> prolonged f \<Longrightarrow> directlyAfflicted f"
    "\<And>f. directlyAfflicted f \<Longrightarrow> organ f" "\<And>f g. uses f g \<Longrightarrow> directlyAfflicted g \<Longrightarrow> burdened f"
  shows "(directlyAfflicted sense \<and> burdened mind) \<and> \<not> directlyAfflicted mind \<and> mind \<noteq> sense"
proof -
  have directSense: "directlyAfflicted sense"
    using assms(4) assms(5)[OF assms(3)] assms(6)[OF assms(3)] by blast
  have burden: "burdened mind" by (rule assms(8)[OF assms(1) directSense])
  have indirect: "\<not> directlyAfflicted mind" using assms(2) assms(7)[of mind] by blast
  have separate: "mind \<noteq> sense" using assms(2,3) by auto
  from directSense burden indirect separate show ?thesis by blast
qed

lemma physical_weariness_can_interrupt_study_while_the_wisdom_studied_is_still_welcome:
  assumes h_study: "longStudy p" and weariness: "\<And>x. longStudy x \<Longrightarrow> tired x"
    and h_limit: "\<And>x. tired x \<Longrightarrow> \<not> continues x" and h_welcome: "relishes p"
  shows "(tired p \<and> \<not> continues p \<and> relishes p) \<and> \<not> (\<forall>x. \<not> continues x \<longrightarrow> \<not> relishes x)"
proof -
  have strain: "tired p" using h_study weariness by blast
  from fatigue_of_a_supporting_power_can_halt_contemplation_without_satiety_with_its_object[where p=p and tired=tired and continues=continues and relishes=relishes, OF strain h_limit h_welcome] strain show ?thesis by blast
qed

lemma grieving_an_obstacle_to_contemplation_expresses_the_orientation_of_delight_in_its_exercise:
  fixes pursues rejects :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and opposed :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and aligned :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and kind :: "'g \<Rightarrow> 'k"
  assumes desire: "pursues joy exercise" and h_opposes: "opposed exercise obstacle"
    and interruption: "stops obstacle \<or> makesHard obstacle" and aversion: "\<And>x. stops x \<or> makesHard x \<Longrightarrow> rejects grief x"
    and h_direction: "\<forall>a b g e. pursues a g \<longrightarrow> rejects b e \<longrightarrow> opposed g e \<longrightarrow> aligned a b"
    and disparate: "kind fatigue \<noteq> kind exercise"
  shows "aligned joy grief \<and> fatigue \<noteq> exercise"
proof -
  have reject: "rejects grief obstacle" using interruption aversion by blast
  have "aligned joy grief" by (rule sorrow_and_joy_can_agree_in_direction[where pursues=pursues and rejects=rejects and opposed=opposed and aligned=aligned and good=exercise and evil=obstacle and joy=joy and grief=grief, OF desire reject h_opposes h_direction])
  with disparate show ?thesis by auto
qed

lemma the_three_sources_of_sorrow_leave_no_specific_contrary_to_joy_in_the_act_of_contemplating:
  fixes science :: "'g \<Rightarrow> 'k" and opposes :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes branches: "intrinsic s \<or> atObstacle s \<or> atFatigue s"
    and oneScience: "intrinsic s \<Longrightarrow> science object = science comparison"
    and irreflexive: "\<forall>k. \<not> opposes k k"
    and fromObject: "intrinsic s \<Longrightarrow> contraryToJoy s \<Longrightarrow> opposes (science object) (science comparison)"
    and accord: "atObstacle s \<Longrightarrow> aligned s" and opposition: "contraryToJoy s \<Longrightarrow> \<not> aligned s"
    and otherGenus: "atFatigue s \<Longrightarrow> \<not> sameGenus s" and commonGenus: "contraryToJoy s \<Longrightarrow> sameGenus s"
  shows "\<not> contraryToJoy s"
proof -
  have first: "intrinsic s \<Longrightarrow> \<not> opposes (science object) (science comparison)"
  proof -
    assume h: "intrinsic s"
    from no_per_se_contrary_to_delight_in_contemplating[where knowledgeOf=science and contrary=opposes and x=object and y=comparison, OF oneScience[OF h] irreflexive] show "\<not> opposes (science object) (science comparison)" .
  qed
  from first branches fromObject accord opposition otherGenus commonGenus show ?thesis by blast
qed


end
