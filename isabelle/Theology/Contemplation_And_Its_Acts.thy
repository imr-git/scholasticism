theory Contemplation_And_Its_Acts
  imports Ordering_A_Life
begin

lemma love_can_move_the_intellect_to_contemplate_and_delight_can_follow:
  fixes loves studies delightsIn :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "loves person truth"
    "\<forall> p t. loves p t \<longrightarrow> studies p t"
    "\<forall> p t. loves p t \<longrightarrow> studies p t \<longrightarrow> delightsIn p t"
  shows "studies person truth \<and> delightsIn person truth"
  using assms by blast

lemma quieting_an_impediment_disposes_a_person_to_contemplation:
  fixes restrainsDisturbance removesImpediment disposesToContemplation :: "'v \<Rightarrow> bool"
    and virtue :: "'v"
  assumes "restrainsDisturbance virtue"
    "\<forall> v. restrainsDisturbance v \<longrightarrow> removesImpediment v"
    "\<forall> v. removesImpediment v \<longrightarrow> disposesToContemplation v"
  shows "disposesToContemplation virtue"
  using assms by blast

lemma several_acts_of_inquiry_can_terminate_in_one_consideration_of_truth:
  fixes prepares :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and reception reasoning :: "'a"
    and truth :: "'t"
  assumes "prepares reception truth"
    "prepares reasoning truth"
    "reception \<noteq> reasoning"
  shows "\<exists> t. \<exists> a b. a \<noteq> b \<and> prepares a t \<and> prepares b t"
  using assms by blast

lemma considering_a_created_effect_can_serve_the_contemplation_of_divine_truth:
  fixes effectOf leadsTo :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and principal secondary :: "'o \<Rightarrow> bool"
    and effect cause :: "'o"
  assumes "effectOf effect cause"
    "\<forall> x y. effectOf x y \<longrightarrow> leadsTo x y"
    "principal cause"
    "\<forall> x y. leadsTo x y \<longrightarrow> principal y \<longrightarrow> secondary x"
  shows "principal cause \<and> secondary effect"
  using assms by blast

lemma pauls_rapture_marks_an_exception_to_ordinary_image_based_contemplation:
  fixes seesEssence usesImages attendsToSenses :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "seesEssence episode"
    "\<forall> e. seesEssence e \<longrightarrow> \<not> usesImages e"
    "\<forall> e. attendsToSenses e \<longrightarrow> usesImages e"
  shows "\<not> attendsToSenses episode"
  using assms by (rule vision_without_images_excludes_simultaneous_attention_to_sensed_objects)

lemma movement_in_thought_can_combine_variety_with_a_unifying_reference:
  fixes attendsTo :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and holdsCommonReference :: "'a \<Rightarrow> bool"
    and movement :: "'a"
    and first second :: "'o"
  assumes "first \<noteq> second"
    "attendsTo movement first"
    "attendsTo movement second"
    "holdsCommonReference movement"
  shows "\<exists> a. holdsCommonReference a \<and> (\<exists> x y. x \<noteq> y \<and> attendsTo a x \<and> attendsTo a y)"
  using assms by blast

lemma delight_in_the_object_and_delight_in_the_operation_have_distinct_grounds:
  fixes fittingActivity reachesBeloved pleasantInExercise pleasantInObject :: "'e \<Rightarrow> bool"
    and contemplation :: "'e"
  assumes "fittingActivity contemplation"
    "reachesBeloved contemplation"
    "\<forall> e. fittingActivity e \<longrightarrow> pleasantInExercise e"
    "\<forall> e. reachesBeloved e \<longrightarrow> pleasantInObject e"
  shows "pleasantInExercise contemplation \<and> pleasantInObject contemplation"
  using assms by blast

lemma the_endurance_of_a_contemplated_object_differs_from_continuity_of_attention:
  fixes truthRemains attending :: "'t \<Rightarrow> bool"
    and first later :: "'t"
  assumes "truthRemains first"
    "truthRemains later"
    "attending first"
    "\<not> attending later"
  shows "(truthRemains first \<and> attending first) \<and> (truthRemains later \<and> \<not> attending later)"
  using assms by blast

end
