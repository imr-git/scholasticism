theory Faith_Interior_Act
  imports Faith_Creeds_Disputed
begin

lemma believing_combines_assent_with_unfinished_inquiry:
  fixes assents sees doubts scientific :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "assents a \<and> \<not> sees a"
    "\<forall> x. doubts x \<longrightarrow> \<not> assents x"
    "\<forall> x. scientific x \<longrightarrow> sees x"
  shows "\<not> doubts a \<and> \<not> scientific a"
  using assms by blast

lemma three_descriptions_belong_to_one_act_of_faith:
  fixes concernsGod trustsGod tendsToGod :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "concernsGod a \<and> trustsGod a"
    "tendsToGod a"
  shows "\<exists> x. concernsGod x \<and> trustsGod x \<and> tendsToGod x"
  using assms by blast

lemma the_way_to_vision_includes_belief_in_the_divine_teacher:
  fixes reachesVision divinelyTaught trustsTeacher :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "reachesVision a"
    "\<forall> x. reachesVision x \<longrightarrow> divinelyTaught x"
    "\<forall> x. divinelyTaught x \<longrightarrow> trustsTeacher x"
  shows "trustsTeacher a"
  using assms by blast

lemma testimony_can_make_demonstrable_truths_accessible_to_more_people:
  fixes lacksStudy canDemonstrate receives :: "'a \<Rightarrow> bool"
    and learner :: "'a"
  assumes "lacksStudy learner"
    "\<forall> x. lacksStudy x \<longrightarrow> \<not> canDemonstrate x"
    "receives learner"
  shows "receives learner \<and> \<not> canDemonstrate learner"
  using assms by blast

lemma learning_that_a_secondary_truth_is_revealed_changes_its_obligation:
  fixes revealed recognized ready explicitDuty :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "revealed p"
    "recognized p"
    "\<forall> x. revealed x \<longrightarrow> ready x"
    "\<forall> x. recognized x \<longrightarrow> ready x \<longrightarrow> explicitDuty x"
  shows "explicitDuty p"
  using assms by blast

lemma the_teaching_office_calls_for_more_explicit_knowledge:
  fixes teacher :: "'a \<Rightarrow> bool"
    and entrusted mustKnow :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and a :: "'a"
    and p :: "'c"
  assumes "teacher a"
    "entrusted a p"
    "\<forall> x c. teacher x \<longrightarrow> entrusted x c \<longrightarrow> mustKnow x c"
  shows "mustKnow a p"
  using assms by blast

lemma the_incarnation_is_central_through_its_relation_to_beatitude:
  fixes wayToBeatitude primaryObject publiclyProposed :: "'c \<Rightarrow> bool"
    and incarnation :: "'c"
  assumes "wayToBeatitude incarnation"
    "\<forall> x. wayToBeatitude x \<longrightarrow> primaryObject x"
    "publiclyProposed incarnation"
  shows "primaryObject incarnation \<and> publiclyProposed incarnation"
  using assms by blast

lemma explicit_christological_faith_involves_trinitarian_content:
  fixes explicitChrist confessesSon confessesSpirit trinitarianContent :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "explicitChrist a"
    "\<forall> x. explicitChrist x \<longrightarrow> confessesSon x \<and> confessesSpirit x"
    "\<forall> x. confessesSon x \<longrightarrow> confessesSpirit x \<longrightarrow> trinitarianContent x"
  shows "trinitarianContent a"
  using assms by blast

lemma the_act_of_faith_can_merit_under_the_motion_of_grace:
  fixes freeAssent movedByGrace referredToGod mayMerit :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "freeAssent a \<and> movedByGrace a"
    "referredToGod a"
    "\<forall> x. freeAssent x \<longrightarrow> movedByGrace x \<longrightarrow> referredToGod x \<longrightarrow> mayMerit x"
  shows "mayMerit a"
  using assms by blast

lemma reasons_following_assent_can_manifest_readiness:
  fixes followsBelief manifestsReadiness diminishesThroughReluctance :: "'a \<Rightarrow> bool"
    and reasoning :: "'a"
  assumes "followsBelief reasoning"
    "\<forall> x. followsBelief x \<longrightarrow> manifestsReadiness x"
    "\<forall> x. manifestsReadiness x \<longrightarrow> \<not> diminishesThroughReluctance x"
  shows "\<not> diminishesThroughReluctance reasoning"
  using assms by blast

end
