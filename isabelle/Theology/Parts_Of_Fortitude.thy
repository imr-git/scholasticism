theory Parts_Of_Fortitude
  imports Daring_And_Measure
begin

datatype courageous_mode = Undertake | Endure
datatype courageous_stage = Initial_Stage | Sustained_Stage
datatype courageous_component = Confidence_In_Undertaking | Magnificence_In_Execution |
  Patience_In_Distress | Perseverance_Through_Duration

fun courage_component :: "courageous_mode \<Rightarrow> courageous_stage \<Rightarrow> courageous_component" where
  "courage_component Undertake Initial_Stage = Confidence_In_Undertaking"
| "courage_component Undertake Sustained_Stage = Magnificence_In_Execution"
| "courage_component Endure Initial_Stage = Patience_In_Distress"
| "courage_component Endure Sustained_Stage = Perseverance_Through_Duration"

lemma each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude:
  "(\<forall>p :: courageous_component. \<exists>m s. courage_component m s = p) \<and>
   (\<forall>m s n t. courage_component m s = courage_component n t \<longrightarrow> m = n \<and> s = t)"
proof
  show "\<forall>p :: courageous_component. \<exists>m s. courage_component m s = p"
  proof
    fix p :: courageous_component
    show "\<exists>m s. courage_component m s = p"
    proof (cases p)
      case Confidence_In_Undertaking
      then show ?thesis by (intro exI[where x=Undertake] exI[where x=Initial_Stage]) simp
    next
      case Magnificence_In_Execution
      then show ?thesis by (intro exI[where x=Undertake] exI[where x=Sustained_Stage]) simp
    next
      case Patience_In_Distress
      then show ?thesis by (intro exI[where x=Endure] exI[where x=Initial_Stage]) simp
    next
      case Perseverance_Through_Duration
      then show ?thesis by (intro exI[where x=Endure] exI[where x=Sustained_Stage]) simp
    qed
  qed
  show "\<forall>m s n t. courage_component m s = courage_component n t \<longrightarrow> m = n \<and> s = t"
  proof (intro allI)
    fix m s n t
    show "courage_component m s = courage_component n t \<longrightarrow> m = n \<and> s = t"
      by (cases m; cases s; cases n; cases t; simp)
  qed
qed

lemma the_money_objection_uses_a_principle_of_unique_affiliation:
  fixes concernsMoney alliedToJustice alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "concernsMoney magnificence"
    "\<forall> v. concernsMoney v \<longrightarrow> alliedToJustice v"
    "\<forall> v. alliedToJustice v \<longrightarrow> \<not> alliedToFortitude v"
  shows "\<not> alliedToFortitude magnificence"
  using assms by blast

lemma identifying_confidence_with_distinct_hope_would_exclude_it_on_the_objectors_premises:
  fixes countsAsPart :: "'v \<Rightarrow> bool"
    and confidence hope :: "'v"
  assumes "confidence = hope"
    "\<not> countsAsPart hope"
  shows "\<not> countsAsPart confidence"
  using assms by metis

lemma the_danger_objection_imposes_an_explicit_danger_condition_on_every_part:
  fixes explicitDanger listedPart :: "'v \<Rightarrow> bool"
    and confidence magnificence :: "'v"
  assumes "\<forall> v. listedPart v \<longrightarrow> explicitDanger v"
    "\<not> explicitDanger confidence \<and> \<not> explicitDanger magnificence"
  shows "\<not> listedPart confidence \<and> \<not> listedPart magnificence"
  using assms by blast

lemma identifying_habits_by_endurance_would_identify_patience_and_fortitude:
  fixes enduresDifficulty :: "'v \<Rightarrow> bool"
    and patience fortitude :: "'v"
  assumes "enduresDifficulty patience \<and> enduresDifficulty fortitude"
    "\<forall> v w. enduresDifficulty v \<longrightarrow> enduresDifficulty w \<longrightarrow> v = w"
  shows "patience = fortitude"
  using assms by blast

lemma a_general_condition_would_be_excluded_by_a_strict_part_criterion:
  fixes requiredForEveryVirtue partOfCourage :: "'v \<Rightarrow> bool"
    and perseverance :: "'v"
  assumes "requiredForEveryVirtue perseverance"
    "\<forall> v. requiredForEveryVirtue v \<longrightarrow> \<not> partOfCourage v"
  shows "\<not> partOfCourage perseverance"
  using assms by blast

lemma a_literal_comparison_of_lists_leaves_unmatched_names:
  fixes namedByMacrobius namedByCicero :: "'n \<Rightarrow> bool"
    and security :: "'n"
  assumes "namedByMacrobius security"
    "\<not> namedByCicero security"
  shows "\<not> (\<forall> n. namedByMacrobius n \<longleftrightarrow> namedByCicero n)"
  using assms by blast

lemma aristotles_modes_supply_a_second_challenge_to_an_inventory_by_name:
  fixes aristotelianMode includedInLists :: "'n \<Rightarrow> bool"
    and fearOfDisgrace :: "'n"
  assumes "aristotelianMode fearOfDisgrace"
    "\<not> includedInLists fearOfDisgrace"
  shows "\<exists> n. aristotelianMode n \<and> \<not> includedInLists n"
  using assms by blast

lemma magnificence_adds_the_difficulty_of_scale_to_the_matter_of_liberality:
  fixes concernsMoney worksOnGreatScale alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "concernsMoney magnificence"
    "worksOnGreatScale magnificence"
    "\<forall> v. worksOnGreatScale v \<longrightarrow> alliedToFortitude v"
  shows "\<exists> v. concernsMoney v \<and> alliedToFortitude v"
  using assms by blast

lemma theological_hope_and_confidence_differ_in_immediate_ground:
  fixes immediateGround :: "'v \<Rightarrow> 'g"
    and hope confidence :: "'v"
    and divineHelp ownCapacity :: "'g"
  assumes "immediateGround hope = divineHelp"
    "immediateGround confidence = ownCapacity"
    "divineHelp \<noteq> ownCapacity"
  shows "hope \<noteq> confidence"
  using assms by metis

lemma a_great_undertaking_can_have_danger_from_what_failure_would_cost:
  fixes highCostOfFailure carriesRisk alliedByDifficulty :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "highCostOfFailure work"
    "\<forall> a. highCostOfFailure a \<longrightarrow> carriesRisk a"
    "\<forall> a. carriesRisk a \<longrightarrow> alliedByDifficulty a"
  shows "alliedByDifficulty work"
  using assms by blast

lemma patience_can_extend_to_hardships_outside_mortal_danger:
  fixes requiresPatience mortalDanger :: "'a \<Rightarrow> bool"
    and hardship :: "'a"
  assumes "requiresPatience hardship"
    "\<not> mortalDanger hardship"
  shows "\<not> (\<forall> a. requiresPatience a \<longrightarrow> mortalDanger a)"
  using assms by blast

lemma perseverance_can_name_continuity_generally_and_a_response_to_protracted_difficulty:
  fixes continuesGood overcomesProtractedDifficulty :: "'a \<Rightarrow> bool"
    and simpleAct longTrial :: "'a"
  assumes "continuesGood simpleAct \<and> \<not> overcomesProtractedDifficulty simpleAct"
    "continuesGood longTrial \<and> overcomesProtractedDifficulty longTrial"
  shows "(\<exists> a. continuesGood a \<and> \<not> overcomesProtractedDifficulty a) \<and> (\<exists> a. continuesGood a \<and> overcomesProtractedDifficulty a)"
  using assms by blast

lemma finer_distinctions_may_map_to_the_same_principal_component:
  fixes classifiedAs :: "'n \<Rightarrow> 'c"
    and assurance magnanimity :: "'n"
    and confidence :: "'c"
  assumes "classifiedAs assurance = confidence"
    "classifiedAs magnanimity = confidence"
    "assurance \<noteq> magnanimity"
  shows "\<not> (\<forall> n m. classifiedAs n = classifiedAs m \<longrightarrow> n = m)"
  using assms by metis

lemma behavior_like_courage_can_arise_from_a_different_motive:
  fixes looksCourageous rightMotive trueCourage :: "'a \<Rightarrow> bool"
    and imitation :: "'a"
  assumes "looksCourageous imitation"
    "\<not> rightMotive imitation"
    "\<forall> a. trueCourage a \<longrightarrow> rightMotive a"
  shows "\<exists> a. looksCourageous a \<and> \<not> trueCourage a"
  using assms by blast

end
