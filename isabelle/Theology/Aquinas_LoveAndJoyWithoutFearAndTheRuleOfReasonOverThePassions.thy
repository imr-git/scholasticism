theory Aquinas_LoveAndJoyWithoutFearAndTheRuleOfReasonOverThePassions
  imports Aquinas_CreationConfirmationAndTheGiftByWhichTheFirstHumanStood
begin

lemma an_inference_from_conflict_with_reason_to_the_absence_of_every_passion_requires_all_passions_to_conflict:
  fixes affection :: "'motion"
    and passion rational contrary :: "'motion \<Rightarrow> bool"
  assumes "passion affection \<and> rational affection"
    "\<forall> m. rational m \<longrightarrow> \<not> contrary m"
  shows "(passion affection \<and> \<not> contrary affection) \<and> \<not> (\<forall> m. passion m \<longrightarrow> contrary m)"
  using assms by blast

lemma the_bodys_exemption_from_damaging_change_does_not_exclude_an_ordered_affection_in_the_soul:
  fixes innocent :: "'state"
    and bodilyDamage affection disruptsReason :: "'state \<Rightarrow> bool"
  assumes "\<not> bodilyDamage innocent"
    "affection innocent \<and> \<not> disruptsReason innocent"
  shows "(\<not> bodilyDamage innocent \<and> affection innocent) \<and> \<not> (\<forall> s. affection s \<longrightarrow> disruptsReason s)"
  using assms by blast

lemma the_temperate_persons_measured_desire_is_a_case_in_which_virtue_and_an_affective_motion_coexist:
  fixes temperate :: "'person"
    and virtuous desiresProperly hasDesire :: "'person \<Rightarrow> bool"
  assumes "virtuous temperate \<and> desiresProperly temperate"
    "\<forall> p. desiresProperly p \<longrightarrow> hasDesire p"
  shows "(virtuous temperate \<and> hasDesire temperate) \<and> \<not> (\<forall> p. virtuous p \<longrightarrow> \<not> hasDesire p)"
  using assms by blast

lemma the_love_and_joy_augustine_assigns_to_paradise_supply_positive_witnesses_for_affection_in_the_absence_of_fear:
  fixes garden :: "'state"
    and lovesGod mutualLove joy fear hasPassion :: "'state \<Rightarrow> bool"
  assumes "lovesGod garden \<and> mutualLove garden \<and> joy garden \<and> \<not> fear garden"
    "\<forall> s. joy s \<longrightarrow> hasPassion s"
  shows "(lovesGod garden \<and> mutualLove garden \<and> hasPassion garden) \<and> \<not> (\<forall> s. hasPassion s \<longrightarrow> fear s)"
  using assms by blast

lemma the_temporal_objects_of_joy_sorrow_fear_and_hope_distinguish_affection_in_paradise_from_distressed_desire:
  fixes garden :: "'state"
    and presentGood presentEvil pendingEvil dueFuture joy distress fear hope :: "'state \<Rightarrow> bool"
  assumes "presentGood garden \<and> dueFuture garden"
    "\<not> presentEvil garden \<and> \<not> pendingEvil garden"
    "\<forall> s. presentGood s \<longrightarrow> joy s"
    "\<forall> s. distress s \<longrightarrow> presentEvil s"
    "\<forall> s. fear s \<longrightarrow> pendingEvil s"
    "\<forall> s. dueFuture s \<longrightarrow> hope s"
  shows "(joy garden \<and> hope garden) \<and> (\<not> distress garden \<and> \<not> fear garden)"
  using innocence_allows_joy_and_excludes_distress[where state=garden and presentGood=presentGood and presentEvil=presentEvil and joy=joy and distress=distress] assms by blast

lemma the_order_of_an_affection_to_a_preceding_judgment_is_independent_of_which_good_is_its_object:
  fixes ordered hasty :: "'motion"
    and good :: "'good"
    and object :: "'motion \<Rightarrow> 'good"
    and follows anticipates :: "'motion \<Rightarrow> bool"
  assumes "object ordered = good \<and> object hasty = good"
    "follows ordered \<and> anticipates hasty"
    "\<forall> m. follows m \<longrightarrow> \<not> anticipates m"
  shows "(object ordered = object hasty \<and> ordered \<noteq> hasty) \<and> \<not> (\<forall> x y. object x = object y \<longrightarrow> (follows x \<longleftrightarrow> follows y))"
  using assms by metis

lemma exclusion_of_the_passions_that_rebel_against_reason_is_compatible_with_an_actual_affection_that_follows_reason:
  fixes desire :: "'motion"
    and passion present opposed :: "'motion \<Rightarrow> bool"
  assumes "present desire \<and> passion desire"
    "\<forall> m. present m \<longrightarrow> \<not> opposed m"
  shows "(\<exists> m. present m \<and> passion m) \<and> \<not> (\<exists> m. present m \<and> opposed m) \<and> \<not> (\<forall> m. passion m \<longrightarrow> opposed m)"
  using assms by blast

lemma the_analogy_between_immunity_of_body_and_soul_in_paradise_matches_what_each_would_lose:
  fixes soundBody orderedSoul :: "'motion"
    and occurs bodily mental destroysIntegrity impedesReason :: "'motion \<Rightarrow> bool"
  assumes "(occurs soundBody \<and> bodily soundBody) \<and> (occurs orderedSoul \<and> mental orderedSoul)"
    "(\<forall> m. occurs m \<longrightarrow> bodily m \<longrightarrow> \<not> destroysIntegrity m) \<and> (\<forall> m. occurs m \<longrightarrow> mental m \<longrightarrow> \<not> impedesReason m)"
  shows "(\<not> destroysIntegrity soundBody \<and> \<not> impedesReason orderedSoul) \<and> (\<exists> m. occurs m \<and> mental m)"
  using assms by blast

lemma a_rule_for_the_object_and_manner_of_desiring_can_be_obeyed_in_an_actual_desire:
  fixes desire :: "'act"
    and occurs properObject properManner measured :: "'act \<Rightarrow> bool"
  assumes "occurs desire \<and> properObject desire \<and> properManner desire"
    "\<forall> a. measured a \<longleftrightarrow> properObject a \<and> properManner a"
  shows "(occurs desire \<and> measured desire) \<and> (\<forall> a. \<not> properManner a \<longrightarrow> \<not> measured a)"
  using assms by blast

end
