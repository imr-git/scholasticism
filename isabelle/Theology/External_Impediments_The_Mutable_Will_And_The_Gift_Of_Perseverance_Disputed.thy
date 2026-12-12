theory External_Impediments_The_Mutable_Will_And_The_Gift_Of_Perseverance_Disputed
  imports The_Habit_The_Finished_Work_And_The_Difficulty_Of_Continuing_Disputed
begin

lemma a_connection_with_patience_through_sorrow_excludes_perseverance_only_if_affiliations_are_exclusive:
  fixes relatedTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and constancy patience perseverance :: "'v"
  assumes "relatedTo constancy patience"
    "patience \<noteq> perseverance"
    "\<forall> v a b. relatedTo v a \<longrightarrow> relatedTo v b \<longrightarrow> a = b"
  shows "\<not> relatedTo constancy perseverance"
  using assms by blast

lemma limiting_constancy_to_great_external_works_would_exclude_a_long_but_modest_work_only_under_an_absolute_scale:
  fixes modest difficultToContinue :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "modest task"
    "difficultToContinue task"
  shows "\<not> (\<forall> a. modest a \<longrightarrow> \<not> difficultToContinue a)"
  using assms by blast

lemma macrobiuss_distinct_names_rule_out_affiliation_only_if_related_virtues_must_be_identical:
  fixes affiliated :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and constancy perseverance :: "'v"
  assumes "constancy \<noteq> perseverance"
    "\<forall> a b. affiliated a b \<longrightarrow> a = b"
  shows "\<not> affiliated constancy perseverance"
  using assms by blast

lemma andronicuss_description_of_remaining_in_good_supplies_the_common_end_of_constancy_and_perseverance:
  fixes directedTo :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and constancy perseverance :: "'v"
    and steadfastGood :: "'e"
  assumes "directedTo constancy steadfastGood"
    "directedTo perseverance steadfastGood"
  shows "\<exists> e. directedTo constancy e \<and> directedTo perseverance e"
  using assms by blast

lemma constancy_can_agree_with_patience_in_its_difficulty_and_with_perseverance_in_its_end:
  fixes sameEnd sharesDifficulty closerTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and constancy patience perseverance :: "'v"
  assumes "sameEnd constancy perseverance"
    "sharesDifficulty constancy patience"
    "\<forall> v a b. sameEnd v a \<longrightarrow> sharesDifficulty v b \<longrightarrow> closerTo v a"
  shows "closerTo constancy perseverance \<and> sharesDifficulty constancy patience"
  using assms by blast

lemma two_works_of_the_same_modest_kind_can_differ_by_the_difficulty_that_arises_from_long_continuance:
  fixes kind :: "'a \<Rightarrow> 'k"
    and prolonged :: "'a \<Rightarrow> bool"
    and brief extended :: "'a"
  assumes "kind brief = kind extended"
    "\<not> prolonged brief"
    "prolonged extended"
  shows "\<not> (\<forall> x y. kind x = kind y \<longrightarrow> (prolonged x \<longleftrightarrow> prolonged y))"
  by (rule duration_can_add_a_difficulty_beyond_the_kind_of_act[where kind=kind and prolonged=prolonged and brief=brief and extended=extended]) (use assms in auto)+

lemma duration_can_hinder_perseverance_in_the_absence_of_any_external_interruption:
  fixes difficultByDuration externallyOpposed :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "difficultByDuration work"
    "\<not> externallyOpposed work"
  shows "\<not> (\<forall> a. difficultByDuration a \<longrightarrow> externallyOpposed a)"
  by (rule constancy_and_perseverance_can_differ_in_the_source_of_the_hindrance[where work=work and difficultByDuration=difficultByDuration and externallyOpposed=externallyOpposed]) (use assms in auto)+

lemma a_habitual_inclination_operating_in_the_manner_of_nature_does_not_by_itself_fix_every_future_free_choice:
  fixes choosesToContinue securedByChoiceAlone canStillTurn :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "choosesToContinue person"
    "canStillTurn person"
    "\<forall> p. securedByChoiceAlone p \<longrightarrow> \<not> canStillTurn p"
  shows "\<exists> p. choosesToContinue p \<and> \<not> securedByChoiceAlone p"
  by (rule choosing_to_continue_does_not_secure_the_whole_future_execution[where person=person and choosesToContinue=choosesToContinue and securedByChoiceAlone=securedByChoiceAlone and canStillTurn=canStillTurn]) (use assms in auto)+

lemma the_comparison_of_christ_and_adam_in_romans_requires_distinguishing_the_ability_to_continue_from_actual_continuance:
  fixes ableToContinue actuallyContinues :: "'p \<Rightarrow> bool"
    and Adam :: "'p"
  assumes "ableToContinue Adam"
    "\<not> actuallyContinues Adam"
  shows "\<not> (\<forall> p. ableToContinue p \<longrightarrow> actuallyContinues p)"
  using assms by blast

lemma persistent_difficulty_in_an_evil_purpose_does_not_determine_the_assistance_required_to_remain_in_a_good_one:
  fixes noFurtherAid :: "'a \<Rightarrow> bool"
    and atLeastAsDifficult :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and wicked good :: "'a"
  assumes "atLeastAsDifficult wicked good"
    "noFurtherAid wicked"
    "\<forall> a b. atLeastAsDifficult a b \<longrightarrow> noFurtherAid a \<longrightarrow> noFurtherAid b"
  shows "noFurtherAid good"
  using assms by blast

lemma augustines_gift_of_final_perseverance_is_distinguished_from_the_grace_already_possessed_in_the_present:
  fixes hasGrace continuesToEnd finalPerseverance :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasGrace person"
    "\<not> continuesToEnd person"
    "\<forall> p. finalPerseverance p \<longrightarrow> continuesToEnd p"
  shows "\<not> (\<forall> p. hasGrace p \<longrightarrow> finalPerseverance p)"
  by (rule present_grace_is_distinct_from_final_perseverance[where person=person and grace=hasGrace and continuesToEnd=continuesToEnd and perseverance=finalPerseverance]) (use assms in auto)+

lemma a_habit_inclining_a_person_to_continue_need_not_be_exercised_at_every_later_time:
  fixes hasHabit :: "'p \<Rightarrow> bool"
    and exercises :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and later :: "'t"
  assumes "hasHabit person"
    "\<not> exercises person later"
  shows "\<not> (\<forall> p. hasHabit p \<longrightarrow> (\<forall> t. exercises p t))"
  using assms by blast

lemma adams_given_ability_and_the_final_perseverance_given_to_the_predestined_are_distinct_augustinian_claims:
  fixes able continues :: "'p \<Rightarrow> bool"
    and Adam persevering :: "'p"
  assumes "able Adam \<and> \<not> continues Adam"
    "able persevering \<and> continues persevering"
  shows "(\<exists> p. able p \<and> \<not> continues p) \<and> (\<exists> p. able p \<and> continues p) \<and> Adam \<noteq> persevering"
  using assms by blast

lemma the_need_for_renewal_in_rising_from_wrong_makes_persistence_in_wrong_an_inadequate_analogy_for_persistence_in_good:
  fixes rises lightRestored turnsToGod habitualGift divineMotion :: "'p \<Rightarrow> bool"
    and restored :: "'p"
  assumes "rises restored"
    "\<forall> p. rises p \<longrightarrow> lightRestored p \<and> turnsToGod p"
    "\<forall> p. lightRestored p \<longrightarrow> habitualGift p"
    "\<forall> p. turnsToGod p \<longrightarrow> divineMotion p"
  shows "habitualGift restored \<and> divineMotion restored"
  by (rule recovery_from_sin_requires_both_renewal_and_motion[where a=restored and rises=rises and lightRestored=lightRestored and turnsToGod=turnsToGod and habitualGift=habitualGift and divineMotion=divineMotion]) (use assms in auto)+

end
