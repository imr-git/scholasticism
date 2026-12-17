theory Devotion_As_Readiness_And_Reciprocal_Nourishment_Disputed
  imports Bodily_Signs_And_Dedication_To_Divine_Service_Disputed Moral_Sin_Subject Religion_And_Devotion
begin

lemma the_chronicles_objection_treats_the_devout_mode_of_an_offering_as_exhausting_what_devotion_is:
  fixes merelyAMode distinctAct :: "'d \<Rightarrow> bool"
    and devotion :: "'d"
  assumes "merelyAMode devotion"
    "\<forall> d. merelyAMode d \<longrightarrow> \<not> distinctAct d"
  shows "\<not> distinctAct devotion"
  using assms by blast

lemma devout_meditation_and_kneeling_have_different_immediate_kinds:
  fixes devoutly :: "'a \<Rightarrow> bool"
    and immediateKind :: "'a \<Rightarrow> 'k"
    and meditation kneeling :: "'a"
  assumes "devoutly meditation"
    "devoutly kneeling"
    "immediateKind meditation \<noteq> immediateKind kneeling"
  shows "\<not> (\<forall> a b. devoutly a \<longrightarrow> devoutly b \<longrightarrow> immediateKind a = immediateKind b)"
  using assms by blast

lemma the_objection_by_division_must_exclude_devotion_from_both_cognition_and_appetite:
  fixes specialAct cognitive appetitive :: "'a \<Rightarrow> bool"
    and devotion :: "'a"
  assumes "\<forall> a. specialAct a \<longrightarrow> cognitive a \<or> appetitive a"
    "\<not> cognitive devotion"
    "\<not> appetitive devotion"
  shows "\<not> specialAct devotion"
  using assms by blast

lemma the_contrary_reasons_from_a_special_ground_of_merit_to_a_corresponding_act:
  fixes properMerit :: "'d \<Rightarrow> bool"
    and grounds :: "'a \<Rightarrow> 'd \<Rightarrow> bool"
    and devotion :: "'d"
  assumes "properMerit devotion"
    "\<forall> d. properMerit d \<longrightarrow> (\<exists> a. grounds a d)"
  shows "\<exists> a. grounds a devotion"
  using assms by blast

lemma a_power_distinct_from_will_can_participate_in_the_mode_imparted_by_the_wills_command:
  fixes commanded sharesVoluntaryMode :: "'p \<Rightarrow> bool"
    and faculty will :: "'p"
  assumes "faculty \<noteq> will"
    "commanded faculty"
    "\<forall> p. commanded p \<longrightarrow> sharesVoluntaryMode p"
  shows "\<exists> p. p \<noteq> will \<and> sharesVoluntaryMode p"
  using assms by (rule command_extends_voluntariness_to_other_powers)

lemma one_movement_of_will_can_account_for_devout_acts_of_two_different_kinds:
  fixes moves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and kindOf :: "'a \<Rightarrow> 'k"
    and readiness meditation kneeling :: "'a"
  assumes "moves readiness meditation"
    "moves readiness kneeling"
    "kindOf meditation \<noteq> kindOf kneeling"
  shows "\<exists> a b. moves readiness a \<and> moves readiness b \<and> kindOf a \<noteq> kindOf b"
  using assms by blast

lemma a_ready_will_to_serve_already_supplies_the_appetitive_act_sought_in_the_division:
  fixes readyForService actOfWill alreadyExecuted :: "'a \<Rightarrow> bool"
    and offering :: "'a"
  assumes "readyForService offering"
    "\<forall> a. readyForService a \<longrightarrow> actOfWill a"
    "\<not> alreadyExecuted offering"
  shows "actOfWill offering \<and> \<not> alreadyExecuted offering"
  using assms by (rule readiness_to_serve_is_an_act_of_will_before_external_performance)

lemma dionysiuss_account_of_love_explains_self_giving_but_does_not_yet_specify_the_service_offered:
  fixes givesSelfToGod immediatelyOfCharity :: "'a \<Rightarrow> bool"
    and devotion :: "'a"
  assumes "givesSelfToGod devotion"
    "\<forall> a. givesSelfToGod a \<longrightarrow> immediatelyOfCharity a"
  shows "immediatelyOfCharity devotion"
  using assms by blast

lemma the_fire_and_fuel_objection_needs_both_claims_of_priority_to_use_one_strict_order:
  fixes precedes :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and devotion charity :: "'d"
  assumes "precedes devotion charity"
    "\<forall> d e. precedes d e \<longrightarrow> \<not> precedes e d"
  shows "\<not> precedes charity devotion"
  using assms by blast

lemma the_civic_use_of_the_word_devotion_has_a_temporal_recipient:
  fixes calledDevotionToward :: "'p \<Rightarrow> bool"
    and ruler god :: "'p"
  assumes "calledDevotionToward ruler"
    "ruler \<noteq> god"
  shows "\<exists> p. calledDevotionToward p \<and> p \<noteq> god"
  using assms by blast

lemma the_contrary_connects_devotion_with_a_vow_by_reference_to_the_dedication_of_oneself:
  fixes belongsTo :: "'a \<Rightarrow> 'v"
    and devotion vow :: "'a"
    and religion :: "'v"
  assumes "belongsTo vow = religion"
    "belongsTo devotion = belongsTo vow"
  shows "belongsTo devotion = religion"
  using assms by metis

lemma dedication_to_a_work_of_worship_and_spiritual_union_specify_different_immediate_relations:
  fixes immediatelyElicits isPrincipleOf :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and charity religion :: "'v"
    and unionWithGod readinessForWorship :: "'a"
  assumes "immediatelyElicits charity unionWithGod"
    "immediatelyElicits religion readinessForWorship"
    "isPrincipleOf charity readinessForWorship"
  shows "(\<exists> a. immediatelyElicits charity a) \<and> (\<exists> a. immediatelyElicits religion a \<and> isPrincipleOf charity a)"
  using assms by blast

lemma initial_love_can_precede_service_and_its_exercise_can_precede_the_growth_of_love:
  "\<exists>initialLove exerciseOfService strengthenedLove :: nat.
     initialLove < exerciseOfService \<and> exerciseOfService < strengthenedLove \<and>
     \<not> strengthenedLove < initialLove"
  by (rule exI[of _ 0], rule exI[of _ 1], rule exI[of _ 2], simp)

lemma devotion_to_a_saint_as_minister_and_allegiance_to_a_ruler_have_distinct_termini:
  fixes finalRecipient :: "'a \<Rightarrow> 'p"
    and reverenceToSaint civilAllegiance :: "'a"
    and god ruler :: "'p"
  assumes "finalRecipient reverenceToSaint = god"
    "finalRecipient civilAllegiance = ruler"
    "god \<noteq> ruler"
  shows "finalRecipient reverenceToSaint \<noteq> finalRecipient civilAllegiance"
  using assms by metis

end
