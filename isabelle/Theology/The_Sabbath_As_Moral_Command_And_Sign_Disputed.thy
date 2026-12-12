theory The_Sabbath_As_Moral_Command_And_Sign_Disputed
  imports The_Debts_Of_The_Decalogue_And_The_Order_Of_The_First_Table_Disputed
begin

lemma the_objection_to_sabbath_observance_treats_its_ceremonial_determination_as_exhausting_the_literal_sense:
  fixes ceremonialAspect hasMoralContent :: "'c \<Rightarrow> bool"
    and sabbath :: "'c"
  assumes "ceremonialAspect sabbath"
    "\<forall> c. ceremonialAspect c \<longrightarrow> \<not> hasMoralContent c"
  shows "\<not> hasMoralContent sabbath"
  using assms by blast

lemma the_argument_from_other_sacred_days_and_objects_requires_a_uniform_rule_for_every_ceremonial_sign:
  fixes sign inDecalogue :: "'c \<Rightarrow> bool"
    and sabbath other :: "'c"
  assumes "sign sabbath \<and> sign other"
    "\<not> inDecalogue other"
    "\<forall> a b. sign a \<longrightarrow> sign b \<longrightarrow> inDecalogue a \<longrightarrow> inDecalogue b"
  shows "\<not> inDecalogue sabbath"
  using assms by blast

lemma permitted_sabbath_work_challenges_the_objection_only_to_an_unqualified_prohibition_of_bodily_activity:
  fixes bodilyWork transgresses :: "'a \<Rightarrow> bool"
    and templeService :: "'a"
  assumes "bodilyWork templeService"
    "\<not> transgresses templeService"
  shows "\<not> (\<forall> a. bodilyWork a \<longrightarrow> transgresses a)"
  using assms by blast

lemma a_difference_in_the_applicable_day_and_its_observance_requires_distinguishing_what_the_command_preserves:
  fixes permittedThen permittedLater :: "'a \<Rightarrow> bool"
    and exampleAct :: "'a"
  assumes "permittedLater exampleAct"
    "\<not> permittedThen exampleAct"
  shows "\<not> (\<forall> a. permittedLater a \<longleftrightarrow> permittedThen a)"
  using assms by blast

lemma the_scriptural_sign_of_the_seventh_day_leads_to_worship_through_the_time_set_apart:
  fixes recallsRest setApart permitsWorship :: "'d \<Rightarrow> bool"
    and seventh :: "'d"
  assumes "recallsRest seventh"
    "setApart seventh"
    "\<forall> d. setApart d \<longrightarrow> permitsWorship d"
  shows "recallsRest seventh \<and> permitsWorship seventh"
  by (rule the_sabbath_signifies_divine_rest_through_a_time_set_apart[where setApart=setApart]) (use assms in auto)+

lemma the_sabbath_sign_can_ground_readings_of_christs_rest_and_the_final_rest_of_the_blessed:
  fixes literal :: "'w \<Rightarrow> 't \<Rightarrow> bool"
    and figures :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and words :: "'w"
    and event christRest blessedRest :: "'t"
  assumes "literal words event"
    "\<forall> x. literal words x \<longrightarrow> x = event"
    "figures event christRest"
    "figures event blessedRest"
    "christRest \<noteq> blessedRest"
  shows "\<exists> a b. a \<noteq> b \<and> spiritual_sense literal figures words a \<and> spiritual_sense literal figures words b"

proof -
  have unique: "\<And>x. literal words x \<Longrightarrow> x = event" using assms(2) by blast
  from two_spiritual_readings_can_share_one_literal_event[where literal_reading=literal and w=words and event=event and figures=figures and p=christRest and q=blessedRest, OF assms(1) unique assms(3) assms(4) assms(5)]
  show ?thesis by (rule conjunct2)
qed

lemma creation_as_a_common_benefit_gives_a_distinct_reason_for_selecting_its_sign_among_the_general_precepts:
  fixes signOfCommonBenefit fittingForGeneralPrecept :: "'s \<Rightarrow> bool"
    and sabbath :: "'s"
  assumes "signOfCommonBenefit sabbath"
    "\<forall> s. signOfCommonBenefit s \<longrightarrow> fittingForGeneralPrecept s"
  shows "fittingForGeneralPrecept sabbath"
  using assms by blast

lemma work_that_directly_constitutes_divine_service_is_consistent_with_the_end_of_sabbath_rest:
  fixes servesWorship bodilyWork contraryToSabbathEnd :: "'a \<Rightarrow> bool"
    and sacredService :: "'a"
  assumes "servesWorship sacredService"
    "bodilyWork sacredService"
    "\<forall> a. servesWorship a \<longrightarrow> \<not> contraryToSabbathEnd a"
  shows "\<exists> a. bodilyWork a \<and> \<not> contraryToSabbathEnd a"
  using assms by blast

lemma a_continuing_obligation_to_set_aside_time_is_compatible_with_different_particular_days_and_practices:
  fixes setApart :: "'d \<Rightarrow> bool"
    and permits :: "'d \<Rightarrow> 'a \<Rightarrow> bool"
    and sabbath sunday :: "'d"
    and preparation :: "'a"
  assumes "setApart sabbath \<and> setApart sunday"
    "permits sunday preparation"
    "\<not> permits sabbath preparation"
  shows "(setApart sabbath \<and> setApart sunday) \<and> \<not> (\<forall> a. permits sunday a \<longleftrightarrow> permits sabbath a)"
  using assms by blast

end
