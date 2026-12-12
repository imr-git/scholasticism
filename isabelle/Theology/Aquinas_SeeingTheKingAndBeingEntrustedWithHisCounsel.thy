theory Aquinas_SeeingTheKingAndBeingEntrustedWithHisCounsel
  imports Aquinas_TheExtentOfACommissionAndTheRankOfItsMessenger
begin

lemma passing_from_rest_to_a_new_place_of_service_does_not_take_the_envoy_out_of_the_presence_of_an_uncircumscribed_god:
  fixes sent resting :: "'occasion"
    and whereAt :: "'occasion \<Rightarrow> 'place"
    and present :: "'place \<Rightarrow> bool"
    and working beholds :: "'occasion \<Rightarrow> bool"
  assumes "whereAt sent \<noteq> whereAt resting"
    "working sent"
    "\<not> working resting"
    "\<forall> p. present p"
    "\<forall> t. present (whereAt t) \<longrightarrow> beholds t"
  shows "(whereAt sent \<noteq> whereAt resting \<and> present (whereAt sent) \<and> present (whereAt resting)) \<and> (beholds sent \<and> beholds resting) \<and> \<not> (\<forall> t. working t \<longrightarrow> \<not> beholds t)"
  using a_messenger_with_a_determinate_location_can_remain_in_the_presence_of_the_uncircumscribed_one_at_each_place_of_service[where sent=sent and resting=resting and whereAt=whereAt and hereThere=present and doesWork=working and beholds=beholds, OF assms] assms(1) by blast

lemma raphaels_own_announcement_links_his_commission_to_heal_with_his_membership_among_the_seven_who_stand_before_god:
  fixes raphael :: "'agent"
    and sent heals serves amongSeven stands :: "'agent \<Rightarrow> bool"
  assumes "sent raphael \<and> heals raphael"
    "amongSeven raphael"
    "\<forall> x. amongSeven x \<longrightarrow> stands x"
    "\<forall> x. sent x \<longrightarrow> heals x \<longrightarrow> serves x"
  shows "(sent raphael \<and> serves raphael \<and> stands raphael) \<and> \<not> (\<forall> x. sent x \<longrightarrow> \<not> stands x) \<and> \<not> (\<forall> x. serves x \<longrightarrow> \<not> stands x)"
  using assms by blast

lemma bringing_tobits_prayer_before_god_links_raphaels_earthly_ministry_with_the_sevens_heavenly_office:
  fixes raphael :: "'agent"
    and petition :: "'prayer"
    and ofSeven enters :: "'agent \<Rightarrow> bool"
    and presents :: "'agent \<Rightarrow> 'prayer \<Rightarrow> bool"
  assumes "ofSeven raphael \<and> presents raphael petition"
    "\<forall> x. ofSeven x \<longrightarrow> enters x"
  shows "(enters raphael \<and> presents raphael petition) \<and> (\<exists> x p. ofSeven x \<and> enters x \<and> presents x p)"
  using assms by blast

lemma the_presence_of_satan_among_the_sons_of_god_does_not_entail_his_membership_among_the_blessed_attendants:
  fixes satan :: "'agent"
    and atGathering attends blessed :: "'agent \<Rightarrow> bool"
  assumes "atGathering satan"
    "\<not> blessed satan"
    "\<forall> x. attends x \<longrightarrow> blessed x"
  shows "(atGathering satan \<and> \<not> attends satan) \<and> \<not> (\<forall> x. atGathering x \<longrightarrow> attends x)"
  using assms by blast

lemma if_attendance_excluded_every_receiver_of_a_higher_angels_light_only_the_supreme_angel_could_attend:
  fixes summit first second :: "'agent"
    and learnsFrom :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and attends :: "'agent \<Rightarrow> bool"
  assumes "\<forall> x. x \<noteq> summit \<longrightarrow> (\<exists> y. learnsFrom x y)"
    "attends first \<and> attends second"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. learnsFrom x y \<longrightarrow> \<not> attends x)"
  using assms by metis

lemma gregorys_definition_of_the_court_attendant_excludes_external_announcements_without_excluding_a_messengers_contemplation:
  fixes herald :: "'agent"
    and announces attends beholds :: "'agent \<Rightarrow> bool"
  assumes "announces herald"
    "\<forall> x. attends x \<longrightarrow> \<not> announces x"
    "\<forall> x. announces x \<longrightarrow> beholds x"
  shows "(beholds herald \<and> \<not> attends herald) \<and> \<not> (\<forall> x. beholds x \<longrightarrow> attends x)"
  using assms by blast

lemma the_messengers_immediate_vision_of_god_and_his_learning_of_a_particular_secret_through_another_have_different_objects:
  fixes messenger superior :: "'agent"
    and secret :: "'truth"
    and sent sees directlyReceives firstRank :: "'agent \<Rightarrow> bool"
    and conveys :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "sent messenger"
    "\<forall> x. sent x \<longrightarrow> sees x"
    "\<not> firstRank messenger"
    "\<forall> x. directlyReceives x \<longrightarrow> firstRank x"
    "conveys superior messenger secret"
  shows "(sees messenger \<and> \<not> directlyReceives messenger) \<and> conveys superior messenger secret \<and> \<not> (\<forall> x. sees x \<longrightarrow> directlyReceives x)"
  using the_messengers_continuing_vision_is_compatible_with_external_service[where messenger=messenger and sent=sent and seesGod=sees and directlyReceivesSecrets=directlyReceives and ofFirstHierarchy=firstRank, OF assms(1-4)] assms(5) by blast

lemma a_rule_restricted_to_revelations_about_ministries_leaves_open_the_ground_for_extending_it_to_other_divine_mysteries:
  fixes command further :: "'truth"
    and ministry mystery :: "'truth \<Rightarrow> bool"
  assumes "ministry command \<and> mystery command"
    "mystery further \<and> \<not> ministry further"
  shows "(\<exists> known. (\<forall> t. ministry t \<longrightarrow> known t) \<and> known command \<and> \<not> known further) \<and> \<not> (\<forall> t. mystery t \<longrightarrow> ministry t)"
  using assms by blast

lemma the_two_objections_establish_assistance_as_continuing_vision_without_determining_the_mode_of_receiving_commands:
  fixes raphael courtier :: "'agent"
    and sent amongSeven sees directlyReceives :: "'agent \<Rightarrow> bool"
  assumes "sent raphael"
    "amongSeven raphael"
    "\<forall> x. sent x \<longrightarrow> sees x"
    "\<forall> x. amongSeven x \<longrightarrow> sees x"
    "amongSeven courtier"
    "directlyReceives courtier \<and> \<not> directlyReceives raphael"
  shows "(sent raphael \<and> amongSeven raphael \<and> sees raphael) \<and> (sees courtier \<and> directlyReceives courtier) \<and> \<not> (\<forall> x. sees x \<longrightarrow> directlyReceives x)"
  using assms by auto

lemma gods_seeing_satan_and_satans_seeing_god_are_different_relations_even_when_satan_is_present_among_the_angels:
  fixes god satan :: "'agent"
    and sees :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and among blessed angelic :: "'agent \<Rightarrow> bool"
  assumes "among satan \<and> angelic satan"
    "sees god satan"
    "\<not> blessed satan"
    "\<forall> x. sees x god \<longrightarrow> blessed x"
  shows "(among satan \<and> angelic satan \<and> sees god satan \<and> \<not> sees satan god) \<and> \<not> (\<forall> p q. sees p q \<longrightarrow> sees q p)"
  using assms by blast

lemma two_attendants_can_receive_something_immediately_while_only_one_receives_a_further_secret_in_that_way:
  fixes higher lower :: "'agent"
    and common further :: "'truth"
    and direct taught :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "direct higher common \<and> direct lower common"
    "direct higher further \<and> \<not> direct lower further"
    "taught lower further"
  shows "(\<exists> s. direct higher s \<and> direct lower s) \<and> (taught lower further \<and> \<not> direct lower further) \<and> \<not> (\<forall> t. direct higher t \<longleftrightarrow> direct lower t) \<and> common \<noteq> further"
  using assms by metis

end
