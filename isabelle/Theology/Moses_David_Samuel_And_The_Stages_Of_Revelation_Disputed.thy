theory Moses_David_Samuel_And_The_Stages_Of_Revelation_Disputed
  imports Hope_And_The_State_Of_Its_Bearer_Disputed Questions_Coincidences_And_Limits_Of_Inference_Disputed The_Psalter_Gloss_And_The_Order_Of_Prophetic_Knowledge_Disputed
begin

lemma a_reading_of_david_as_preeminent_in_speaking_of_christ_can_coexist_with_mosess_general_preeminence:
  fixes surpasses :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
    and leads :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and moses david :: "'p"
    and incarnation :: "'r"
  assumes "surpasses david moses incarnation"
    "leads moses david"
  shows "\<exists> p q. leads p q \<and> (\<exists> r. surpasses q p r)"
  by (rule preeminence_overall_does_not_require_supremacy_in_every_particular[where excelsIn=surpasses and leadsOverall=leads and moses=moses and other=david and respect=incarnation, OF assms])

lemma greater_magnitude_of_a_particular_sign_and_wider_public_attestation_can_favor_different_witnesses:
  fixes magnitude publicScope :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one moses :: "'p"
  assumes "magnitude one moses"
    "publicScope moses one"
    "\<forall> x y. publicScope x y \<longrightarrow> \<not> publicScope y x"
  shows "\<not> (\<forall> x y. magnitude x y \<longleftrightarrow> publicScope x y)"
  using assms by blast

lemma an_old_testament_comparison_can_remain_true_while_john_belongs_to_a_different_range:
  fixes inOld subordinateToMoses moreOpen :: "'p \<Rightarrow> bool"
    and john :: "'p"
  assumes "\<forall> p. inOld p \<longrightarrow> subordinateToMoses p"
    "\<not> inOld john \<and> moreOpen john"
    "\<forall> p. moreOpen p \<longrightarrow> \<not> subordinateToMoses p"
  shows "(\<forall> p. inOld p \<longrightarrow> subordinateToMoses p) \<and> \<not> (\<forall> p. subordinateToMoses p)"
  using assms by blast

lemma deuteronomys_testimony_about_moses_can_refer_to_how_the_people_encountered_the_promulgation_of_the_law:
  fixes gave recalled :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
    and binding :: "'l \<Rightarrow> bool"
    and moses follower :: "'p"
    and law :: "'l"
  assumes "gave moses law"
    "recalled follower law"
    "\<forall> p l. recalled p l \<longrightarrow> binding l"
  shows "\<exists> l. gave moses l \<and> recalled follower l \<and> binding l"
  using assms by blast

lemma a_difference_in_knowledge_of_the_incarnation_can_persist_despite_common_intellectual_illumination:
  fixes advantage :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
    and leads :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and moses david :: "'p"
    and mystery :: "'r"
  assumes "advantage david moses mystery"
    "leads moses david"
  shows "\<exists> p q. leads p q \<and> (\<exists> r. advantage q p r)"
  by (rule a_reading_of_david_as_preeminent_in_speaking_of_christ_can_coexist_with_mosess_general_preeminence[where surpasses=advantage and leads=leads and moses=moses and david=david and incarnation=mystery, OF assms])

lemma a_signs_substance_and_its_manner_of_public_witness_do_not_supply_an_identical_ranking:
  fixes extent publicReach :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and other moses :: "'p"
  assumes "extent other moses"
    "publicReach moses other"
    "\<forall> x y. publicReach x y \<longrightarrow> \<not> publicReach y x"
  shows "\<not> (\<forall> x y. extent x y \<longleftrightarrow> publicReach x y)"
  by (rule greater_magnitude_of_a_particular_sign_and_wider_public_attestation_can_favor_different_witnesses[where magnitude=extent and publicScope=publicReach and one=other and moses=moses, OF assms])

lemma pauls_comparison_of_ministries_supplies_the_range_qualification_for_the_baptists_case:
  fixes ancient rankedBelow moreOpen :: "'p \<Rightarrow> bool"
    and baptist :: "'p"
  assumes "\<forall> p. ancient p \<longrightarrow> rankedBelow p"
    "\<not> ancient baptist \<and> moreOpen baptist"
    "\<forall> p. moreOpen p \<longrightarrow> \<not> rankedBelow p"
  shows "(\<forall> p. ancient p \<longrightarrow> rankedBelow p) \<and> \<not> (\<forall> p. rankedBelow p)"
  by (rule an_old_testament_comparison_can_remain_true_while_john_belongs_to_a_different_range[where inOld=ancient and subordinateToMoses=rankedBelow and moreOpen=moreOpen and john=baptist, OF assms])

lemma an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it:
  fixes sees :: "'t \<Rightarrow> bool"
    and permanent :: "bool"
    and mountain later :: "'t"
  assumes "sees mountain"
    "\<not> sees later"
    "permanent \<longrightarrow> (\<forall> t. sees t)"
  shows "(\<exists> t. sees t) \<and> \<not> permanent"
  by (rule intermittent_illumination_fails_the_condition_for_a_standing_habit[where illumined=sees and permanent=permanent and first=mountain and later=later, OF assms])

lemma the_revelation_received_by_a_blessed_angel_lacks_the_two_forms_of_distance_named_in_the_article:
  fixes receives fromAfar wayfarer prophetic :: "'p \<Rightarrow> bool"
    and angel :: "'p"
  assumes "receives angel"
    "\<not> fromAfar angel"
    "\<not> wayfarer angel"
    "\<forall> p. prophetic p \<longrightarrow> fromAfar p \<or> wayfarer p"
  shows "receives angel \<and> \<not> (\<forall> p. receives p \<longrightarrow> prophetic p)"
proof -
 have exclusion: "\<not> prophetic angel" by (rule direct_vision_in_the_fulfilled_state_removes_both_senses_of_prophetic_distance[OF assms(2-4)])
 from exclusion assms(1) show ?thesis by blast
qed

lemma the_gospel_title_prophet_and_the_vision_attributed_to_christ_need_to_be_indexed_by_respect:
  fixes possessed expected :: "'g \<Rightarrow> bool"
    and vision impassibility :: "'g"
  assumes "possessed vision"
    "expected impassibility"
    "\<forall> g. expected g \<longrightarrow> \<not> possessed g"
  shows "vision \<noteq> impassibility"
  by (rule the_two_respects_in_christ_allow_present_fruition_and_an_expected_bodily_good[where possessed=possessed and expected=expected and vision=vision and impassibility=impassibility, OF assms])

lemma ecclesiasticuss_description_of_samuel_leaves_open_two_readings_of_the_speaker_in_sauls_story:
  fixes permitted appearance underControl :: "'n \<Rightarrow> bool"
    and episode :: "'n"
  assumes "permitted episode \<or> appearance episode"
    "\<forall> n. permitted n \<longrightarrow> \<not> underControl n"
    "\<forall> n. appearance n \<longrightarrow> \<not> underControl n"
  shows "\<not> underControl episode"
  by (rule augustines_two_readings_of_samuel_both_leave_sauls_chosen_means_without_the_power_claimed_for_them[where byDivinePermission=permitted and appearanceOnly=appearance and underSaulsControl=underControl and narrative=episode, OF assms])

lemma peters_lamp_in_a_dark_place_marks_a_condition_absent_in_the_fulfilled_state:
  fixes figures onWay prophetic :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "\<not> figures blessed"
    "\<not> onWay blessed"
    "\<forall> p. prophetic p \<longrightarrow> figures p \<or> onWay p"
  shows "\<not> prophetic blessed"
  by (rule direct_vision_in_the_fulfilled_state_removes_both_senses_of_prophetic_distance[where imageMediated=figures and stillOnWay=onWay and prophetic=prophetic and blessed=blessed, OF assms])

lemma mosess_passing_vision_can_share_an_object_with_beatific_vision_without_giving_him_the_permanent_state:
  fixes sees :: "'t \<Rightarrow> bool"
    and permanent :: "bool"
    and rapture later :: "'t"
  assumes "sees rapture"
    "\<not> sees later"
    "permanent \<longrightarrow> (\<forall> t. sees t)"
  shows "(\<exists> t. sees t) \<and> \<not> permanent"
  by (rule an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it[where sees=sees and permanent=permanent and mountain=rapture and later=later, OF assms])

lemma receiving_a_disclosure_in_union_with_god_does_not_supply_the_prophetic_distance_of_a_wayfarer:
  fixes receives indirect onWay prophetic :: "'p \<Rightarrow> bool"
    and angel :: "'p"
  assumes "receives angel"
    "\<not> indirect angel"
    "\<not> onWay angel"
    "\<forall> p. prophetic p \<longrightarrow> indirect p \<or> onWay p"
  shows "receives angel \<and> \<not> (\<forall> p. receives p \<longrightarrow> prophetic p)"
  by (rule the_revelation_received_by_a_blessed_angel_lacks_the_two_forms_of_distance_named_in_the_article[where receives=receives and fromAfar=indirect and wayfarer=onWay and prophetic=prophetic and angel=angel, OF assms])

lemma one_person_can_be_described_as_comprehensor_and_wayfarer_under_distinct_respects:
  fixes possessed expected :: "'g \<Rightarrow> bool"
    and vision bodilyGood :: "'g"
  assumes "possessed vision"
    "expected bodilyGood"
    "\<forall> g. expected g \<longrightarrow> \<not> possessed g"
  shows "vision \<noteq> bodilyGood"
  by (rule the_gospel_title_prophet_and_the_vision_attributed_to_christ_need_to_be_indexed_by_respect[where possessed=possessed and expected=expected and vision=vision and impassibility=bodilyGood, OF assms])

lemma on_either_reading_of_the_encounter_with_saul_no_power_to_compel_the_departed_saint_follows:
  fixes permitted appearance compelled :: "'n \<Rightarrow> bool"
    and samuelEpisode :: "'n"
  assumes "permitted samuelEpisode \<or> appearance samuelEpisode"
    "\<forall> n. permitted n \<longrightarrow> \<not> compelled n"
    "\<forall> n. appearance n \<longrightarrow> \<not> compelled n"
  shows "\<not> compelled samuelEpisode"
  by (rule ecclesiasticuss_description_of_samuel_leaves_open_two_readings_of_the_speaker_in_sauls_story[where permitted=permitted and appearance=appearance and underControl=compelled and episode=samuelEpisode, OF assms])

lemma growth_in_what_is_explicit_can_preserve_the_contents_already_included_in_the_prior_confession:
  fixes early late :: "'c \<Rightarrow> bool"
    and withinContent :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> p. early p \<longrightarrow> late p"
    "\<forall> p. late p \<longrightarrow> (\<exists> q. early q \<and> withinContent q p)"
    "\<forall> a b c. withinContent a b \<longrightarrow> withinContent b c \<longrightarrow> withinContent a c"
    "\<exists> p. late p \<and> \<not> early p"
  shows "(\<forall> c. (\<exists> p. late p \<and> withinContent p c) \<longleftrightarrow> (\<exists> p. early p \<and> withinContent p c)) \<and> \<not> (\<forall> p. late p \<longrightarrow> early p)"
proof (rule growth_in_explicitation)
 show "\<And>p. early p \<Longrightarrow> late p" using assms(1) by blast
 show "\<And>p. late p \<Longrightarrow> \<exists>q. early q \<and> withinContent q p" using assms(2) by blast
 show "\<And>a b c. withinContent a b \<Longrightarrow> withinContent b c \<Longrightarrow> withinContent a c" using assms(3) by blast
 show "\<exists>p. late p \<and> \<not> early p" by (rule assms(4))
qed

lemma more_surviving_writings_can_extend_testimony_to_another_audience_without_increasing_every_prophets_grade:
  fixes readBy :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
    and above :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and earlier later :: "'p"
    and newReader :: "'h"
  assumes "readBy later newReader \<and> \<not> readBy earlier newReader"
    "above earlier later"
    "\<forall> x y. above x y \<longrightarrow> \<not> above y x"
  shows "(\<exists> h. readBy later h \<and> \<not> readBy earlier h) \<and> \<not> above later earlier"
  using assms by blast

lemma the_end_of_prophecy_about_an_approaching_advent_leaves_room_for_guidance_after_the_advent:
  fixes needs guided newArticle :: "'t \<Rightarrow> bool"
    and apostolic :: "'t"
  assumes "needs apostolic"
    "\<forall> t. needs t \<longrightarrow> guided t"
    "\<not> newArticle apostolic"
  shows "\<exists> t. guided t \<and> \<not> newArticle t"
  by (rule guidance_for_conduct_can_continue_after_a_stage_of_doctrinal_manifestation[where needsDirection=needs and suppliedDirection=guided and furtherArticle=newArticle and later=apostolic, OF assms])

lemma the_earlier_moses_blocks_a_strictly_increasing_ranking_of_all_individual_prophets:
  fixes earlier above :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and moses successor :: "'p"
  assumes "earlier moses successor"
    "above moses successor"
    "\<forall> x y. above x y \<longrightarrow> \<not> above y x"
  shows "\<not> (\<forall> x y. earlier x y \<longrightarrow> above y x)"
  using assms by blast

lemma gregorys_temporal_growth_can_be_read_of_knowledge_of_the_incarnation_before_its_fulfilment:
  fixes earlier later :: "'c \<Rightarrow> bool"
    and impliesContent :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> p. earlier p \<longrightarrow> later p"
    "\<forall> p. later p \<longrightarrow> (\<exists> q. earlier q \<and> impliesContent q p)"
    "\<forall> a b c. impliesContent a b \<longrightarrow> impliesContent b c \<longrightarrow> impliesContent a c"
    "\<exists> p. later p \<and> \<not> earlier p"
  shows "(\<forall> c. (\<exists> p. later p \<and> impliesContent p c) \<longleftrightarrow> (\<exists> p. earlier p \<and> impliesContent p c)) \<and> \<not> (\<forall> p. later p \<longrightarrow> earlier p)"
  by (rule growth_in_what_is_explicit_can_preserve_the_contents_already_included_in_the_prior_confession[where early=earlier and late=later and withinContent=impliesContent, OF assms])

lemma augustines_account_of_prophetic_writing_explains_a_change_in_audience_without_a_uniform_rise_in_rank:
  fixes reached :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
    and higher :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first later :: "'p"
    and gentile :: "'h"
  assumes "reached later gentile \<and> \<not> reached first gentile"
    "higher first later"
    "\<forall> x y. higher x y \<longrightarrow> \<not> higher y x"
  shows "(\<exists> h. reached later h \<and> \<not> reached first h) \<and> \<not> higher later first"
  by (rule more_surviving_writings_can_extend_testimony_to_another_audience_without_increasing_every_prophets_grade[where readBy=reached and above=higher and earlier=first and later=later and newReader=gentile, OF assms])

lemma agabus_and_philips_daughters_provide_a_distinct_question_from_the_publication_of_new_doctrine:
  fixes need direction doctrinalAddition :: "'t \<Rightarrow> bool"
    and later :: "'t"
  assumes "need later"
    "\<forall> t. need t \<longrightarrow> direction t"
    "\<not> doctrinalAddition later"
  shows "\<exists> t. direction t \<and> \<not> doctrinalAddition t"
  by (rule the_end_of_prophecy_about_an_approaching_advent_leaves_room_for_guidance_after_the_advent[where needs=need and guided=direction and newArticle=doctrinalAddition and apostolic=later, OF assms])

end
