theory Where_The_Descent_Is_Predicated_And_When_It_Ends
  imports Aquinas_AngelicNature The_Burial_As_Witness_Sign_And_Interval
begin

lemma the_negative_scriptural_name_would_exclude_a_visit_if_entering_implied_fault:
  fixes christ :: "'p"
    and enters culpable :: "'p \<Rightarrow> bool"
  assumes "\<not> culpable christ"
    "\<forall> p. enters p \<longrightarrow> culpable p"
  shows "\<not> enters christ"
  using assms by blast

lemma a_penal_location_can_be_visited_by_a_liberator_who_owes_no_penalty:
  fixes christ :: "'p"
    and visits owes releases :: "'p \<Rightarrow> bool"
  assumes "visits christ"
    "releases christ"
    "\<not> owes christ"
  shows "(visits christ \<and> releases christ) \<and> \<not> (\<forall> p. visits p \<longrightarrow> owes p)"
  using assms by blast

lemma a_common_cause_would_preclude_descent_if_no_particular_application_were_needed:
  fixes departed :: "'p"
    and provided needsApplication :: "'p \<Rightarrow> bool"
  assumes "provided departed"
    "\<forall> p. provided p \<longrightarrow> \<not> needsApplication p"
  shows "\<not> needsApplication departed"
  using assms by blast

lemma one_cause_can_be_applied_to_the_living_and_the_departed_through_distinct_means:
  fixes living departed :: "'p"
    and rite descent :: "'m"
    and cause benefits :: "'p \<Rightarrow> bool"
    and applies :: "'m \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p. cause p"
    "applies rite living"
    "applies descent departed"
    "\<forall> m p. cause p \<longrightarrow> applies m p \<longrightarrow> benefits p"
    "rite \<noteq> descent"
  shows "(benefits living \<and> benefits departed) \<and> (\<exists> a b. a \<noteq> b \<and> applies a living \<and> applies b departed)"
  using assms by blast

lemma a_requirement_of_bodily_motion_would_exclude_descent_of_the_soul:
  fixes soul :: "'e"
    and bodily descends :: "'e \<Rightarrow> bool"
  assumes "\<not> bodily soul"
    "\<forall> e. descends e \<longrightarrow> bodily e"
  shows "\<not> descends soul"
  using assms by blast

lemma the_angelic_account_of_motion_allows_change_of_presence_for_an_incorporeal_soul:
  fixes soul :: "'e"
    and early late :: "'t"
    and region :: "'t \<Rightarrow> 'r"
    and applies :: "'e \<Rightarrow> 't \<Rightarrow> 'r"
    and moves :: "'e \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> bool"
    and bodily :: "'e \<Rightarrow> bool"
  assumes "applies soul early = region early"
    "applies soul late = region late"
    "region early \<noteq> region late"
    "\<forall> a u v. applies a u \<noteq> applies a v \<longrightarrow> moves a u v"
    "\<not> bodily soul"
  shows "moves soul early late \<and> \<not> bodily soul"
proof -
  have motion: "moves soul early late" by (rule successive_applications_yield_local_motion[where angel=soul and early=early and late=late and region=region and applies=applies and moves=moves, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma the_gloss_gives_ephesians_a_referent_matching_the_creeds_descent:
  fixes lower underworld :: "'l"
    and visited :: "'l \<Rightarrow> bool"
  assumes "visited lower"
    "lower = underworld"
  shows "visited underworld"
  using assms by metis

lemma every_lower_place_would_include_the_region_of_the_condemned:
  fixes condemned :: "'l"
    and lower localPresence :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. lower l \<longrightarrow> localPresence l"
    "lower condemned"
  shows "localPresence condemned"
  using assms by blast

lemma an_effect_can_reach_a_region_without_giving_every_recipient_illumination:
  fixes soul :: "'e"
    and fathers other :: "'r"
    and presentIn effectsIn :: "'e \<Rightarrow> 'r \<Rightarrow> bool"
    and hopes light :: "'r \<Rightarrow> bool"
  assumes "presentIn soul fathers"
    "effectsIn soul other"
    "\<not> presentIn soul other"
    "\<forall> r. light r \<longrightarrow> hopes r"
    "\<not> hopes other"
  shows "(presentIn soul fathers \<and> \<not> (\<forall> r. effectsIn soul r \<longrightarrow> presentIn soul r)) \<and> \<not> light other"
proof -
  have scope: "presentIn soul fathers \<and> \<not> (\<forall> r. effectsIn soul r \<longrightarrow> presentIn soul r)" by (rule presence_through_an_effect_does_not_locate_the_soul_in_every_recipient_region[where soul=soul and fathers=fathers and other=other and presentIn=presentIn and effectsIn=effectsIn, OF assms(1-3)])
  with assms(4,5) show ?thesis by blast
qed

lemma a_sensory_only_reading_of_the_pains_in_acts_would_exclude_the_fathers:
  fixes fathers :: "'p"
    and sensible meant :: "'p \<Rightarrow> bool"
  assumes "\<not> sensible fathers"
    "\<forall> p. meant p \<longrightarrow> sensible p"
  shows "\<not> meant fathers"
  using assms by blast

lemma providing_delayed_glory_can_end_distress_in_someone_free_of_sensible_punishment:
  fixes fathers :: "'p"
    and sensible delayed grant relieved :: "'p \<Rightarrow> bool"
  assumes "\<not> sensible fathers"
    "delayed fathers"
    "grant fathers"
    "\<forall> p. delayed p \<longrightarrow> grant p \<longrightarrow> relieved p"
  shows "(relieved fathers \<and> \<not> sensible fathers) \<and> \<not> (\<forall> p. delayed p \<longrightarrow> sensible p)"
  using assms by blast

lemma an_identification_of_the_prison_with_the_condemned_would_fix_the_preachers_location:
  fixes prison condemned :: "'l"
    and preached present :: "'l \<Rightarrow> bool"
  assumes "preached prison"
    "prison = condemned"
    "\<forall> l. preached l \<longrightarrow> present l"
  shows "present condemned"
  using assms by metis

lemma the_preaching_in_the_days_of_noah_cannot_be_dated_to_the_burial:
  fixes noah burial preaching :: "'t"
  assumes "noah \<noteq> burial"
    "preaching = noah"
  shows "preaching \<noteq> burial"
  using assms by metis

lemma augustines_argument_about_relief_would_locate_the_visit_if_all_pain_had_one_location:
  fixes destination damned :: "'l"
    and pain :: "'l \<Rightarrow> bool"
  assumes "pain destination"
    "\<forall> l. pain l \<longrightarrow> l = damned"
  shows "destination = damned"
  using assms by blast

lemma rest_from_sensible_pain_does_not_entail_the_presence_or_absence_of_delayed_glory:
  fixes before after :: "'t"
    and rests lacksVision :: "'t \<Rightarrow> bool"
  assumes "rests before \<and> lacksVision before"
    "rests after \<and> \<not> lacksVision after"
  shows "(rests before \<and> rests after) \<and> \<not> (\<forall> t. rests t \<longrightarrow> lacksVision t)"
  using assms by blast

lemma jobs_depth_identifies_the_lowest_region_only_under_an_absolute_reading:
  fixes jobsDepth lowest :: "'l"
    and occupiedByJob :: "'l \<Rightarrow> bool"
  assumes "occupiedByJob jobsDepth"
    "jobsDepth = lowest"
  shows "occupiedByJob lowest"
  using assms by metis

lemma below_the_surface_and_above_a_deeper_region_are_compatible_comparisons:
  fixes surface fathers deeper :: "nat"
  assumes "fathers < surface"
    "deeper < fathers"
  shows "fathers < surface \<and> \<not> (\<forall> d. \<not> d < fathers)"
  using assms by blast

lemma pauls_opposition_of_darkness_to_light_applies_to_jobs_land_on_a_common_reading_of_darkness:
  fixes region :: "'l"
    and darkness fellowshipWithLight :: "'l \<Rightarrow> bool"
  assumes "darkness region"
    "\<forall> l. darkness l \<longrightarrow> \<not> fellowshipWithLight l"
  shows "\<not> fellowshipWithLight region"
  using assms by blast

lemma the_body_in_the_tomb_is_a_counterinstance_to_location_of_every_constituent_below:
  fixes body :: "'p"
    and constituent below :: "'p \<Rightarrow> bool"
  assumes "constituent body"
    "\<not> below body"
  shows "\<not> (\<forall> p. constituent p \<longrightarrow> below p)"
  using assms by blast

lemma the_whole_person_through_the_soul_can_be_present_where_the_body_is_absent:
  fixes christ soul body :: "'p"
    and region :: "'r"
    and atPart personallyAt :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "atPart soul region"
    "\<not> atPart body region"
    "\<forall> r. atPart soul r \<longrightarrow> personallyAt christ r"
  shows "personallyAt christ region \<and> \<not> atPart body region"
  by (rule the_whole_person_can_be_present_according_to_a_part_without_every_part_being_there[where christ=christ and soul=soul and body=body and region=region and partPresent=atPart and personalPresence=personallyAt, OF assms(1-3)])

lemma separation_of_parts_excludes_the_wholeness_of_the_living_composite:
  fixes interval :: "'t"
    and joined complete :: "'t \<Rightarrow> bool"
  assumes "\<not> joined interval"
    "\<forall> t. complete t \<longrightarrow> joined t"
  shows "\<not> complete interval"
  using assms by blast

lemma continued_personal_wholeness_is_compatible_with_incomplete_human_composition:
  fixes interval :: "'t"
    and entirePerson completeNature joined :: "'t \<Rightarrow> bool"
  assumes "entirePerson interval"
    "\<not> joined interval"
    "\<forall> t. completeNature t \<longrightarrow> joined t"
  shows "(entirePerson interval \<and> \<not> completeNature interval) \<and> \<not> (\<forall> t. entirePerson t \<longrightarrow> completeNature t)"
  using assms by blast

lemma a_constituent_outside_a_place_excludes_exhaustive_spatial_enclosure:
  fixes flesh :: "'p"
    and belongs outside :: "'p \<Rightarrow> bool"
    and enclosed :: "bool"
  assumes "belongs flesh \<and> outside flesh"
    "enclosed \<longrightarrow> (\<forall> p. belongs p \<longrightarrow> \<not> outside p)"
  shows "\<not> enclosed"
  using assms by blast

lemma universal_personal_presence_does_not_permit_one_place_to_circumscribe_it:
  fixes a b :: "'l"
    and present :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. present l"
    "a \<noteq> b"
  shows "(present a \<and> present b) \<and> \<not> (\<forall> x y. present x \<longrightarrow> present y \<longrightarrow> x = y)"
  using assms by blast

lemma the_creedal_sermons_repeated_totus_names_one_subject_in_more_than_one_place:
  fixes below paradise :: "'l"
    and wholeSonAt :: "'l \<Rightarrow> bool"
  assumes "wholeSonAt below \<and> wholeSonAt paradise"
    "below \<noteq> paradise"
  shows "\<exists> a b. a \<noteq> b \<and> wholeSonAt a \<and> wholeSonAt b"
  using assms by blast

lemma rapid_fulfillment_would_end_every_reason_to_stay_if_the_first_effect_exhausted_the_purpose:
  fixes entry :: "'t"
    and accomplished reasonToStay :: "'t \<Rightarrow> bool"
  assumes "accomplished entry"
    "\<forall> t. accomplished t \<longrightarrow> \<not> reasonToStay t"
  shows "\<not> reasonToStay entry"
  using assms by blast

lemma the_immediate_grant_of_glory_can_precede_a_later_local_departure:
  fixes entry later :: "'t"
    and enjoysGlory departed :: "'t \<Rightarrow> bool"
  assumes "enjoysGlory entry"
    "\<not> departed entry"
    "departed later"
  shows "(enjoysGlory entry \<and> \<not> departed entry) \<and> entry \<noteq> later"
  using assms by metis

lemma instant_removal_of_the_bars_would_end_a_stay_that_required_an_outstanding_obstacle:
  fixes time :: "'t"
    and blocked stays :: "'t \<Rightarrow> bool"
  assumes "\<not> blocked time"
    "\<forall> t. stays t \<longrightarrow> blocked t"
  shows "\<not> stays time"
  using assms by blast

lemma a_visitor_may_remain_voluntarily_after_the_impediment_to_exit_has_been_removed:
  fixes time :: "'t"
    and blocked stays canLeave :: "'t \<Rightarrow> bool"
  assumes "\<not> blocked time"
    "\<forall> t. \<not> blocked t \<longrightarrow> canLeave t"
    "stays time"
  shows "(canLeave time \<and> stays time) \<and> \<not> (\<forall> t. stays t \<longrightarrow> blocked t)"
  using assms by blast

lemma the_promise_of_paradise_would_exclude_staying_below_on_an_exclusively_local_reading:
  fixes today :: "'t"
    and paradise below :: "'t \<Rightarrow> bool"
  assumes "paradise today"
    "\<forall> t. paradise t \<longrightarrow> \<not> below t"
  shows "\<not> below today"
  using assms by blast

lemma paradise_as_the_reward_of_vision_can_be_predicated_in_the_location_of_the_descent:
  fixes companion :: "'p"
    and below enjoysGlory inParadise :: "'p \<Rightarrow> bool"
  assumes "below companion"
    "enjoysGlory companion"
    "\<forall> p. enjoysGlory p \<longrightarrow> inParadise p"
  shows "(below companion \<and> inParadise companion) \<and> \<not> (\<forall> p. below p \<longrightarrow> \<not> inParadise p)"
  using assms by blast

lemma the_reading_of_acts_coordinates_a_single_terminus_for_resurrection_and_release:
  fixes rising release :: "'t"
    and bodyRises soulLeaves :: "'t \<Rightarrow> bool"
  assumes "bodyRises rising"
    "soulLeaves release"
    "release = rising"
  shows "\<exists> t. bodyRises t \<and> soulLeaves t"
  using assms by metis

end
