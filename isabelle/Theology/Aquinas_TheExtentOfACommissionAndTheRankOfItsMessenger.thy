theory Aquinas_TheExtentOfACommissionAndTheRankOfItsMessenger
  imports Aquinas_TheCommandThePlaceOfServiceAndTheEndOfAMission Lombard_Missions_And_Guardians_Arguments
begin

lemma the_universal_scope_of_ministering_in_hebrews_entails_everyones_external_mission_only_with_a_premise_about_the_mode_of_service:
  fixes chief :: "'agent"
    and spirit serves sentOut :: "'agent \<Rightarrow> bool"
  assumes "spirit chief"
    "\<forall> x. spirit x \<longrightarrow> serves x"
    "\<not> sentOut chief"
  shows "(serves chief \<and> \<not> sentOut chief) \<and> \<not> (\<forall> x. serves x \<longrightarrow> sentOut x) \<and> \<not> (\<forall> x. spirit x \<longrightarrow> sentOut x)"
  using assms by blast

lemma the_flight_of_one_named_seraph_establishes_a_high_angelic_mission_only_if_the_operational_name_fixes_the_rank:
  fixes envoy :: "'agent"
    and calledBurning flies highest :: "'agent \<Rightarrow> bool"
  assumes "calledBurning envoy \<and> flies envoy"
    "\<not> highest envoy"
  shows "((\<forall> x. calledBurning x \<longrightarrow> highest x) \<longrightarrow> (\<exists> x. flies x \<and> highest x)) \<and> \<not> (\<forall> x. calledBurning x \<longrightarrow> highest x)"
  using assms by blast

lemma a_divine_mission_and_precedence_in_rank_do_not_entail_a_ministerial_assignment_to_each_lesser_agent:
  fixes son high :: "'agent"
    and sentByOrigin requiredToServe :: "'agent \<Rightarrow> bool"
    and exceeds :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "sentByOrigin son \<and> \<not> requiredToServe son"
    "exceeds son high"
  shows "(exceeds son high \<and> sentByOrigin son) \<and> \<not> (\<forall> x. sentByOrigin x \<longrightarrow> requiredToServe x)"
  using assms by blast

lemma if_every_agent_with_a_subordinate_were_excluded_only_the_lowest_could_execute_a_mission:
  fixes last first second :: "'agent"
    and lower :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and sentOut :: "'agent \<Rightarrow> bool"
  assumes "\<forall> x. x \<noteq> last \<longrightarrow> (\<exists> y. lower y x)"
    "first \<noteq> second"
    "sentOut first \<and> sentOut second"
  shows "\<not> (\<forall> x y. lower y x \<longrightarrow> \<not> sentOut x)"
  using assms by metis

lemma gregorys_certain_case_of_angel_sending_angel_does_not_identify_which_agent_personally_purified_isaiah:
  fixes sender envoy :: "'agent"
    and commissions :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and addresses :: "'agent \<Rightarrow> bool"
  assumes "commissions sender envoy"
    "\<forall> p. \<not> commissions p p"
    "addresses envoy"
  shows "(sender \<noteq> envoy \<and> (\<exists> p r. commissions p r \<and> addresses r)) \<and> (\<exists> high. \<not> high sender \<and> \<not> high envoy)"
  using the_command_in_zechariah_establishes_a_second_angelic_agent_without_identifying_the_order_of_isaiahs_messenger[where sender=sender and envoy=envoy and commissions=commissions and addressesYoungMan=addresses, OF assms] by blast

lemma the_two_grounds_for_passing_over_a_natural_cause_do_not_extend_to_an_unobservable_bypass_of_the_order_of_grace:
  fixes miracle bypass :: "'event"
    and possible actual groundAbove perceptible confirms :: "'event \<Rightarrow> bool"
  assumes "actual miracle \<and> groundAbove miracle"
    "possible bypass"
    "\<not> groundAbove bypass"
    "\<not> perceptible bypass"
    "\<forall> e. confirms e \<longrightarrow> perceptible e"
    "\<forall> e. actual e \<longrightarrow> groundAbove e \<or> confirms e"
  shows "(actual miracle \<and> possible bypass \<and> \<not> actual bypass) \<and> \<not> (\<forall> e. possible e \<longrightarrow> actual e)"
  using assms by blast

lemma rain_from_clouds_can_bypass_one_class_of_bodily_causes_without_leaving_the_whole_created_order:
  fixes rain restoration :: "'event"
    and usesUsual reachedByCreature signOfGrace :: "'event \<Rightarrow> bool"
  assumes "\<not> usesUsual rain \<and> reachedByCreature rain"
    "\<not> reachedByCreature restoration \<and> signOfGrace restoration"
  shows "(\<not> usesUsual rain \<and> reachedByCreature rain) \<and> rain \<noteq> restoration \<and> \<not> (\<forall> e. \<not> usesUsual e \<longrightarrow> \<not> reachedByCreature e)"
  using assms by metis

lemma the_annunciation_provides_a_maximal_charge_whose_execution_does_not_require_a_messenger_of_the_highest_order:
  fixes gabriel :: "'agent"
    and annunciation :: "'work"
    and performs :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and archangel highest :: "'agent \<Rightarrow> bool"
    and maximal :: "'work \<Rightarrow> bool"
  assumes "performs gabriel annunciation"
    "archangel gabriel"
    "\<forall> x. archangel x \<longrightarrow> \<not> highest x"
    "maximal annunciation"
  shows "(\<exists> x. performs x annunciation \<and> \<not> highest x) \<and> \<not> (\<forall> x w. performs x w \<longrightarrow> maximal w \<longrightarrow> highest x)"
  using the_highest_ministry_need_not_require_an_angel_of_the_highest_order[where gabriel=gabriel and annunciation=annunciation and performs=performs and archangel=archangel and highestOrder=highest, OF assms(1-3)] assms by blast

lemma the_relay_of_a_command_and_the_law_giving_messengers_explain_two_different_scopes_of_service_in_hebrews:
  fixes high middle low :: "'rank"
    and transmits :: "'rank \<Rightarrow> 'rank \<Rightarrow> bool"
    and appears lower serves gaveLaw :: "'rank \<Rightarrow> bool"
  assumes "transmits high middle"
    "transmits middle low"
    "appears low"
    "\<not> appears high"
    "lower low"
    "\<forall> r. lower r \<longrightarrow> appears r"
    "\<forall> r. appears r \<longrightarrow> serves r"
    "\<forall> p r. transmits p r \<longrightarrow> serves p"
    "\<forall> r. gaveLaw r \<longrightarrow> lower r"
    "gaveLaw low"
  shows "(serves high \<and> serves middle \<and> serves low) \<and> (\<forall> r. gaveLaw r \<longrightarrow> serves r) \<and> \<not> gaveLaw high \<and> gaveLaw low \<and> \<not> (\<forall> r. serves r \<longrightarrow> appears r)"
  using the_ministering_spirits_of_hebrews_can_be_counted_by_participation_in_the_command_or_by_members_of_the_outwardly_sent_orders[where high=high and middle=middle and low=low and transmits=transmits and appears=appears and belongsToLower=lower and serves=serves, OF assms(1-8)] assms(9,10) by blast

lemma the_title_from_burning_and_the_attribution_of_purification_remain_distinct_from_the_rank_of_its_immediate_agent:
  fixes subordinate chief :: "'agent"
    and burns highest named credited :: "'agent \<Rightarrow> bool"
    and shares :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "burns subordinate"
    "\<not> burns chief"
    "\<not> highest subordinate"
    "highest chief"
    "\<forall> p. burns p \<longrightarrow> named p"
    "shares chief subordinate"
    "\<forall> p r. shares p r \<longrightarrow> burns r \<longrightarrow> credited p"
  shows "(named subordinate \<and> \<not> highest subordinate) \<and> (credited chief \<and> \<not> burns chief) \<and> \<not> (\<forall> p. named p \<longrightarrow> highest p) \<and> \<not> (\<forall> p. credited p \<longrightarrow> burns p)"
  using in_the_two_readings_of_isaiahs_seraph_the_name_can_derive_from_the_work_or_the_work_can_be_credited_to_a_higher_cause[where subordinate=subordinate and chief=chief and burnsImmediately=burns and highRank=highest and namedFromBurning=named and credited=credited and communicates=shares, OF assms] by blast

lemma a_mission_by_origin_can_preserve_equality_with_the_sender_while_ministerial_subordination_is_a_further_relation:
  fixes father son :: "'agent"
    and sent :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and nature :: "'agent \<Rightarrow> 'kind"
    and naturallySubordinate :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "sent father son"
    "nature father = nature son"
    "\<forall> x y. naturallySubordinate x y \<longrightarrow> nature x \<noteq> nature y"
  shows "(sent father son \<and> \<not> naturallySubordinate father son) \<and> \<not> (\<forall> x y. sent x y \<longrightarrow> naturallySubordinate x y)"
  using a_mission_can_manifest_origin_without_inferior_nature[where father=father and son=son and sends=sent and nature=nature, OF assms(1,2)] assms by blast

lemma two_unequal_envoys_can_each_execute_a_charge_immediately_when_their_charges_are_graded:
  fixes high low :: "'agent"
    and greater lesser :: "'work"
    and carries :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and rank :: "'agent \<Rightarrow> nat"
    and grade :: "'work \<Rightarrow> nat"
  assumes "carries high greater \<and> carries low lesser"
    "grade lesser < grade greater"
    "\<forall> x y w v. carries x w \<longrightarrow> carries y v \<longrightarrow> grade w < grade v \<longrightarrow> rank x < rank y"
  shows "(rank low < rank high \<and> low \<noteq> high) \<and> (\<exists> x y w v. x \<noteq> y \<and> carries x w \<and> carries y v)"
  proof -
    have g: "rank low < rank high" using assms(1,2,3) by blast
    have d: "low \<noteq> high" using g by auto
    have witnesses: "\<exists> x y w v. x \<noteq> y \<and> carries x w \<and> carries y v" using d assms(1) by blast
    show ?thesis using g d witnesses by blast
  qed

end
