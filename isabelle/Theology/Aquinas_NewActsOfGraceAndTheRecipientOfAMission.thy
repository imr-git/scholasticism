theory Aquinas_NewActsOfGraceAndTheRecipientOfAMission
  imports Aquinas_WisdomLoveAndTwoInseparableMissions Lombard_Missions_And_Guardians_Arguments Lombard_Passion_And_Redemption
begin

lemma the_grace_of_the_ancient_fathers_is_a_counterexample_only_if_john_denies_every_prior_gift:
  fixes father :: "'person"
    and hasGrace received invisible :: "'person \<Rightarrow> bool"
  assumes "hasGrace father"
    "\<not> received father"
    "\<forall> p. invisible p \<longrightarrow> received p"
  shows "(hasGrace father \<and> \<not> invisible father) \<and> \<not> (\<forall> p. hasGrace p \<longrightarrow> invisible p)"
  using assms by blast

lemma continuous_growth_would_require_missions_at_every_stage_under_the_objectors_rule:
  fixes advancing freshMission :: "'kind \<Rightarrow> bool"
    and point :: "'kind"
  assumes "\<forall> t. advancing t"
    "\<not> freshMission point"
  shows "((\<forall> t. advancing t \<longrightarrow> freshMission t) \<longrightarrow> (\<forall> t. freshMission t)) \<and> \<not> (\<forall> t. advancing t \<longrightarrow> freshMission t)"
  using assms by blast

lemma perfect_union_would_exclude_a_mission_only_under_the_proposed_distance_condition:
  fixes christ blessed :: "'person"
    and full united distant receives :: "'person \<Rightarrow> bool"
  assumes "(full christ \<and> united christ) \<and> (full blessed \<and> united blessed)"
    "\<forall> p. receives p \<longrightarrow> distant p"
    "\<forall> p. united p \<longrightarrow> \<not> distant p"
  shows "(\<not> receives christ \<and> \<not> receives blessed) \<and> \<not> (\<forall> p. full p \<longrightarrow> receives p)"
  using assms by blast

lemma the_sacrament_defeats_an_unqualified_rule_about_everything_that_contains_grace:
  fixes rite :: "'kind"
    and containsGrace receivesMission :: "'kind \<Rightarrow> bool"
  assumes "containsGrace rite"
    "\<not> receivesMission rite"
  shows "(\<exists> x. containsGrace x \<and> \<not> receivesMission x) \<and> \<not> (\<forall> x. containsGrace x \<longrightarrow> receivesMission x)"
  using assms by blast

lemma an_argument_from_sanctification_to_mission_requires_the_connection_in_the_direction_of_reception:
  fixes graced sanctified sentTo :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. graced p \<longrightarrow> sanctified p"
    "\<forall> p. sanctified p \<longrightarrow> sentTo p"
  shows "(\<forall> p. graced p \<longrightarrow> sentTo p) \<and> (\<forall> p. \<not> sentTo p \<longrightarrow> \<not> graced p)"
  using assms by blast

lemma a_graced_recipient_can_remain_an_abode_between_two_distinct_events_of_innovation:
  fixes beginning interval newAct :: "'kind"
    and indwelling innovation mission :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. indwelling t"
    "innovation beginning \<and> \<not> innovation interval \<and> innovation newAct"
    "\<forall> t. mission t \<longleftrightarrow> indwelling t \<and> innovation t"
  shows "(mission beginning \<and> \<not> mission interval \<and> mission newAct) \<and> \<not> (\<forall> t. indwelling t \<longrightarrow> mission t)"
  using assms by blast

lemma pentecost_can_be_the_first_giving_under_its_visible_sign_while_the_fathers_already_received_invisibly:
  fixes patriarchs pentecost :: "'kind"
    and given visibleSign :: "'kind \<Rightarrow> bool"
  assumes "given patriarchs \<and> \<not> visibleSign patriarchs"
    "given pentecost \<and> visibleSign pentecost"
  shows "(patriarchs \<noteq> pentecost \<and> given patriarchs \<and> given pentecost) \<and> \<not> (\<forall> t. given t \<longrightarrow> visibleSign t)"
  using assms by metis

lemma an_earlier_exorcism_counts_against_withholding_the_spirits_miraculous_gift_only_if_its_power_is_attributed_to_the_spirit:
  fixes exorcism :: "'kind"
    and beforeEaster exercised fromSpirit :: "'kind \<Rightarrow> bool"
  assumes "beforeEaster exorcism \<and> exercised exorcism"
    "\<forall> e. beforeEaster e \<longrightarrow> exercised e \<longrightarrow> fromSpirit e"
  shows "(\<exists> e. beforeEaster e \<and> exercised e \<and> fromSpirit e) \<and> \<not> (\<forall> e. beforeEaster e \<longrightarrow> \<not> fromSpirit e)"
  using assms by blast

lemma a_new_act_distinguishes_two_readings_of_an_increase_in_sanctifying_grace:
  fixes freshUse intensification :: "'kind"
    and growth newUse broad narrow :: "'kind \<Rightarrow> bool"
  assumes "(growth freshUse \<and> newUse freshUse) \<and> (growth intensification \<and> \<not> newUse intensification)"
    "\<forall> t. broad t \<longleftrightarrow> growth t"
    "\<forall> t. narrow t \<longleftrightarrow> growth t \<and> newUse t"
  shows "(broad freshUse \<and> narrow freshUse) \<and> (broad intensification \<and> \<not> narrow intensification) \<and> (\<forall> t. narrow t \<longrightarrow> broad t)"
  using assms by blast

lemma a_newly_revealed_mystery_extends_what_is_known_without_increasing_the_intensity_of_beatitude:
  fixes beginning later :: "'person"
    and mystery :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intensity :: "'person \<Rightarrow> nat"
  assumes "\<not> knows beginning mystery \<and> knows later mystery"
    "\<forall> m. knows beginning m \<longrightarrow> knows later m"
    "intensity beginning = intensity later"
  shows "((\<forall> m. knows beginning m \<longrightarrow> knows later m) \<and> \<not> (\<forall> m. knows later m \<longrightarrow> knows beginning m)) \<and> intensity beginning = intensity later"
  using assms by blast

lemma a_later_disclosure_to_a_blessed_angel_cannot_first_supply_what_was_necessary_to_its_existing_beatitude:
  fixes mystery :: "'kind"
    and requisite earlier later lovedUnderNewAspect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. requisite x \<longrightarrow> earlier x"
    "\<not> earlier mystery"
    "later mystery"
    "\<forall> x. later x \<longrightarrow> \<not> earlier x \<longrightarrow> lovedUnderNewAspect x"
  shows "(\<not> requisite mystery \<and> lovedUnderNewAspect mystery) \<and> (\<exists> x. later x \<and> \<not> earlier x)"
  using knowing_all_blessedness_conferring_truths_does_not_exclude_learning_another_mystery[where mystery=mystery and beatifying=requisite and knownBefore=earlier and knownAfter=later, OF assms(1,2,3)] assms by blast

lemma christs_later_manifestation_of_wisdom_does_not_supply_the_new_gift_required_for_a_further_invisible_mission:
  fixes wisdom :: "'kind"
    and presentAtConception shownLater firstAcquiredLater :: "'kind \<Rightarrow> bool"
    and laterMission :: "bool"
  assumes "\<forall> g. presentAtConception g"
    "shownLater wisdom"
    "\<forall> g. firstAcquiredLater g \<longrightarrow> \<not> presentAtConception g"
    "laterMission \<longrightarrow> (\<exists> g. firstAcquiredLater g)"
  shows "(shownLater wisdom \<and> \<not> firstAcquiredLater wisdom) \<and> \<not> laterMission"
  using later_manifestation_need_not_be_new_acquisition[where wisdom=wisdom and presentAtConception=presentAtConception and shownLater=shownLater and firstAcquiredLater=firstAcquiredLater, OF _ assms(2,3)] assms by blast

lemma transmitting_grace_as_an_instrument_and_receiving_it_as_its_terminus_differ:
  fixes rite soul :: "'kind"
    and actsThrough reaches receivesMission :: "'kind \<Rightarrow> bool"
  assumes "actsThrough rite \<and> \<not> reaches rite"
    "reaches soul"
    "\<forall> x. receivesMission x \<longleftrightarrow> reaches x"
  shows "(actsThrough rite \<and> \<not> receivesMission rite \<and> receivesMission soul) \<and> rite \<noteq> soul"
  using assms by metis

end
