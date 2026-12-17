theory Evidence_Of_Devotion_And_The_Frequency_Of_Reception
  imports Responsibility_For_An_Antecedent_And_The_Time_Of_A_Meal
begin

lemma treating_pauls_self_examination_as_a_present_condition_of_every_recipient_excludes_the_currently_unresponsive:
  fixes person :: "'p"
    and canExamine eligible :: "'p \<Rightarrow> bool"
  assumes "\<not> canExamine person"
    "\<forall> p. eligible p \<longrightarrow> canExamine p"
  shows "\<not> eligible person"
  using assms by blast

lemma testimony_to_prior_devotion_can_satisfy_a_disjunctive_evidence_condition_where_no_current_act_can_be_observed:
  fixes person :: "'p"
    and present prior shown :: "'p \<Rightarrow> bool"
  assumes "\<not> present person"
    "prior person"
    "\<forall> p. shown p \<longleftrightarrow> present p \<or> prior p"
  shows "shown person \<and> \<not> (\<forall> p. shown p \<longrightarrow> present p)"
  using assms by blast

lemma an_exclusion_assigned_to_one_group_in_the_hierarchy_would_extend_to_all_people_without_current_use_of_reason_only_under_a_generalization:
  fixes person :: "'p"
    and unable included permitted :: "'p \<Rightarrow> bool"
  assumes "unable person"
    "\<forall> p. unable p \<longrightarrow> included p"
    "\<forall> p. included p \<longrightarrow> \<not> permitted p"
  shows "\<not> permitted person"
  using assms by blast

lemma an_exclusion_of_unbaptized_candidates_does_not_cover_a_baptized_person_merely_by_a_shared_affliction:
  fixes candidate baptizedPerson :: "'p"
    and afflicted baptized included :: "'p \<Rightarrow> bool"
  assumes "afflicted candidate \<and> afflicted baptizedPerson"
    "baptized baptizedPerson"
    "\<forall> p. included p \<longrightarrow> \<not> baptized p"
  shows "(afflicted baptizedPerson \<and> \<not> included baptizedPerson) \<and> \<not> (\<forall> p. afflicted p \<longrightarrow> included p)"
  using assms by blast

lemma an_inference_from_infants_to_other_recipients_uses_innocence_as_a_complete_standard_of_admission:
  fixes infant other :: "'p"
    and atLeastAsInnocent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and eligible :: "'p \<Rightarrow> bool"
  assumes "atLeastAsInnocent infant other"
    "\<not> eligible infant"
    "\<forall> p q. atLeastAsInnocent p q \<longrightarrow> eligible q \<longrightarrow> eligible p"
  shows "\<not> eligible other"
  using assms by blast

lemma the_baptized_childs_spiritual_participation_supplies_the_needed_scope_of_johns_condition_of_life:
  fixes child :: "'p"
    and baptized member inUnity orally participates benefit :: "'p \<Rightarrow> bool"
  assumes "baptized child"
    "\<forall> p. baptized p \<longrightarrow> member p"
    "inUnity child"
    "\<not> orally child"
    "\<forall> p. member p \<longrightarrow> inUnity p \<longrightarrow> participates p"
    "\<forall> p. participates p \<longrightarrow> benefit p"
  shows "(member child \<and> participates child \<and> benefit child \<and> \<not> orally child) \<and> \<not> (\<forall> p. benefit p \<longrightarrow> orally p)"
  by (rule a_baptized_member_who_dies_in_unity_before_eating_can_partake_in_the_eucharistic_benefit[where departing=child and baptized=baptized and member=member and inUnity=inUnity and orally=orally and participates=participates and benefit=benefit, OF assms(1-6)])

lemma the_council_of_oranges_rule_for_gifts_of_piety_applies_once_the_sacrament_is_classified_under_that_description:
  fixes eucharist :: "'g"
    and ofPiety toBeConferred :: "'g \<Rightarrow> bool"
  assumes "ofPiety eucharist"
    "\<forall> g. ofPiety g \<longrightarrow> toBeConferred g"
  shows "toBeConferred eucharist"
  using assms by blast

lemma witnesses_to_a_previous_request_can_ground_a_positive_judgment_when_a_dying_person_has_lost_the_ability_to_speak:
  fixes person :: "'p"
    and former currentlyAble danger canReceive admitted :: "'p \<Rightarrow> bool"
  assumes "former person"
    "\<not> currentlyAble person"
    "danger person"
    "canReceive person"
    "\<forall> p. former p \<longrightarrow> danger p \<longrightarrow> canReceive p \<longrightarrow> admitted p"
  shows "admitted person \<and> \<not> (\<forall> p. admitted p \<longrightarrow> currentlyAble p)"
proof -
  have scope: "admitted person \<and> \<not> currentlyAble person"
    by (rule prior_devotion_can_be_evidence_when_a_dying_recipient_cannot_currently_respond[where person=person and previouslyDevout=former and currentlyResponsive=currentlyAble and inDangerOfDeath=danger and safeReception=canReceive and mayCommunicate=admitted, OF assms(1-5)])
  from scope show ?thesis by blast
qed

lemma the_once_for_all_passion_determines_one_reception_of_each_sign_only_if_all_its_sacramental_signs_share_the_same_frequency:
  fixes baptism eucharist :: "'r"
    and represents onceOnly :: "'r \<Rightarrow> bool"
  assumes "represents baptism \<and> onceOnly baptism"
    "represents eucharist"
    "\<forall> r s. represents r \<longrightarrow> represents s \<longrightarrow> onceOnly r \<longrightarrow> onceOnly s"
  shows "onceOnly eucharist"
  using assms by blast

lemma sharing_christ_as_the_source_does_not_identify_regeneration_with_a_repeatable_mode_of_nourishment:
  fixes baptism eucharist :: "'r"
    and christ :: "'s"
    and source :: "'r \<Rightarrow> 's"
    and mode :: "'r \<Rightarrow> 'm"
  assumes "source baptism = christ"
    "source eucharist = christ"
    "mode baptism \<noteq> mode eucharist"
  shows "source baptism = source eucharist \<and> baptism \<noteq> eucharist"
  by (rule regeneration_and_nourishment_can_share_christ_as_source_while_differing_in_the_mode_of_reception[where baptism=baptism and eucharist=eucharist and christ=christ and source=source and mode=mode, OF assms(1-3)])

lemma the_schedule_of_the_paschal_lamb_becomes_a_limit_for_every_reception_only_on_an_unqualified_transfer_of_the_figures_frequency:
  fixes lamb meal :: "'f"
    and figures :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and annualOnly :: "'f \<Rightarrow> bool"
  assumes "annualOnly lamb"
    "figures lamb meal"
    "\<forall> f x. figures f x \<longrightarrow> annualOnly f \<longrightarrow> annualOnly x"
  shows "annualOnly meal"
  using assms by blast

lemma the_annual_lamb_and_the_daily_manna_can_figure_one_sacrament_under_different_respects:
  fixes lamb manna :: "'f"
    and meal :: "'r"
    and figures :: "'f \<Rightarrow> 'r \<Rightarrow> bool"
    and daily :: "'f \<Rightarrow> bool"
  assumes "figures lamb meal \<and> figures manna meal"
    "\<not> daily lamb \<and> daily manna"
  shows "\<not> (\<forall> a b r. figures a r \<longrightarrow> figures b r \<longrightarrow> daily a \<longrightarrow> daily b)"
  using assms by blast

lemma humble_withdrawal_becomes_an_argument_against_every_daily_reception_only_if_reverence_always_takes_that_form:
  fixes person :: "'p"
    and reverent abstains receivesDaily :: "'p \<Rightarrow> bool"
  assumes "reverent person"
    "\<forall> p. reverent p \<longrightarrow> abstains p"
    "\<forall> p. abstains p \<longrightarrow> \<not> receivesDaily p"
  shows "\<not> receivesDaily person"
  using assms by blast

lemma zacchaeus_and_the_centurion_supply_different_expressions_of_a_shared_reverence:
  fixes zacchaeus centurion :: "'p"
    and honors welcomes :: "'p \<Rightarrow> bool"
  assumes "honors zacchaeus \<and> honors centurion"
    "welcomes zacchaeus \<and> \<not> welcomes centurion"
  shows "(\<exists> p. honors p \<and> welcomes p) \<and> (\<exists> p. honors p \<and> \<not> welcomes p) \<and> \<not> (\<forall> p. honors p \<longrightarrow> welcomes p)"
  using assms by blast

lemma approving_a_daily_practice_would_approve_greater_frequencies_only_given_the_objects_assumption_of_monotone_praiseworthiness:
  fixes daily repeated :: "'f"
    and moreFrequent :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and laudable :: "'f \<Rightarrow> bool"
  assumes "moreFrequent repeated daily"
    "\<not> laudable repeated"
    "\<forall> a b. moreFrequent a b \<longrightarrow> laudable b \<longrightarrow> laudable a"
  shows "\<not> laudable daily"
  using assms by blast

lemma a_daily_rule_can_repeat_across_days_while_permitting_only_one_of_two_distinct_occasions_within_a_day:
  fixes first second :: "'e"
    and day :: "'e \<Rightarrow> 'd"
    and receives :: "'e \<Rightarrow> bool"
  assumes "day first = day second"
    "first \<noteq> second"
    "receives first"
    "\<forall> x y. receives x \<longrightarrow> receives y \<longrightarrow> day x = day y \<longrightarrow> x = y"
  shows "\<not> receives second"
  using assms by blast

lemma a_yearly_precept_yields_a_prohibition_of_daily_reception_only_if_the_public_minimum_sets_an_upper_bound_on_praise:
  fixes annual daily :: "'f"
    and minimum above :: "'f \<Rightarrow> bool"
    and laudable :: "'f \<Rightarrow> bool"
  assumes "minimum annual"
    "above daily"
    "\<forall> a b. minimum a \<longrightarrow> above b \<longrightarrow> \<not> laudable b"
  shows "\<not> laudable daily"
  using assms by blast

lemma a_minimum_observed_on_the_three_feasts_entails_the_easter_minimum_but_the_converse_needs_further_occasions:
  fixes easter pentecost christmas :: "'d"
    and observes :: "'d \<Rightarrow> bool"
  assumes "observes easter"
    "\<not> observes pentecost"
  shows "((observes easter \<and> observes pentecost \<and> observes christmas) \<longrightarrow> observes easter) \<and> \<not> (observes easter \<longrightarrow> observes easter \<and> observes pentecost \<and> observes christmas)"
  using assms by blast

lemma daily_bread_supports_frequent_reception_under_the_condition_that_the_expected_benefit_applies_today:
  fixes day :: "'d"
    and profitable fitting :: "'d \<Rightarrow> bool"
  assumes "profitable day"
    "\<forall> d. profitable d \<longrightarrow> fitting d"
  shows "fitting day"
  using assms by blast

lemma the_objective_availability_of_a_daily_remedy_is_compatible_with_one_day_lacking_the_recipients_required_disposition:
  fixes today :: "'d"
    and available remedial disposed shouldReceive :: "'d \<Rightarrow> bool"
  assumes "available today"
    "\<forall> d. available d \<longrightarrow> remedial d"
    "\<not> disposed today"
    "\<forall> d. shouldReceive d \<longrightarrow> disposed d"
  shows "remedial today \<and> \<not> (\<forall> d. remedial d \<longrightarrow> shouldReceive d)"
proof -
  have scope: "remedial today \<and> \<not> shouldReceive today"
    by (rule the_daily_value_of_the_food_and_the_daily_readiness_of_the_recipient_are_distinct[where today=today and available=available and remedial=remedial and wellDisposed=disposed and shouldReceiveToday=shouldReceive, OF assms(1-4)])
  from scope show ?thesis by blast
qed

end
