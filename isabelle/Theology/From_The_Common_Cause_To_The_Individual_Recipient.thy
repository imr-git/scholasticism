theory From_The_Common_Cause_To_The_Individual_Recipient
  imports Effects_Of_Faith_Disputed The_Creditor_The_Giver_Of_The_Price_And_The_Instrument
begin

lemma reserving_all_agency_to_the_nature_that_suffers_would_exclude_divine_efficacy:
  fixes humanity :: "'n"
    and divine forgives :: "'n \<Rightarrow> bool"
  assumes "\<not> divine humanity"
    "\<forall> n. forgives n \<longrightarrow> divine n"
  shows "\<not> forgives humanity"
  using assms by blast

lemma principal_divine_efficacy_can_be_exercised_through_the_passible_human_nature:
  fixes passion divinity pardon :: "'e"
    and instrumentOf produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and passible :: "'e \<Rightarrow> bool"
  assumes "instrumentOf passion divinity"
    "produces divinity pardon"
    "\<forall> x y z. instrumentOf x y \<longrightarrow> produces y z \<longrightarrow> produces x z"
    "passible passion"
  shows "(produces passion pardon \<and> produces divinity pardon) \<and> passible passion"
  by (rule power_derived_from_the_principal_can_belong_to_a_weak_human_instrument[where humanAct=passion and divinePower=divinity and salvation=pardon and instrumentOf=instrumentOf and produces=produces and weak=passible, OF assms(1-4)])

lemma a_ban_on_bodily_agency_for_every_spiritual_effect_would_exclude_the_purification_in_question:
  fixes passion fault :: "'e"
    and bodily spiritual :: "'e \<Rightarrow> bool"
    and removes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "bodily passion"
    "spiritual fault"
    "\<forall> a b. bodily a \<longrightarrow> spiritual b \<longrightarrow> \<not> removes a b"
  shows "\<not> removes passion fault"
  using assms by blast

lemma the_natural_range_of_a_bodily_agent_does_not_exhaust_its_range_as_a_united_instrument:
  fixes passion pardon :: "'e"
    and naturalRange receivedRange effects :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> naturalRange passion pardon"
    "receivedRange passion pardon"
    "\<forall> a b. receivedRange a b \<longrightarrow> effects a b"
  shows "effects passion pardon \<and> \<not> (\<forall> a b. effects a b \<longrightarrow> naturalRange a b)"
  using assms by blast

lemma later_offenses_cannot_be_remitted_as_already_committed_at_an_earlier_date:
  fixes futureFault :: "'f"
    and committedAtPassion remittedThen :: "'f \<Rightarrow> bool"
  assumes "\<not> committedAtPassion futureFault"
    "\<forall> f. remittedThen f \<longrightarrow> committedAtPassion f"
  shows "\<not> (\<forall> f. remittedThen f)"
  using assms by blast

lemma a_remedy_prepared_earlier_can_apply_when_a_later_disorder_actually_arises:
  fixes early later :: "'t"
    and present remedy applied :: "'t \<Rightarrow> bool"
  assumes "\<not> present early \<and> present later"
    "remedy early \<and> remedy later"
    "\<forall> t. present t \<longrightarrow> remedy t \<longrightarrow> applied t"
    "\<forall> t. applied t \<longrightarrow> present t"
  shows "(remedy early \<and> \<not> applied early) \<and> applied later"
  using assms by blast

lemma a_remaining_condition_would_disqualify_a_cause_alleged_to_produce_every_individual_effect_unconditionally:
  fixes person :: "'p"
    and applied remitted :: "'p \<Rightarrow> bool"
  assumes "\<not> applied person"
    "\<forall> p. remitted p \<longrightarrow> applied p"
  shows "\<not> (\<forall> p. remitted p)"
  using assms by blast

lemma one_common_origin_can_supply_each_sacramental_application_without_every_person_having_already_received_it:
  fixes one other :: "'p"
    and available applied pardoned :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. available p"
    "applied one"
    "\<not> applied other"
    "\<forall> p. available p \<longrightarrow> applied p \<longrightarrow> pardoned p"
    "\<forall> p. pardoned p \<longrightarrow> applied p"
  shows "(pardoned one \<and> available other) \<and> \<not> pardoned other"
  using assms by blast

lemma another_object_of_belief_can_also_stir_charity_so_the_motive_is_not_unique_under_that_description:
  fixes passion another :: "'e"
    and believed movesToLove :: "'e \<Rightarrow> bool"
  assumes "another \<noteq> passion"
    "believed another \<and> movesToLove another"
  shows "\<not> (\<forall> e. believed e \<longrightarrow> movesToLove e \<longrightarrow> e = passion)"
  using assms by blast

lemma faith_in_the_passion_as_formed_by_love_qualifies_the_claim_about_purifying_faith:
  fixes believer other :: "'p"
    and faith charity impure receives :: "'p \<Rightarrow> bool"
  assumes "faith believer"
    "charity believer"
    "\<forall> p. faith p \<longrightarrow> charity p \<longrightarrow> receives p"
    "faith other"
    "impure other"
  shows "receives believer \<and> \<not> (\<forall> p. faith p \<longrightarrow> \<not> impure p)"
proof -
  have distinction: "\<not> (\<forall> p. faith p \<longrightarrow> \<not> impure p)" by (rule unformed_faith_supplies_an_objection_to_the_claim_of_automatic_complete_purity[where hasFaith=faith and impure=impure and person=other, OF assms(4,5)])
  with assms(1-3) show ?thesis by blast
qed

lemma the_washing_reading_of_revelation_can_support_a_claim_about_remission_through_the_passion:
  fixes people :: "'p"
    and blood passion :: "'e"
    and washes remits :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "washes blood people"
    "blood = passion"
    "\<forall> e p. washes e p \<longrightarrow> remits e p"
  shows "remits passion people"
  using assms by metis

lemma requiring_independence_of_permission_would_deny_every_such_power_to_the_adversary:
  fixes agent :: "'a"
    and dependsOnLeave independent hasPower :: "'a \<Rightarrow> bool"
  assumes "dependsOnLeave agent"
    "\<forall> a. dependsOnLeave a \<longrightarrow> \<not> independent a"
    "\<forall> a. hasPower a \<longrightarrow> independent a"
  shows "\<not> hasPower agent"
  using assms by blast

lemma a_just_permission_can_describe_a_real_restricted_power_without_conferring_an_independent_right:
  fixes event :: "'c"
    and deserved permitted wrongs title :: "'c \<Rightarrow> bool"
  assumes "deserved event"
    "\<forall> c. deserved c \<longrightarrow> permitted c"
    "wrongs event"
    "\<forall> c. title c \<longrightarrow> \<not> wrongs c"
  shows "(permitted event \<and> \<not> title event) \<and> \<not> (\<forall> c. permitted c \<longrightarrow> title c)"
  by (rule just_permission_of_a_captivity_does_not_give_the_captor_a_just_claim[where captivity=event and deserved=deserved and permitted=permitted and wrongsCaptive=wrongs and justTitle=title, OF assms(1-4)])

lemma continuing_temptation_would_refute_release_if_release_excluded_every_exercise_of_power:
  fixes person :: "'p"
    and tempted released :: "'p \<Rightarrow> bool"
  assumes "tempted person"
    "\<forall> p. released p \<longrightarrow> \<not> tempted p"
  shows "\<not> released person"
  using assms by blast

lemma a_present_trial_can_coexist_with_the_means_of_resisting_its_final_effect:
  fixes believer :: "'p"
    and tried hasRemedy canResist :: "'p \<Rightarrow> bool"
  assumes "tried believer"
    "hasRemedy believer"
    "\<forall> p. hasRemedy p \<longrightarrow> canResist p"
  shows "(tried believer \<and> canResist believer) \<and> \<not> (\<forall> p. tried p \<longrightarrow> \<not> canResist p)"
  using assms by blast

lemma a_permanent_cause_would_be_disproved_by_one_failure_only_on_a_rule_of_automatic_local_effect:
  fixes time :: "'t"
    and available safeguarded :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. available t"
    "\<not> safeguarded time"
  shows "\<not> (\<forall> t. available t \<longrightarrow> safeguarded t)"
  using assms by blast

lemma a_remedy_can_remain_available_even_to_someone_who_does_not_make_use_of_it:
  fixes person :: "'p"
    and available used benefits :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. available p"
    "\<not> used person"
    "\<forall> p. benefits p \<longrightarrow> used p"
  shows "(available person \<and> \<not> benefits person) \<and> \<not> (\<forall> p. available p \<longrightarrow> benefits p)"
  using assms by blast

lemma johns_identification_of_being_lifted_up_locates_the_promised_expulsion_at_the_passion:
  fixes lifting passion :: "'e"
    and castOut drawnToChrist :: "'e \<Rightarrow> bool"
  assumes "castOut lifting \<and> drawnToChrist lifting"
    "lifting = passion"
  shows "castOut passion \<and> drawnToChrist passion"
  using assms by metis

lemma augustines_innocent_and_the_debtors_occupy_different_positions_in_the_argument_for_release:
  fixes christ debtor :: "'p"
    and owes underwent free :: "'p \<Rightarrow> bool"
    and believesIn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> owes christ"
    "underwent christ"
    "owes debtor"
    "believesIn debtor christ"
    "\<forall> a b. underwent a \<longrightarrow> \<not> owes a \<longrightarrow> owes b \<longrightarrow> believesIn b a \<longrightarrow> free b"
  shows "free debtor \<and> debtor \<noteq> christ"
  using assms by metis

lemma an_unreleased_person_would_refute_the_unrestricted_claim_about_the_effect_of_the_passion:
  fixes person :: "'p"
    and liable released :: "'p \<Rightarrow> bool"
  assumes "liable person"
    "\<forall> p. released p \<longrightarrow> \<not> liable p"
  shows "\<not> (\<forall> p. released p)"
  using assms by blast

lemma absence_of_the_requisite_union_excludes_reception_of_the_particular_effect:
  fixes person :: "'p"
    and joined applies receives :: "'p \<Rightarrow> bool"
  assumes "\<not> joined person"
    "\<forall> p. applies p \<longrightarrow> joined p"
    "\<forall> p. receives p \<longrightarrow> applies p"
  shows "\<not> receives person"
  using assms by blast

lemma the_continued_imposition_of_satisfaction_would_conflict_with_a_release_that_excluded_every_penal_obligation:
  fixes penitent :: "'p"
    and assigned released :: "'p \<Rightarrow> bool"
  assumes "assigned penitent"
    "\<forall> p. released p \<longrightarrow> \<not> assigned p"
  shows "\<not> (\<forall> p. released p)"
  using assms by blast

lemma a_single_baptism_and_a_subsequent_fault_distinguish_two_ways_of_participating_in_satisfaction:
  fixes initial later :: "'t"
    and baptism penance :: "'t \<Rightarrow> bool"
  assumes "baptism initial"
    "initial \<noteq> later"
    "\<forall> a b. baptism a \<longrightarrow> baptism b \<longrightarrow> a = b"
    "penance later"
  shows "(baptism initial \<and> \<not> baptism later) \<and> penance later"
  using assms by blast

lemma continued_mortality_would_exclude_release_if_the_bodily_effect_had_to_be_immediate:
  fixes person :: "'p"
    and mortal released :: "'p \<Rightarrow> bool"
  assumes "mortal person"
    "\<forall> p. released p \<longrightarrow> \<not> mortal p"
  shows "\<not> released person"
  using assms by blast

lemma present_adoption_and_later_immortality_assign_the_fruits_of_union_to_different_stages:
  fixes now later :: "'t"
    and adopted heir mortal immortal :: "'t \<Rightarrow> bool"
  assumes "adopted now"
    "\<forall> t. adopted t \<longrightarrow> heir t"
    "mortal now"
    "immortal later"
    "\<forall> t. immortal t \<longrightarrow> \<not> mortal t"
  shows "(heir now \<and> mortal now) \<and> (immortal later \<and> now \<noteq> later)"
  using assms by metis

lemma the_servants_bearing_of_affliction_can_have_beneficiaries_other_than_the_bearer:
  fixes servant speaker :: "'p"
    and bearsFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "bearsFor servant speaker"
    "servant \<noteq> speaker"
  shows "(\<exists> p. bearsFor p speaker \<and> p \<noteq> speaker) \<and> \<not> (\<forall> p q. bearsFor p q \<longrightarrow> p = q)"
  using assms by blast

end
