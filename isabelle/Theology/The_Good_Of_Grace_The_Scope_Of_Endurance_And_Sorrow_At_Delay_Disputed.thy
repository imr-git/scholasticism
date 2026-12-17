theory The_Good_Of_Grace_The_Scope_Of_Endurance_And_Sorrow_At_Delay_Disputed
  imports Moral_Need_For_Grace The_Good_Preserved_By_Patience_The_Fruit_Of_Its_Act_And_Its_Place_Among_Virtues_Disputed
begin

lemma greater_rational_desirability_does_not_alone_establish_greater_ease_for_a_finite_will:
  fixes highestInReason easiestForRecipient reachesUnaided :: "'g \<Rightarrow> bool"
    and goodOfGrace :: "'g"
  assumes "highestInReason goodOfGrace"
    "\<not> reachesUnaided goodOfGrace"
    "\<forall> g. easiestForRecipient g \<longrightarrow> reachesUnaided g"
  shows "\<not> (\<forall> g. highestInReason g \<longrightarrow> easiestForRecipient g)"
  by (rule the_object_most_lovable_in_itself_can_exceed_what_is_easiest_for_a_limited_recipient[where god=goodOfGrace and mostLovableInItself=highestInReason and easiestForRecipient=easiestForRecipient and reachesWithoutHelp=reachesUnaided]) (use assms in auto)+

lemma the_case_of_civic_fidelity_can_exhibit_a_particular_natural_good_while_leaving_a_need_of_healing:
  fixes civicGood wounded needsHealing :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "civicGood citizen"
    "wounded citizen"
    "\<forall> p. wounded p \<longrightarrow> needsHealing p"
  shows "civicGood citizen \<and> needsHealing citizen"
  by (rule a_particular_natural_good_does_not_establish_self_sufficiency[where agent=citizen and particularGood=civicGood and wounded=wounded and needsHealing=needsHealing]) (use assms in auto)+

lemma the_good_of_ones_health_does_not_equate_the_sources_of_love_of_natural_and_supernatural_goods:
  fixes desirable naturallyAttainable :: "'g \<Rightarrow> bool"
    and health supernaturalGood :: "'g"
  assumes "desirable health \<and> naturallyAttainable health"
    "desirable supernaturalGood \<and> \<not> naturallyAttainable supernaturalGood"
  shows "\<not> (\<forall> g. desirable g \<longrightarrow> naturallyAttainable g) \<and> naturallyAttainable health"
  using assms by blast

lemma the_psalms_attribution_of_patience_to_god_is_explained_by_the_charity_given_in_romans:
  fixes prefersGrace hasCharity aidedByGrace :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "prefersGrace person"
    "\<forall> p. prefersGrace p \<longrightarrow> hasCharity p"
    "\<forall> p. hasCharity p \<longrightarrow> aidedByGrace p"
  shows "aidedByGrace person"
  by (rule patience_ordered_to_grace_depends_on_charity_in_the_articles_argument[where person=person and prefersGraceThroughLoss=prefersGrace and hasCharity=hasCharity and aidedByGrace=aidedByGrace]) (use assms in auto)+

lemma preference_in_fallen_desire_can_reverse_the_rational_order_between_present_gratification_and_a_future_good:
  fixes reasonRanks appetiteRanks :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and futureGood presentGratification :: "'g"
  assumes "reasonRanks futureGood presentGratification"
    "appetiteRanks presentGratification futureGood"
    "\<forall> g h. appetiteRanks g h \<longrightarrow> \<not> appetiteRanks h g"
  shows "\<not> (\<forall> g h. reasonRanks g h \<longrightarrow> appetiteRanks g h)"
  using assms by blast

lemma general_divine_aid_and_sanctifying_grace_have_different_roles_in_the_case_of_a_civic_good:
  fixes pursuesCivicGood aidedByGod hasSanctifyingGrace :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "pursuesCivicGood citizen"
    "\<forall> p. pursuesCivicGood p \<longrightarrow> aidedByGod p"
    "\<not> hasSanctifyingGrace citizen"
  shows "\<exists> p. pursuesCivicGood p \<and> aidedByGod p \<and> \<not> hasSanctifyingGrace p"
  using assms by blast

lemma a_natural_love_of_health_cannot_supply_an_unaided_natural_cause_for_love_of_supernatural_fellowship:
  fixes withinNature producedByNature participatesInDivineLife :: "'e \<Rightarrow> bool"
    and supernaturalLove :: "'e"
  assumes "participatesInDivineLife supernaturalLove"
    "\<forall> e. participatesInDivineLife e \<longrightarrow> \<not> withinNature e"
    "\<forall> e. producedByNature e \<longrightarrow> withinNature e"
  shows "\<not> producedByNature supernaturalLove"
  by (rule a_supernatural_fellowship_requires_an_explanation_beyond_natural_love_of_the_divine_good[where charity=supernaturalLove and withinNature=withinNature and producedByNature=producedByNature and divineParticipation=participatesInDivineLife]) (use assms in auto)+

lemma the_common_act_of_enduring_identifies_patience_and_fortitude_only_on_a_rule_of_unique_habit:
  fixes enduresDifficulty :: "'v \<Rightarrow> bool"
    and patience fortitude :: "'v"
  assumes "enduresDifficulty patience \<and> enduresDifficulty fortitude"
    "\<forall> v w. enduresDifficulty v \<longrightarrow> enduresDifficulty w \<longrightarrow> v = w"
  shows "patience = fortitude"
  by (rule identifying_habits_by_endurance_would_identify_patience_and_fortitude[where patience=patience and fortitude=fortitude and enduresDifficulty=enduresDifficulty]) (use assms in auto)+

lemma distinct_appetitive_powers_exclude_affiliation_only_if_affiliation_requires_the_same_subject:
  fixes power :: "'v \<Rightarrow> 'p"
    and allied :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and patience fortitude :: "'v"
  assumes "power patience \<noteq> power fortitude"
    "\<forall> v w. allied v w \<longrightarrow> power v = power w"
  shows "\<not> allied patience fortitude"
  using assms by blast

lemma an_active_duty_to_oppose_injustice_defeats_only_the_inference_that_patience_means_enduring_every_wrong_without_response:
  fixes responseDue forbidsResponse :: "'a \<Rightarrow> bool"
    and publicDuty :: "'a"
  assumes "responseDue publicDuty"
    "\<forall> a. responseDue a \<longrightarrow> \<not> forbidsResponse a"
  shows "\<exists> a. responseDue a \<and> \<not> forbidsResponse a"
  using assms by blast

lemma patience_as_a_part_in_ciceros_division_has_a_place_among_the_modes_and_stages_of_fortitude:
  "\<exists>m s. courage_component m s = Patience_In_Distress"
proof -
  from each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude
  have all_parts: "\<forall>p :: courageous_component. \<exists>m s. courage_component m s = p" by (rule conjunct1)
  from all_parts[THEN spec, of Patience_In_Distress] show ?thesis .
qed

lemma the_scope_of_patience_extends_to_hardships_that_are_outside_the_specific_mortal_danger_of_fortitude:
  fixes requiresPatience mortalDanger :: "'a \<Rightarrow> bool"
    and hardship :: "'a"
  assumes "requiresPatience hardship"
    "\<not> mortalDanger hardship"
  shows "\<not> (\<forall> a. requiresPatience a \<longrightarrow> mortalDanger a)"
  by (rule patience_extends_beyond_the_proper_subject_of_fortitude[where hardship=hardship and requiresPatience=requiresPatience and mortalDanger=mortalDanger]) (use assms in auto)+

lemma two_virtues_can_agree_in_preserving_the_good_under_distress_without_inhabiting_the_same_appetitive_power:
  fixes power :: "'v \<Rightarrow> 'p"
    and steadyUnderAdversity :: "'v \<Rightarrow> bool"
    and patience fortitude :: "'v"
  assumes "steadyUnderAdversity patience \<and> steadyUnderAdversity fortitude"
    "power patience \<noteq> power fortitude"
  shows "\<not> (\<forall> v w. steadyUnderAdversity v \<longrightarrow> steadyUnderAdversity w \<longrightarrow> power v = power w)"
  using assms by blast

lemma personal_forbearance_can_coexist_with_a_duty_to_preserve_justice_for_others:
  fixes properForbearance publicDuty :: "'a \<Rightarrow> bool"
    and personal publicCase :: "'a"
  assumes "properForbearance personal"
    "publicDuty publicCase"
    "\<not> publicDuty personal"
  shows "(\<exists> a. properForbearance a \<and> \<not> publicDuty a) \<and> (\<exists> a. publicDuty a)"
  using assms by blast

lemma augustines_attribution_of_waiting_to_god_shows_that_an_attribution_of_patience_need_not_imply_suffering:
  fixes waitsForConversion suffersEvil :: "'p \<Rightarrow> bool"
    and God :: "'p"
  assumes "waitsForConversion God"
    "\<not> suffersEvil God"
  shows "\<not> (\<forall> p. waitsForConversion p \<longrightarrow> suffersEvil p)"
  using assms by blast

lemma sharing_an_opposition_to_impatience_would_identify_patience_and_longanimity_only_if_that_opposition_were_unique:
  fixes opposedToImpatience :: "'v \<Rightarrow> bool"
    and patience longanimity :: "'v"
  assumes "opposedToImpatience patience \<and> opposedToImpatience longanimity"
    "\<forall> v w. opposedToImpatience v \<longrightarrow> opposedToImpatience w \<longrightarrow> v = w"
  shows "patience = longanimity"
  using assms by blast

lemma the_analogy_with_place_requires_time_and_place_to_introduce_the_same_kind_of_difficulty:
  fixes specialDifficulty :: "'c \<Rightarrow> bool"
    and place time :: "'c"
  assumes "\<not> specialDifficulty place"
    "specialDifficulty time \<longrightarrow> specialDifficulty place"
  shows "\<not> specialDifficulty time"
  using assms by blast

lemma the_gloss_on_romans_distinguishes_the_duration_of_weakness_from_the_burden_of_obstinate_wrong:
  fixes burdensByDuration burdensByObstinacy :: "'c \<Rightarrow> bool"
    and weakness obstinacy :: "'c"
  assumes "burdensByDuration weakness \<and> \<not> burdensByObstinacy weakness"
    "burdensByObstinacy obstinacy"
  shows "weakness \<noteq> obstinacy \<and> (\<exists> c. burdensByDuration c \<and> \<not> burdensByObstinacy c)"
  using assms by blast

lemma distance_in_place_can_explain_waiting_when_it_increases_the_time_until_a_good_arrives:
  fixes distanceDelays deferred goodDelayedCausesSorrow callsForPatience :: "'a \<Rightarrow> bool"
    and delivery :: "'a"
  assumes "distanceDelays delivery"
    "\<forall> a. distanceDelays a \<longrightarrow> deferred a"
    "\<forall> a. deferred a \<longrightarrow> goodDelayedCausesSorrow a"
    "\<forall> a. goodDelayedCausesSorrow a \<longrightarrow> callsForPatience a"
  shows "callsForPatience delivery"
  by (rule delay_of_a_hoped_for_good_can_generate_a_sorrow_to_be_borne[where waiting=delivery and delaysDesiredGood=deferred and givesRiseToSorrow=goodDelayedCausesSorrow and callsForPatience=callsForPatience]) (use assms in auto)+

lemma the_conceded_distinction_in_the_gloss_orders_weakness_to_longanimity_by_its_duration_and_pride_to_patience_by_its_character:
  fixes longContinuance inherentlyBurdensome callsForLonganimity callsForPatience :: "'a \<Rightarrow> bool"
    and weakness pride :: "'a"
  assumes "longContinuance weakness"
    "inherentlyBurdensome pride"
    "\<forall> a. longContinuance a \<longrightarrow> callsForLonganimity a"
    "\<forall> a. inherentlyBurdensome a \<longrightarrow> callsForPatience a"
  shows "callsForLonganimity weakness \<and> callsForPatience pride"
  using assms by blast

end
