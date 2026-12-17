theory Presumption_And_Right_Expectation_Disputed
  imports Despair_And_Particular_Judgment_Disputed Hope_Presumption
begin

lemma the_weaker_power_comparison_ranks_two_errors_only_if_gravity_tracks_the_weakness_of_the_power:
  fixes weaker :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and presumesOn :: "'a \<Rightarrow> 'p"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and human divine :: "'p"
    and selfConfidence excessiveClaim :: "'a"
  assumes "weaker human divine"
    "presumesOn selfConfidence = human"
    "presumesOn excessiveClaim = divine"
    "\<forall> a b. weaker (presumesOn a) (presumesOn b) \<longrightarrow> graver a b"
  shows "graver selfConfidence excessiveClaim"
  using assms by metis

lemma the_objection_from_self_love_requires_treating_it_as_peculiar_to_self_reliant_presumption:
  fixes rootedInSelfLove selfReliant productiveOfFaults :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "rootedInSelfLove act"
    "\<forall> a. rootedInSelfLove a \<longrightarrow> selfReliant a"
    "\<forall> a. rootedInSelfLove a \<longrightarrow> productiveOfFaults a"
  shows "selfReliant act \<and> productiveOfFaults act"
  using assms by blast

lemma the_inference_to_a_mutable_ground_requires_identifying_the_good_desired_with_the_power_relied_upon:
  fixes desired ground :: "'a \<Rightarrow> 'g"
    and mutable :: "'g \<Rightarrow> bool"
    and act :: "'a"
  assumes "mutable (desired act)"
    "ground act = desired act"
  shows "mutable (ground act)"
  using assms by metis

lemma divine_justice_and_mercy_allow_two_faults_to_concern_the_same_god_under_different_respects:
  fixes concerns :: "'a \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
    and despair presumption :: "'a"
    and god :: "'p"
    and mercy justice :: "'r"
  assumes "concerns despair god mercy"
    "concerns presumption god justice"
    "mercy \<noteq> justice"
  shows "\<exists> p r s. concerns despair p r \<and> concerns presumption p s \<and> r \<noteq> s"
  using assms by blast

lemma a_claim_about_divine_aid_can_be_misplaced_even_when_the_divine_power_itself_is_not_limited:
  fixes claimed fittingToDivineOrder :: "'g \<Rightarrow> bool"
    and requestedOutcome :: "'g"
  assumes "claimed requestedOutcome"
    "\<not> fittingToDivineOrder requestedOutcome"
  shows "\<not> (\<forall> g. claimed g \<longrightarrow> fittingToDivineOrder g)"
  using assms by (rule relying_on_aid_does_not_entail_warrant_for_any_requested_outcome)

lemma desire_of_ones_own_good_can_underlie_a_claim_about_what_another_will_provide:
  fixes wantsForSelf :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and expectsFrom :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person other :: "'p"
    and good :: "'g"
  assumes "wantsForSelf person good"
    "expectsFrom person other good"
    "person \<noteq> other"
  shows "\<not> (\<forall> p q g. wantsForSelf p g \<longrightarrow> expectsFrom p q g \<longrightarrow> p = q)"
  using assms by blast

lemma the_desired_private_good_and_a_false_attribution_about_divine_power_belong_to_one_act:
  fixes seeksPrivateGood misattributesToGod departsFromTruth :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "seeksPrivateGood act"
    "misattributesToGod act"
    "\<forall> a. misattributesToGod a \<longrightarrow> departsFromTruth a"
  shows "\<exists> a. seeksPrivateGood a \<and> departsFromTruth a"
  using assms by blast

lemma the_word_in_judith_would_acquit_presumption_as_a_fault_only_if_the_two_senses_were_identical:
  fixes fittingPetition calledPresumption faulty :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "calledPresumption prayer \<and> fittingPetition prayer"
    "\<forall> a. fittingPetition a \<longrightarrow> \<not> faulty a"
  shows "\<not> (\<forall> a. calledPresumption a \<longrightarrow> faulty a)"
  using assms by blast

lemma the_argument_from_infinite_mercy_excludes_excess_in_reliance_if_excess_means_only_trusting_the_helper_too_much:
  fixes exceedsDivinePower presumptuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> exceedsDivinePower act"
    "\<forall> a. presumptuous a \<longrightarrow> exceedsDivinePower a"
  shows "\<not> presumptuous act"
  using assms by blast

lemma the_lombard_objection_requires_equating_every_hope_of_pardon_with_presumption:
  fixes hopesPardon mitigates countsAsPresumption :: "'a \<Rightarrow> bool"
    and caseOfAdam :: "'a"
  assumes "hopesPardon caseOfAdam \<and> mitigates caseOfAdam"
    "\<forall> a. hopesPardon a \<longrightarrow> countsAsPresumption a"
  shows "\<exists> a. countsAsPresumption a \<and> mitigates a"
  using assms by blast

lemma the_previous_classification_of_presumption_as_an_offense_against_the_spirit_entails_its_being_a_fault:
  fixes offenseAgainstSpirit fault :: "'a \<Rightarrow> bool"
    and presumption :: "'a"
  assumes "offenseAgainstSpirit presumption"
    "\<forall> a. offenseAgainstSpirit a \<longrightarrow> fault a"
  shows "fault presumption"
  using assms by blast

lemma what_exceeds_human_power_can_still_be_a_fitting_object_of_the_hope_expressed_by_judith:
  fixes withinHumanPower attainableWithDivineHelp promised fittingObject :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "\<not> withinHumanPower good"
    "attainableWithDivineHelp good"
    "promised good"
    "\<forall> g. attainableWithDivineHelp g \<longrightarrow> promised g \<longrightarrow> fittingObject g"
  shows "\<exists> g. fittingObject g \<and> \<not> withinHumanPower g"
  using assms by blast

lemma the_flaw_in_the_expectation_is_the_condition_omitted_from_the_order_of_pardon:
  fixes receivesPardon repents expectsPardon :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "expectsPardon person"
    "\<not> repents person"
    "\<forall> p. receivesPardon p \<longrightarrow> repents p"
  shows "expectsPardon person \<and> \<not> receivesPardon person"
  using assms by (rule pardon_with_repentance_does_not_warrant_pardon_without_it)

lemma different_resolutions_about_repentance_distinguish_acts_that_both_involve_hope_of_pardon:
  fixes expectsPardon intendsRepentance :: "'a \<Rightarrow> bool"
    and persistent repentant :: "'a"
  assumes "expectsPardon persistent \<and> expectsPardon repentant"
    "\<not> intendsRepentance persistent \<and> intendsRepentance repentant"
  shows "\<not> (\<forall> a b. expectsPardon a \<longrightarrow> expectsPardon b \<longrightarrow> (intendsRepentance a \<longleftrightarrow> intendsRepentance b))"
  using assms by blast

lemma the_objection_from_wisdom_depends_on_reading_a_frightened_expectation_as_presumption_in_the_proper_sense:
  fixes expectationOfEvil calledPresumption disorderedFear :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "expectationOfEvil act \<and> calledPresumption act"
    "\<forall> a. expectationOfEvil a \<longrightarrow> disorderedFear a"
  shows "\<exists> a. calledPresumption a \<and> disorderedFear a"
  using assms by blast

lemma distance_by_generic_direction_would_oppose_a_positive_expectation_more_to_fear_than_to_hope:
  fixes direction :: "'a \<Rightarrow> 'd"
    and presumption hope fear :: "'a"
  assumes "direction presumption = direction hope"
    "direction hope \<noteq> direction fear"
  shows "direction presumption \<noteq> direction fear"
  using assms by metis

lemma total_exclusion_of_fear_would_decide_the_objection_only_if_its_extent_measured_all_opposition:
  fixes totallyExcludes removesOrderOf moreOpposedToThanHope :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and presumption fear hope :: "'a"
  assumes "totallyExcludes presumption fear"
    "removesOrderOf presumption hope"
    "\<forall> x y. totallyExcludes x y \<longrightarrow> removesOrderOf x hope \<longrightarrow> moreOpposedToThanHope x y"
  shows "moreOpposedToThanHope presumption fear"
  using assms by blast

lemma the_analogy_with_cowardice_and_audacity_pairs_two_vices_in_opposition_to_one_virtue:
  fixes opposedExtremes :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and contraryTo :: "'f \<Rightarrow> 'v \<Rightarrow> bool"
    and presumption despair :: "'f"
    and hope :: "'v"
  assumes "opposedExtremes presumption despair"
    "contraryTo despair hope"
    "\<forall> x y v. opposedExtremes x y \<longrightarrow> contraryTo y v \<longrightarrow> contraryTo x v"
  shows "contraryTo presumption hope"
  using assms by blast

lemma a_transferred_use_of_presumption_about_an_evil_does_not_change_its_proper_good_directed_description:
  fixes namedPresumptively desiredGood strictPositiveExpectation :: "'a \<Rightarrow> bool"
    and anxious :: "'a"
  assumes "namedPresumptively anxious"
    "\<not> desiredGood anxious"
    "\<forall> a. strictPositiveExpectation a \<longrightarrow> desiredGood a"
  shows "\<not> (\<forall> a. namedPresumptively a \<longrightarrow> strictPositiveExpectation a)"
  using assms by blast

lemma fear_differs_in_the_genus_of_movement_while_presumption_and_hope_differ_in_its_order:
  fixes reliesOn :: "'a \<Rightarrow> 'g"
    and ordered :: "'a \<Rightarrow> bool"
    and hope presumption :: "'a"
  assumes "reliesOn hope = reliesOn presumption"
    "ordered hope"
    "\<not> ordered presumption"
  shows "reliesOn hope = reliesOn presumption \<and> hope \<noteq> presumption"
  using assms by (rule hope_and_presumption_can_share_an_object_while_differing_in_order)

lemma exclusion_of_hope_as_virtue_need_not_remove_the_generic_expectation_of_a_good:
  fixes expectsGood rightlyOrdered virtuousHope :: "'a \<Rightarrow> bool"
    and presumption :: "'a"
  assumes "expectsGood presumption"
    "\<not> rightlyOrdered presumption"
    "\<forall> a. virtuousHope a \<longrightarrow> rightlyOrdered a"
  shows "\<exists> a. expectsGood a \<and> \<not> virtuousHope a"
  using assms by blast

lemma the_mercy_objection_concerns_the_need_of_the_recipient_and_treats_it_as_incompatible_with_seeking_display:
  fixes needsMercy seeksDisplay :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "needsMercy recipient"
    "\<forall> p. needsMercy p \<longrightarrow> \<not> seeksDisplay p"
  shows "\<not> seeksDisplay recipient"
  using assms by blast

lemma the_argument_from_contrary_causes_requires_specific_additional_steps_from_sorrow_to_bodily_pleasure:
  fixes causes :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and sorrow pleasure :: "'c"
    and despair presumption :: "'e"
  assumes "causes sorrow despair"
    "causes sorrow despair \<longrightarrow> causes pleasure presumption"
  shows "causes pleasure presumption"
  using assms by blast

lemma a_mistaken_estimate_supplies_a_cognitive_condition_without_alone_identifying_its_remote_motive:
  fixes regardsImpossibleAsPossible mistaken ignorantInThisRespect :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. regardsImpossibleAsPossible a \<longrightarrow> mistaken a"
    "\<forall> a. mistaken a \<longrightarrow> ignorantInThisRespect a"
  shows "\<forall> a. regardsImpossibleAsPossible a \<longrightarrow> ignorantInThisRespect a"
  using assms by blast

lemma gregorys_daughter_of_vainglory_concerns_the_presumptuous_undertaking_of_novelties:
  fixes undertakesNoveltyForDisplay gregorianPresumption :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "undertakesNoveltyForDisplay act"
    "\<forall> a. undertakesNoveltyForDisplay a \<longrightarrow> gregorianPresumption a"
  shows "\<exists> a. gregorianPresumption a \<and> undertakesNoveltyForDisplay a"
  using assms by blast

lemma the_collective_reply_distinguishes_vainglorious_display_from_a_proud_claim_on_divine_treatment:
  fixes motive :: "'m \<Rightarrow> 'g"
    and display privilege :: "'g"
    and selfReliance exceptionalClaim :: "'m"
  assumes "motive selfReliance = display"
    "motive exceptionalClaim = privilege"
    "display \<noteq> privilege"
  shows "selfReliance \<noteq> exceptionalClaim"
  using assms by (rule overestimating_ones_own_power_differs_from_claiming_exceptional_treatment)

end
