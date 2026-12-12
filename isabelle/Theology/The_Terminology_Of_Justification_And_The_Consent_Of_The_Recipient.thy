theory The_Terminology_Of_Justification_And_The_Consent_Of_The_Recipient
  imports Consent_Parental_Care_And_The_Limits_Of_Human_Ministry Moral_Justification One_End_Different_Measures_And_Evidence_Of_Grace
begin

lemma a_fault_opposed_to_a_virtue_other_than_particular_justice_challenges_the_narrow_interpretation_of_the_term_justification:
  fixes fault :: "'f"
    and remitted opposesSpecialJustice changesToJustice :: "'f \<Rightarrow> bool"
  assumes "remitted fault \<and> \<not> opposesSpecialJustice fault"
    "\<forall> f. changesToJustice f \<longrightarrow> opposesSpecialJustice f"
  shows "\<not> (\<forall> f. remitted f \<longrightarrow> changesToJustice f)"
  using assms by blast

lemma any_sin_can_oppose_general_interior_rectitude_even_when_its_special_opposite_is_another_virtue:
  fixes fault :: "'f"
    and sin disorder againstGeneralJustice :: "'f \<Rightarrow> bool"
  assumes "sin fault"
    "\<forall> f. sin f \<longrightarrow> disorder f"
    "\<forall> f. disorder f \<longrightarrow> againstGeneralJustice f"
  shows "disorder fault \<and> againstGeneralJustice fault"
  using assms by blast

lemma a_name_taken_from_the_most_powerful_contributor_would_follow_the_purifying_faith_or_the_charity_that_covers_offenses:
  fixes faith charity :: "'v"
    and sourceOfRemission determinesName :: "'v \<Rightarrow> bool"
  assumes "sourceOfRemission faith \<and> sourceOfRemission charity"
    "\<forall> v. sourceOfRemission v \<longrightarrow> determinesName v"
  shows "determinesName faith \<and> determinesName charity"
  using assms by blast

lemma rectitude_of_the_whole_order_contains_the_intellectual_and_affective_respects_named_by_faith_and_charity:
  fixes state :: "'s"
    and interiorJustice orderedIntellect orderedAffection :: "'s \<Rightarrow> bool"
  assumes "interiorJustice state"
    "\<forall> s. interiorJustice s \<longrightarrow> orderedIntellect s \<and> orderedAffection s"
  shows "interiorJustice state \<and> orderedIntellect state \<and> orderedAffection state"
  using assms by blast

lemma identifying_the_prior_call_with_remission_would_make_remission_prior_to_justification:
  fixes calling pardon justice :: "'e"
    and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "prior calling justice"
    "pardon = calling"
    "\<forall> x. \<not> prior x x"
  shows "prior pardon justice \<and> pardon \<noteq> justice"
  using assms by metis

lemma a_call_that_arouses_the_mind_to_leave_sin_can_cause_the_remission_it_precedes:
  fixes calling pardon :: "'e"
    and causes prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes calling pardon"
    "\<forall> a b. causes a b \<longrightarrow> prior a b"
    "\<forall> e. \<not> prior e e"
  shows "prior calling pardon \<and> calling \<noteq> pardon"
  using assms by metis

lemma the_gloss_on_pauls_justified_reads_the_call_as_followed_by_remission_of_sins:
  fixes called justified forgiven :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "called disciple"
    "\<forall> p. called p \<longrightarrow> justified p"
    "\<forall> p. justified p \<longrightarrow> forgiven p"
  shows "justified disciple \<and> forgiven disciple"
  using assms by blast

lemma the_ungodlys_justification_and_adams_first_justice_share_a_terminus_but_have_different_origins:
  fixes conversion original :: "'c"
    and injustice justice innocent :: "'s"
    and source destination namedFor :: "'c \<Rightarrow> 's"
  assumes "source conversion = injustice"
    "destination conversion = justice"
    "\<forall> c. namedFor c = destination c"
    "source original = innocent \<and> destination original = justice"
    "innocent \<noteq> injustice"
  shows "(namedFor conversion = justice \<and> namedFor original = justice) \<and> source original \<noteq> source conversion"
proof -
  note c = justification_takes_its_name_from_the_terminus_reached[where origin=source and destination=destination and namedFor=namedFor and change=conversion and injustice=injustice and justice=justice, OF assms(1-3)]
  from c assms(3-5) show ?thesis by metis
qed

lemma the_possibility_of_a_neutral_initial_state_does_not_decide_what_restoration_after_an_offense_requires:
  fixes neutral :: "'s"
    and grace guilt attainedAfterOffense :: "'s \<Rightarrow> bool"
  assumes "\<not> guilt neutral \<and> \<not> grace neutral"
    "\<forall> s. \<not> guilt s \<longrightarrow> \<not> grace s \<longrightarrow> attainedAfterOffense s"
  shows "\<exists> s. attainedAfterOffense s \<and> \<not> grace s"
  using assms by blast

lemma simple_absence_of_hostility_differs_from_the_special_goodwill_required_to_remit_an_actual_offense:
  fixes neutral formerOffender :: "'p"
    and hostile pardoned hasFavor :: "'p \<Rightarrow> bool"
  assumes "\<not> hostile neutral \<and> \<not> hasFavor neutral"
    "pardoned formerOffender"
    "\<forall> p. pardoned p \<longrightarrow> hasFavor p"
  shows "(\<not> hostile neutral \<and> \<not> hasFavor neutral) \<and> hasFavor formerOffender \<and> \<not> (\<forall> p. \<not> hostile p \<longrightarrow> pardoned p)"
  using assms by blast

lemma the_psalms_nonimputation_would_exclude_an_interior_gift_only_if_divine_judgment_were_wholly_extrinsic:
  fixes disciple :: "'p"
    and notImputed noInteriorChange receivesGrace :: "'p \<Rightarrow> bool"
  assumes "notImputed disciple"
    "\<forall> p. notImputed p \<longrightarrow> noInteriorChange p"
    "\<forall> p. noInteriorChange p \<longrightarrow> \<not> receivesGrace p"
  shows "\<not> receivesGrace disciple"
  using assms by blast

lemma nonimputation_flows_from_a_divine_love_whose_restored_effect_is_present_in_the_person:
  fixes disciple :: "'p"
    and nonimputation fromLove restored :: "'p \<Rightarrow> bool"
  assumes "nonimputation disciple"
    "\<forall> p. nonimputation p \<longrightarrow> fromLove p"
    "\<forall> p. fromLove p \<longrightarrow> restored p"
  shows "fromLove disciple \<and> restored disciple"
  using assms by blast

lemma a_prodigal_act_excludes_a_concurrent_miserly_act_but_only_an_extra_premise_converts_that_cessation_to_pardon:
  fixes person :: "'p"
    and nowProdigal nowMiserly forgivenMiserliness :: "'p \<Rightarrow> bool"
  assumes "nowProdigal person"
    "\<forall> p. nowProdigal p \<longrightarrow> \<not> nowMiserly p"
    "\<forall> p. \<not> nowMiserly p \<longrightarrow> forgivenMiserliness p"
  shows "\<not> nowMiserly person \<and> forgivenMiserliness person"
  using assms by blast

lemma present_prodigality_can_coexist_with_liability_for_earlier_miserliness_after_the_earlier_action_has_ceased:
  fixes miserliness prodigality :: "'f"
    and actedNow guilty earlierUnforgiven :: "'f \<Rightarrow> bool"
  assumes "\<not> actedNow miserliness \<and> actedNow prodigality"
    "earlierUnforgiven miserliness"
    "\<forall> f. earlierUnforgiven f \<longrightarrow> guilty f"
    "\<forall> f. actedNow f \<longrightarrow> guilty f"
  shows "(guilty miserliness \<and> guilty prodigality) \<and> \<not> (\<forall> f. \<not> actedNow f \<longrightarrow> \<not> guilty f)"
  using assms by blast

lemma pauls_description_of_free_justification_by_grace_adds_the_giving_of_grace_to_the_remission_claim:
  fixes disciple :: "'p"
    and forgiven justified hasGift :: "'p \<Rightarrow> bool"
  assumes "forgiven disciple"
    "\<forall> p. forgiven p \<longrightarrow> justified p"
    "\<forall> p. justified p \<longrightarrow> hasGift p"
  shows "justified disciple \<and> hasGift disciple"
  using assms by blast

lemma restored_favor_can_change_the_person_who_is_forgiven_while_the_eternal_divine_act_is_unchanged:
  fixes disciple :: "'p"
    and forgiven reconciled restoredGift infusion :: "'p \<Rightarrow> bool"
    and divineActChanges :: "bool"
  assumes "forgiven disciple"
    "\<forall> p. forgiven p \<longrightarrow> reconciled p"
    "\<forall> p. reconciled p \<longrightarrow> restoredGift p"
    "\<forall> p. restoredGift p \<longrightarrow> infusion p"
    "\<not> divineActChanges"
  shows "(reconciled disciple \<and> infusion disciple) \<and> \<not> divineActChanges"
proof -
  note g = remission_of_guilt_requires_the_effect_of_renewed_favor[where forgiven=forgiven and reconciled=reconciled and restoredGift=restoredGift and infusion=infusion and a=disciple, OF assms(1-4)]
  from g assms(1,2,5) show ?thesis by blast
qed

lemma augustines_friend_is_a_witness_against_a_universal_requirement_of_present_awareness_in_every_reception:
  fixes friend :: "'p"
    and effective aware reaffirms :: "'p \<Rightarrow> bool"
  assumes "effective friend \<and> \<not> aware friend"
    "reaffirms friend"
  shows "(reaffirms friend \<and> \<not> aware friend) \<and> \<not> (\<forall> p. effective p \<longrightarrow> aware p)"
proof -
  note noUniversal = augustines_report_about_his_friend_supplies_a_counterexample_to_a_requirement_of_awareness_at_the_instant_of_reception[where friend=friend and receivedEffect=effective and awareAtTime=aware, OF assms(1)]
  from noUniversal assms show ?thesis by blast
qed

lemma the_person_who_previously_exercised_choice_can_be_considered_under_an_earlier_purpose_without_imposing_that_requirement_on_an_infant:
  fixes infant friend :: "'p"
    and onceCapable nowCapable earlierPurpose regeneratedInBaptism laterAccepts :: "'p \<Rightarrow> bool"
  assumes "\<not> onceCapable infant \<and> regeneratedInBaptism infant"
    "onceCapable friend \<and> \<not> nowCapable friend \<and> regeneratedInBaptism friend"
    "\<forall> p. onceCapable p \<longrightarrow> \<not> nowCapable p \<longrightarrow> regeneratedInBaptism p \<longrightarrow> earlierPurpose p"
    "laterAccepts friend"
  shows "(earlierPurpose friend \<and> laterAccepts friend) \<and> \<not> (\<forall> p. regeneratedInBaptism p \<longrightarrow> onceCapable p)"
  using assms by blast

lemma solomons_gift_in_a_dream_entails_justification_without_choice_only_by_transferring_the_conditions_of_wisdom_to_grace:
  fixes solomon :: "'p"
    and sleeping receivesWisdom receivesGrace :: "'p \<Rightarrow> bool"
  assumes "sleeping solomon \<and> receivesWisdom solomon"
    "\<forall> p. sleeping p \<longrightarrow> receivesWisdom p \<longrightarrow> receivesGrace p"
  shows "\<exists> p. sleeping p \<and> receivesGrace p"
  using assms by blast

lemma a_dream_announcing_an_earlier_desires_answer_and_a_prophetic_dream_with_choice_supply_two_different_readings_of_solomon:
  fixes solomon :: "'p"
    and announcedExistingDesire prophetic noNewGiftInNaturalSleep exercisesChoice :: "'p \<Rightarrow> bool"
  assumes "announcedExistingDesire solomon \<or> prophetic solomon"
    "\<forall> p. announcedExistingDesire p \<longrightarrow> noNewGiftInNaturalSleep p"
    "\<forall> p. prophetic p \<longrightarrow> exercisesChoice p"
  shows "noNewGiftInNaturalSleep solomon \<or> exercisesChoice solomon"
  using assms by blast

lemma the_same_divine_cause_of_infusion_and_conservation_need_not_impose_identical_conditions_on_the_two_effects:
  fixes first continued :: "'e"
    and withoutNewChoice :: "'e \<Rightarrow> bool"
    and causeOf :: "'e \<Rightarrow> 'e"
  assumes "withoutNewChoice continued"
    "causeOf first = causeOf continued"
    "\<forall> a b. causeOf a = causeOf b \<longrightarrow> withoutNewChoice b \<longrightarrow> withoutNewChoice a"
  shows "withoutNewChoice first"
  using assms by blast

lemma the_modes_of_initial_change_and_subsequent_preservation_explain_why_a_new_act_of_choice_is_required_differently:
  fixes infusion preservation :: "'e"
    and change requiresChoice receivesInfluence :: "'e \<Rightarrow> bool"
  assumes "change infusion"
    "\<forall> e. change e \<longrightarrow> requiresChoice e"
    "receivesInfluence preservation \<and> \<not> requiresChoice preservation"
  shows "requiresChoice infusion \<and> \<not> (\<forall> e. receivesInfluence e \<longrightarrow> requiresChoice e)"
  using assms by blast

lemma in_john_six_a_capable_learner_comes_to_god_through_assent_to_the_one_who_teaches:
  fixes learner :: "'p"
    and learns consents comes :: "'p \<Rightarrow> bool"
  assumes "learns learner"
    "\<forall> p. learns p \<longrightarrow> consents p"
    "\<forall> p. learns p \<longrightarrow> comes p"
  shows "consents learner \<and> comes learner"
  using assms by blast

lemma divine_motion_conforms_to_the_recipients_nature_so_the_capable_person_freely_accepts_while_being_moved:
  fixes disciple :: "'p"
    and justified capable moved accepts :: "'p \<Rightarrow> bool"
  assumes "justified disciple"
    "capable disciple"
    "\<forall> p. justified p \<longrightarrow> moved p"
    "\<forall> p. moved p \<longrightarrow> capable p \<longrightarrow> accepts p"
  shows "moved disciple \<and> accepts disciple"
proof -
  note free = a_capable_adult_is_moved_through_free_acceptance[where justified=justified and capableFree=capable and movedToJustice=moved and freeAcceptance=accepts and a=disciple, OF assms]
  from free assms(1,3) show ?thesis by blast
qed

end
