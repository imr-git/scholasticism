theory What_A_Deed_Professes_And_What_A_Penalty_Shows_Disputed
  imports Appeal_In_Need_And_The_Grounds_For_Asking_A_Sign_Disputed
begin

lemma a_doubt_contrary_to_faith_can_origin_a_deed_that_is_also_contrary_to_religion:
  fixes arisesFromDoubt outwardIrreverence :: "'a \<Rightarrow> bool"
    and demand :: "'a"
  assumes "arisesFromDoubt demand"
    "outwardIrreverence demand"
  shows "\<not> (\<forall> a. arisesFromDoubt a \<longrightarrow> \<not> outwardIrreverence a)"
  using assms by blast

lemma a_presumptuous_motive_may_lead_to_an_irreverent_way_of_praying:
  fixes arisesFromPresumption irreverentPrayer :: "'a \<Rightarrow> bool"
    and unpreparedPetition :: "'a"
  assumes "arisesFromPresumption unpreparedPetition"
    "irreverentPrayer unpreparedPetition"
  shows "\<exists> a. arisesFromPresumption a \<and> irreverentPrayer a"
  using assms by blast

lemma the_psalm_glosss_deceptive_request_tests_an_identification_of_the_immediate_object_with_deceit:
  fixes deceitful opposedToTruth :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "deceitful request"
    "\<forall> a. deceitful a \<longrightarrow> opposedToTruth a"
  shows "opposedToTruth request"
  using assms by blast

lemma an_improper_request_opposes_religion_insofar_as_it_directly_violates_the_reverence_of_petition:
  fixes putsDivineExcellenceOnTrial irreverent opposesReligion :: "'a \<Rightarrow> bool"
    and demand :: "'a"
  assumes "putsDivineExcellenceOnTrial demand"
    "\<forall> a. putsDivineExcellenceOnTrial a \<longrightarrow> irreverent a"
    "\<forall> a. irreverent a \<longrightarrow> opposesReligion a"
  shows "opposesReligion demand"
  using assms by (rule putting_divine_excellence_on_trial_conflicts_with_reverence)

lemma an_outward_manifestation_of_doubt_can_be_judged_by_the_reverence_it_withholds:
  fixes proceedsFromDoubt expressesIrreverence againstReligion :: "'a \<Rightarrow> bool"
    and test :: "'a"
  assumes "proceedsFromDoubt test"
    "expressesIrreverence test"
    "\<forall> a. expressesIrreverence a \<longrightarrow> againstReligion a"
  shows "proceedsFromDoubt test \<and> againstReligion test"
  using assms by blast

lemma negligent_preparation_can_express_presumption_and_irreverence_under_two_different_descriptions:
  fixes neglectsDuePreparation presumes irreverent :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "neglectsDuePreparation prayer"
    "presumes prayer"
    "\<forall> a. neglectsDuePreparation a \<longrightarrow> presumes a \<longrightarrow> irreverent a"
  shows "presumes prayer \<and> irreverent prayer"
  using assms by blast

lemma the_human_observer_can_be_deceived_without_god_being_the_person_deceived:
  fixes deceivedByAppearance :: "'p \<Rightarrow> bool"
    and neighbor god :: "'p"
  assumes "deceivedByAppearance neighbor"
    "\<not> deceivedByAppearance god"
  shows "neighbor \<noteq> god \<and> \<not> (\<forall> p. deceivedByAppearance p)"
  using assms by auto

lemma ranking_faults_by_punishment_requires_the_observed_penalty_to_exhaust_the_relevant_comparison:
  fixes higherRecordedPenalty graverFault :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and trial idolatry :: "'a"
  assumes "higherRecordedPenalty trial idolatry"
    "\<forall> a b. higherRecordedPenalty a b \<longrightarrow> graverFault a b"
  shows "graverFault trial idolatry"
  using assms by blast

lemma the_inference_from_less_outward_similarity_to_greater_opposition_requires_an_ordering_by_appearance:
  fixes lessResemblance moreOpposed :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and test improperCult :: "'a"
  assumes "lessResemblance test improperCult"
    "\<forall> a b. lessResemblance a b \<longrightarrow> moreOpposed a b"
  shows "moreOpposed test improperCult"
  using assms by blast

lemma the_analogy_with_parental_honor_requires_the_same_exclusivity_as_the_divine_honor_under_discussion:
  fixes receivesParentalHonor dueDivineHonor :: "'p \<Rightarrow> bool"
    and parent :: "'p"
  assumes "receivesParentalHonor parent"
    "\<not> dueDivineHonor parent"
  shows "\<not> (\<forall> p. receivesParentalHonor p \<longrightarrow> dueDivineHonor p)"
  using assms by blast

lemma the_gloss_on_deuteronomy_orders_the_act_by_the_transfer_of_the_creators_distinctive_honor:
  fixes transfersCreatorsHonor repudiatesUniqueHonor :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "transfersCreatorsHonor act"
    "\<forall> a. transfersCreatorsHonor a \<longrightarrow> repudiatesUniqueHonor a"
  shows "\<exists> a. transfersCreatorsHonor a \<and> repudiatesUniqueHonor a"
  using assms by blast

lemma a_recorded_temporal_penalty_need_not_be_the_complete_penalty_in_the_period_comparison:
  fixes recordedPenaltyExhaustive furtherVisitation :: "'a \<Rightarrow> bool"
    and goldenCalfEpisode :: "'a"
  assumes "furtherVisitation goldenCalfEpisode"
    "\<forall> a. furtherVisitation a \<longrightarrow> \<not> recordedPenaltyExhaustive a"
  shows "\<not> recordedPenaltyExhaustive goldenCalfEpisode"
  using assms by blast

lemma the_comparison_by_the_acts_end_differs_from_its_resemblance_at_the_level_of_external_performance:
  fixes manifestsSettledError manifestsDoubt :: "'a \<Rightarrow> bool"
    and furtherFromReverence graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and improperCult trial :: "'a"
  assumes "manifestsSettledError improperCult"
    "manifestsDoubt trial"
    "\<forall> a b. manifestsSettledError a \<longrightarrow> manifestsDoubt b \<longrightarrow> furtherFromReverence a b"
    "\<forall> a b. furtherFromReverence a b \<longrightarrow> graver a b"
  shows "graver improperCult trial"
  using assms by (rule professing_contrary_error_and_professing_doubt_differ_in_gravity)

lemma honor_shareable_among_parents_differs_from_an_honor_reserved_to_one_recipient:
  fixes dueParentalHonor dueDivineHonor :: "'p \<Rightarrow> bool"
    and father mother god :: "'p"
  assumes "dueParentalHonor father \<and> dueParentalHonor mother"
    "father \<noteq> mother"
    "\<forall> p. dueDivineHonor p \<longrightarrow> p = god"
  shows "(\<exists> p q. dueParentalHonor p \<and> dueParentalHonor q \<and> p \<noteq> q) \<and> (\<forall> p q. dueDivineHonor p \<longrightarrow> dueDivineHonor q \<longrightarrow> p = q)"
  using assms by metis

end
