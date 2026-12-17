theory Liberty_Of_Movement_And_The_Reach_Of_An_Injury_Disputed
  imports Bodily_Integrity_Correction_And_Household_Authority_Disputed
begin

lemma bodily_integrity_does_not_entail_liberty_of_movement_in_the_objectors_concern_about_confinement:
  fixes physicalIntegrity freeMovement :: "'p \<Rightarrow> bool"
    and detained :: "'p"
  assumes "physicalIntegrity detained"
    "\<not> freeMovement detained"
  shows "\<not> (\<forall> p. physicalIntegrity p \<longrightarrow> freeMovement p)"
  using assms by (rule loss_of_freedom_of_movement_is_a_distinct_bodily_deprivation)

lemma understanding_sirach_on_human_choice_as_an_unrestricted_ban_on_external_constraint_requires_an_additional_normative_premise:
  fixes canDeliberate protectedFromEveryConstraint :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "canDeliberate person"
    "\<forall> p. canDeliberate p \<longrightarrow> protectedFromEveryConstraint p"
  shows "protectedFromEveryConstraint person"
  using assms by blast

lemma a_duty_to_prevent_a_wrong_does_not_in_itself_give_every_person_general_public_jurisdiction:
  fixes holdsPublicTrust entitledByOffice :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "\<not> holdsPublicTrust privatePerson"
    "\<forall> p. entitledByOffice p \<longrightarrow> holdsPublicTrust p"
  shows "\<not> entitledByOffice privatePerson"
  using assms by (rule care_for_a_community_does_not_belong_to_every_private_person_as_an_office)

lemma the_leviticus_narrative_provides_a_particular_instance_in_the_historical_legal_text_cited_by_aquinas:
  fixes inNarrative concernsCustody :: "'c \<Rightarrow> bool"
    and citedCase :: "'c"
  assumes "inNarrative citedCase \<and> concernsCustody citedCase"
  shows "\<not> (\<forall> c. inNarrative c \<longrightarrow> \<not> concernsCustody c)"
  using assms by blast

lemma aquinas_distinguishes_the_capacity_for_free_choice_from_the_unrestricted_continuance_of_every_external_liberty:
  fixes deliberates movesFreely :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "deliberates person \<and> \<not> movesFreely person"
  shows "\<not> (\<forall> p. deliberates p \<longrightarrow> movesFreely p)"
  using assms by blast

lemma the_reference_to_job_is_consistent_with_leaving_some_acts_unimpeded_and_frustrating_others:
  fixes planned carriedOut :: "'a \<Rightarrow> bool"
    and frustrated permitted :: "'a"
  assumes "planned frustrated \<and> \<not> carriedOut frustrated"
    "planned permitted \<and> carriedOut permitted"
  shows "(\<exists> a. planned a \<and> carriedOut a) \<and> \<not> (\<forall> a. planned a \<longrightarrow> carriedOut a)"
  using assms by blast

lemma authority_over_a_single_immediate_situation_does_not_entail_general_control_of_another_persons_activities:
  fixes authorized :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and limited generalRestriction :: "'a"
  assumes "authorized person limited"
    "\<not> authorized person generalRestriction"
  shows "authorized person limited \<and> \<not> (\<forall> a. authorized person a)"
  using assms by blast

lemma lesser_indirect_harm_to_one_person_does_not_answer_the_separate_question_of_harm_to_a_second_person:
  fixes loss :: "'p \<Rightarrow> 'a \<Rightarrow> nat"
    and relative :: "'p"
    and direct indirect :: "'a"
  assumes "loss relative indirect < loss relative direct"
  shows "\<not> (loss relative direct \<le> loss relative indirect)"
  using assms by arith

lemma a_person_without_a_family_protector_can_suffer_a_serious_wrong_on_grounds_independent_of_the_number_of_relatives_affected:
  fixes lacksProtector exposedToSeriousLoss :: "'p \<Rightarrow> bool"
    and orphan :: "'p"
  assumes "lacksProtector orphan \<and> exposedToSeriousLoss orphan"
  shows "\<not> (\<forall> p. lacksProtector p \<longrightarrow> \<not> exposedToSeriousLoss p)"
  using assms by blast

lemma the_distinct_wills_of_two_related_people_can_differ_about_one_occurrence:
  fixes consents :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'p"
    and event :: "'a"
  assumes "consents first event"
    "\<not> consents second event"
  shows "first \<noteq> second"
  using assms by metis

lemma the_deuteronomy_image_extends_the_injury_of_lost_children_to_the_parent_who_witnesses_the_loss:
  fixes injuredBy :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person relative :: "'p"
    and event :: "'a"
  assumes "injuredBy person event"
    "injuredBy relative event"
    "person \<noteq> relative"
  shows "\<exists> p q. injuredBy p event \<and> injuredBy q event \<and> p \<noteq> q"
  using assms by (rule an_injury_can_reach_a_second_person_through_a_relationship)

lemma a_positive_relational_loss_adds_to_an_immediate_loss_even_when_the_relational_loss_is_smaller:
  fixes immediate relational :: nat
  assumes "0 < relational" "relational < immediate"
  shows "relational < immediate \<and> immediate < immediate + relational" using assms by arith

lemma loss_of_available_relief_can_make_an_injury_more_burdensome_for_someone_without_a_protector:
  fixes lacksRelief bearsUnrelievedBurden :: "'p \<Rightarrow> bool"
    and vulnerable :: "'p"
  assumes "lacksRelief vulnerable"
    "\<forall> p. lacksRelief p \<longrightarrow> bearsUnrelievedBurden p"
  shows "bearsUnrelievedBurden vulnerable"
  using assms by blast

lemma the_consent_of_one_person_does_not_supply_the_consent_of_another_distinct_person_in_the_same_event:
  fixes consents :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'p"
    and event :: "'a"
  assumes "consents first event"
    "\<not> consents second event"
  shows "\<not> (\<forall> p. consents first event \<longrightarrow> consents p event)"
  using assms by blast

end
