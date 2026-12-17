theory Public_Duties_And_The_Record_Of_An_Accusation_Disputed
  imports Accuser_Conscience_Discretion_And_Mercy_Disputed Justice_And_Accusation
begin

lemma the_objection_from_disqualification_supposes_that_losing_the_ability_to_perform_a_duty_benefits_the_offender:
  fixes disqualified benefitsFromFailure :: "'p \<Rightarrow> bool"
    and party :: "'p"
  assumes "disqualified party"
    "\<forall> p. disqualified p \<longrightarrow> benefitsFromFailure p"
  shows "benefitsFromFailure party"
  using assms by blast

lemma a_duty_of_charity_toward_every_person_does_not_select_the_same_procedural_act_in_every_relation:
  fixes owedLove mayAccuse :: "'p \<Rightarrow> bool"
    and superior :: "'p"
  assumes "\<forall> p. owedLove p"
    "\<not> mayAccuse superior"
  shows "\<not> (\<forall> p. owedLove p \<longrightarrow> mayAccuse p)"
  using assms by blast

lemma the_proverbs_objection_applies_the_duty_of_fidelity_to_a_confidence_entrusted_by_a_friend:
  fixes betraysFriend violatesFidelity permissible :: "'a \<Rightarrow> bool"
    and disclosure :: "'a"
  assumes "betraysFriend disclosure"
    "\<forall> a. betraysFriend a \<longrightarrow> violatesFidelity a"
    "\<forall> a. permissible a \<longrightarrow> \<not> violatesFidelity a"
  shows "\<not> permissible disclosure"
  using assms by blast

lemma leviticus_specifies_a_witness_with_relevant_knowledge_in_the_contrarys_argument:
  fixes knowsMatter withholds incursFault :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "knowsMatter witness"
    "withholds witness"
    "\<forall> p. knowsMatter p \<longrightarrow> withholds p \<longrightarrow> incursFault p"
  shows "incursFault witness"
  using assms by blast

lemma loss_of_capacity_to_perform_a_virtuous_act_can_itself_be_a_deprivation:
  fixes losesCapacity deprivedOfPerfection benefitsSimply :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "losesCapacity agent"
    "\<forall> p. losesCapacity p \<longrightarrow> deprivedOfPerfection p"
    "\<forall> p. deprivedOfPerfection p \<longrightarrow> \<not> benefitsSimply p"
  shows "\<not> benefitsSimply agent"
  using assms by blast

lemma standing_as_a_subordinate_does_not_alone_disqualify_a_suitable_person_acting_from_charity:
  fixes subordinate suitable charitable mayAccuse :: "'p \<Rightarrow> bool"
    and subject :: "'p"
  assumes "subordinate subject"
    "suitable subject"
    "charitable subject"
    "\<forall> p. suitable p \<longrightarrow> charitable p \<longrightarrow> mayAccuse p"
  shows "\<not> (\<forall> p. subordinate p \<longrightarrow> \<not> mayAccuse p)"
  using assms by blast

lemma the_relevant_end_distinguishes_harming_a_friend_from_disclosing_a_matter_for_the_common_good:
  fixes publiclyProvable absolutelySecret :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "publiclyProvable matter"
    "\<forall> c. absolutelySecret c \<longrightarrow> \<not> publiclyProvable c"
  shows "\<not> absolutelySecret matter"
  using assms by blast

lemma the_objection_from_present_speech_assumes_writing_serves_only_past_events:
  fixes pastAtOpening mustWrite :: "'c \<Rightarrow> bool"
    and presentCharge :: "'c"
  assumes "\<not> pastAtOpening presentCharge"
    "\<forall> c. mustWrite c \<longrightarrow> pastAtOpening c"
  shows "\<not> mustWrite presentCharge"
  using assms by blast

lemma the_absence_objection_depends_on_treating_communication_across_distance_as_writings_only_purpose:
  fixes absentParty needsWriting :: "'c \<Rightarrow> bool"
    and hearing :: "'c"
  assumes "\<not> absentParty hearing"
    "\<forall> c. needsWriting c \<longrightarrow> absentParty c"
  shows "\<not> needsWriting hearing"
  using assms by blast

lemma the_analogy_with_denunciation_only_transfers_a_recording_rule_if_the_relevant_procedures_match:
  fixes mustRecord :: "'c \<Rightarrow> bool"
    and denunciation accusation :: "'c"
  assumes "\<not> mustRecord denunciation"
    "mustRecord accusation \<longrightarrow> mustRecord denunciation"
  shows "\<not> mustRecord accusation"
  using assms by blast

lemma the_canon_cited_in_the_contrary_excludes_an_unrecorded_criminal_accusation_in_its_historical_setting:
  fixes received recorded :: "'c \<Rightarrow> bool"
    and charge :: "'c"
  assumes "\<forall> c. received c \<longrightarrow> recorded c"
    "\<not> recorded charge"
  shows "\<not> received charge"
  using assms by blast

lemma a_single_change_of_polarity_can_reverse_the_meaning_of_an_otherwise_identical_report:
  fixes subject :: 's
  shows "\<exists>affirmation denial :: 's \<times> bool.
     fst affirmation = subject \<and> fst denial = subject \<and> snd affirmation \<noteq> snd denial"
  by (rule exI[of _ "(subject, True)"], rule exI[of _ "(subject, False)"], simp)

lemma a_present_party_may_need_a_record_for_a_later_judgment_at_a_different_time:
  fixes presentAtHearing decidedLater needsRecord :: "'c \<Rightarrow> bool"
    and charge :: "'c"
  assumes "presentAtHearing charge"
    "decidedLater charge"
    "\<forall> c. decidedLater c \<longrightarrow> needsRecord c"
  shows "\<exists> c. presentAtHearing c \<and> needsRecord c"
  using assms by blast

lemma the_corrective_aim_explains_why_an_oral_denunciation_does_not_impose_the_accusers_burden_of_proof:
  fixes seeksAmendment assumesBurden penalAccusation :: "'c \<Rightarrow> bool"
    and denunciation :: "'c"
  assumes "seeksAmendment denunciation"
    "\<not> assumesBurden denunciation"
    "\<forall> c. penalAccusation c \<longrightarrow> assumesBurden c"
  shows "seeksAmendment denunciation \<and> \<not> penalAccusation denunciation"
  using assms by blast

end
