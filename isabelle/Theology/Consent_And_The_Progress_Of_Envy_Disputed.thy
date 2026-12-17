theory Consent_And_The_Progress_Of_Envy_Disputed
  imports Comparison_Emulation_And_Envy_Disputed
begin

lemma the_objectors_appeal_to_augustine_excludes_mortal_fault_for_a_movement_confined_to_sense:
  fixes limitedToSense rationalConsent mortal :: "'a \<Rightarrow> bool"
    and initialSorrow :: "'a"
  assumes "limitedToSense initialSorrow"
    "\<forall> a. limitedToSense a \<longrightarrow> \<not> rationalConsent a"
    "\<forall> a. mortal a \<longrightarrow> rationalConsent a"
  shows "\<not> mortal initialSorrow"
  using assms by blast

lemma augustines_observation_of_a_nursing_child_counts_against_an_unrestricted_claim_about_every_envious_movement:
  fixes jealousMovement mortal :: "'a \<Rightarrow> bool"
    and infantsReaction :: "'a"
  assumes "jealousMovement infantsReaction"
    "\<not> mortal infantsReaction"
  shows "\<not> (\<forall> a. jealousMovement a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_objection_from_nemesis_requires_the_opposition_to_a_passion_to_exhaust_every_other_opposition:
  fixes mortal opposedToVirtue opposedToNemesis :: "'a \<Rightarrow> bool"
    and envy :: "'a"
  assumes "opposedToNemesis envy"
    "\<forall> a. opposedToNemesis a \<longrightarrow> \<not> opposedToVirtue a"
    "\<forall> a. mortal a \<longrightarrow> opposedToVirtue a"
  shows "\<not> mortal envy"
  using assms by blast

lemma the_opposing_argument_reads_the_death_of_the_little_one_in_job_in_a_spiritual_sense:
  fixes causesSpiritualDeath mortal :: "'a \<Rightarrow> bool"
    and envy :: "'a"
  assumes "causesSpiritualDeath envy"
    "\<forall> a. causesSpiritualDeath a \<longrightarrow> mortal a"
  shows "mortal envy"
  using assms by blast

lemma the_sensible_beginning_of_envious_sorrow_is_incomplete_under_the_criterion_of_rational_consent:
  fixes grieves consents completeEnvy :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "grieves movement"
    "\<not> consents movement"
    "\<forall> a. completeEnvy a \<longrightarrow> consents a"
  shows "grieves movement \<and> \<not> completeEnvy movement"
  using assms by (rule the_first_movement_of_reluctance_can_lack_consent)

lemma the_childs_movement_falls_under_the_preceding_reply_when_the_use_of_reason_is_absent:
  fixes grieves usesReason consents completeEnvy :: "'a \<Rightarrow> bool"
    and childhood :: "'a"
  assumes "grieves childhood"
    "\<not> usesReason childhood"
    "\<forall> a. consents a \<longrightarrow> usesReason a"
    "\<forall> a. completeEnvy a \<longrightarrow> consents a"
  shows "grieves childhood \<and> \<not> completeEnvy childhood"
proof (rule the_sensible_beginning_of_envious_sorrow_is_incomplete_under_the_criterion_of_rational_consent[where consents=consents])
  show "grieves childhood" using assms(1) .
  show "\<not> consents childhood" using assms(2,3) by blast
  show "\<forall>a. completeEnvy a \<longrightarrow> consents a" using assms(4) .
qed

lemma the_principal_objects_of_misericordia_and_envy_differ_even_when_the_sorrow_is_for_the_same_neighbor:
  fixes primaryObject :: "'a \<Rightarrow> 'g"
    and envy mercy :: "'a"
    and neighborsGain neighborsMisery :: "'g"
  assumes "primaryObject envy = neighborsGain"
    "primaryObject mercy = neighborsMisery"
    "neighborsGain \<noteq> neighborsMisery"
  shows "envy \<noteq> mercy"
  using assms by metis

lemma the_objection_from_vainglory_excludes_being_both_a_daughter_and_a_source:
  fixes generates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and vainglory envy :: "'v"
  assumes "generates vainglory envy"
    "\<forall> x y. generates x y \<longrightarrow> \<not> capital y"
  shows "\<not> capital envy"
  using assms by blast

lemma the_objection_from_gregorys_description_compares_gravity_where_the_definition_requires_a_source_of_acts:
  fixes worse :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and envy :: "'v"
  assumes "\<forall> v. capital v \<longrightarrow> (\<exists> w. worse w v)"
    "\<forall> v. \<not> worse v envy"
  shows "\<not> capital envy"
  using assms by blast

lemma identifying_grief_over_prosperity_with_envy_would_keep_it_from_being_a_distinct_daughter:
  fixes daughter :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy griefAtProsperity :: "'v"
  assumes "griefAtProsperity = envy"
    "\<forall> x y. daughter x y \<longrightarrow> x \<noteq> y"
  shows "\<not> daughter envy griefAtProsperity"
  using assms by metis

lemma gregorys_listing_of_envy_and_its_offspring_gives_the_opposing_authority_an_instance:
  fixes capital :: "'v \<Rightarrow> bool"
    and produces :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy hatred :: "'v"
  assumes "capital envy"
    "produces envy hatred"
  shows "\<exists> v. capital v \<and> (\<exists> w. produces v w)"
  using assms by blast

lemma a_middle_term_in_the_genealogy_of_vices_can_both_be_produced_and_act_as_a_source:
  fixes produces :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and weighsDown :: "'v \<Rightarrow> bool"
    and seeksEscape :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and motivates :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and vainglory envy :: "'v"
    and act :: "'a"
  assumes "produces vainglory envy"
    "weighsDown envy"
    "seeksEscape act envy"
    "\<forall> v a. weighsDown v \<longrightarrow> seeksEscape a v \<longrightarrow> motivates v a"
  shows "produces vainglory envy \<and> (\<exists> a. motivates envy a)"
proof (rule conjI)
  show "produces vainglory envy" using assms(1) .
  from assms(2-4) show "\<exists>a. motivates envy a" by (rule envy_can_generate_actions_aimed_at_escaping_its_sorrow)
qed

lemma a_grave_specific_case_of_envy_does_not_make_every_instance_envy_at_the_work_of_grace:
  fixes resentsNeighborsGood resentsGrowthOfGrace graveInThisWay :: "'a \<Rightarrow> bool"
    and spiritualEnvy ordinaryRivalry :: "'a"
  assumes "resentsGrowthOfGrace spiritualEnvy"
    "\<forall> a. resentsGrowthOfGrace a \<longrightarrow> graveInThisWay a"
    "resentsNeighborsGood ordinaryRivalry"
    "\<not> resentsGrowthOfGrace ordinaryRivalry"
  shows "graveInThisWay spiritualEnvy \<and> \<not> (\<forall> a. resentsNeighborsGood a \<longrightarrow> resentsGrowthOfGrace a)"
  using assms by blast

datatype envious_response = EnvyWhispering | EnvyDetraction | EnvyRejoicing | EnvyGrief | EnvyHatred
datatype phase_of_envy = EnvyBeginning | EnvyIntermediate | EnvyEnd

fun phase_of_envious_response :: "envious_response \<Rightarrow> phase_of_envy" where
  "phase_of_envious_response EnvyWhispering = EnvyBeginning" |
  "phase_of_envious_response EnvyDetraction = EnvyBeginning" |
  "phase_of_envious_response EnvyRejoicing = EnvyIntermediate" |
  "phase_of_envious_response EnvyGrief = EnvyIntermediate" |
  "phase_of_envious_response EnvyHatred = EnvyEnd"

lemma the_five_daughters_of_envy_separate_into_two_beginnings_two_intermediate_outcomes_and_one_end:
  "(phase_of_envious_response r = EnvyBeginning \<longleftrightarrow> r = EnvyWhispering \<or> r = EnvyDetraction) \<and>
   (phase_of_envious_response r = EnvyIntermediate \<longleftrightarrow> r = EnvyRejoicing \<or> r = EnvyGrief) \<and>
   (phase_of_envious_response r = EnvyEnd \<longleftrightarrow> r = EnvyHatred)"
  by (cases r) simp_all

end
