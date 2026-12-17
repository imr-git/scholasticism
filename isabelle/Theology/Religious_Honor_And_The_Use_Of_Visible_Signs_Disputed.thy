theory Religious_Honor_And_The_Use_Of_Visible_Signs_Disputed
  imports Given_Testimony_And_The_Conditions_Of_Swearing_Disputed
begin

lemma the_human_subject_of_a_dispute_excludes_a_religious_act_only_if_its_subject_alone_fixes_its_character:
  fixes concernsHumanDispute religiousAct :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "concernsHumanDispute oath"
    "\<forall> a. concernsHumanDispute a \<longrightarrow> \<not> religiousAct a"
  shows "\<not> religiousAct oath"
  using assms by blast

lemma the_absence_of_a_material_oblation_does_not_settle_whether_the_speaker_offers_reverence:
  fixes transfersProperty offersHonor :: "'a \<Rightarrow> bool"
    and appeal :: "'a"
  assumes "\<not> transfersProperty appeal"
    "offersHonor appeal"
  shows "\<not> (\<forall> a. offersHonor a \<longrightarrow> transfersProperty a)"
  using assms by blast

lemma the_objection_from_confirmation_as_an_end_needs_an_exclusion_of_any_simultaneous_expression_of_reverence:
  fixes confirmsClaim exhibitsReverence actOfReligion :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "confirmsClaim oath"
    "\<forall> a. confirmsClaim a \<longrightarrow> \<not> exhibitsReverence a"
    "\<forall> a. actOfReligion a \<longrightarrow> exhibitsReverence a"
  shows "\<not> actOfReligion oath"
  using assms by blast

lemma the_contrary_reads_swearing_in_deuteronomy_under_the_service_due_to_god:
  fixes underDivineService belongsToWorship :: "'a \<Rightarrow> bool"
    and namedOath :: "'a"
  assumes "underDivineService namedOath"
    "\<forall> a. underDivineService a \<longrightarrow> belongsToWorship a"
  shows "belongsToWorship namedOath"
  using assms by blast

lemma the_subject_of_testimony_and_the_witness_invoked_can_be_different_in_one_and_the_same_act:
  fixes humanSubject divineWitness religiousAct :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "humanSubject oath"
    "divineWitness oath"
    "\<forall> a. divineWitness a \<longrightarrow> religiousAct a"
  shows "\<exists> a. humanSubject a \<and> religiousAct a"
  using assms by blast

lemma calling_god_as_the_higher_witness_can_itself_render_honor:
  fixes appealsToGod acknowledgesSuperiorTruth exhibitsReverence :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "appealsToGod oath"
    "\<forall> a. appealsToGod a \<longrightarrow> acknowledgesSuperiorTruth a"
    "\<forall> a. acknowledgesSuperiorTruth a \<longrightarrow> exhibitsReverence a"
  shows "exhibitsReverence oath"
  using assms by (rule invoking_divine_testimony_acknowledges_superior_truth)

lemma certifying_a_neighbor_and_honoring_god_can_be_joint_aspects_of_one_undertaking:
  fixes certifiesNeighbor honorsGod :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "certifiesNeighbor oath"
    "honorsGod oath"
  shows "\<not> (\<forall> a. certifiesNeighbor a \<longrightarrow> \<not> honorsGod a)"
  using assms by blast

lemma the_analogy_from_vowing_needs_the_same_direction_of_reference_to_worship_in_swearing:
  fixes religiousAct confersWorshipOnWork :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "religiousAct oath"
    "\<forall> a. religiousAct a \<longrightarrow> confersWorshipOnWork a"
  shows "confersWorshipOnWork oath"
  using assms by blast

lemma valuing_the_honor_used_in_an_oath_does_not_make_every_instrumental_use_desirable_in_itself:
  fixes usesWorthyVeneration desirableForItself :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "usesWorthyVeneration oath"
    "\<forall> a. usesWorthyVeneration a \<longrightarrow> desirableForItself a"
  shows "desirableForItself oath"
  using assms by blast

lemma the_good_of_confirming_a_claim_does_not_alone_guarantee_a_need_for_each_proposed_confirmation:
  fixes suppliesConfirmation necessaryConfirmation :: "'a \<Rightarrow> bool"
    and furtherOath :: "'a"
  assumes "suppliesConfirmation furtherOath"
    "\<not> necessaryConfirmation furtherOath"
  shows "\<not> (\<forall> a. suppliesConfirmation a \<longrightarrow> necessaryConfirmation a)"
  using assms by blast

lemma the_warning_about_habitual_swearing_rules_out_seeking_oaths_for_their_own_sake:
  fixes needlessHabit exposesToFault shouldCultivate :: "'a \<Rightarrow> bool"
    and habit :: "'a"
  assumes "needlessHabit habit"
    "\<forall> a. needlessHabit a \<longrightarrow> exposesToFault a"
    "\<forall> a. needlessHabit a \<longrightarrow> exposesToFault a \<longrightarrow> \<not> shouldCultivate a"
  shows "\<not> shouldCultivate habit"
  using assms by blast

lemma ordering_a_work_to_worship_and_using_an_appeal_to_worship_to_confirm_a_work_have_opposite_directions:
  fixes work worship :: "'g"
  assumes "work \<noteq> worship"
  shows "(work, worship) \<noteq> (worship, work)"
  using assms by auto

lemma the_veneration_one_uses_can_differ_from_the_immediate_end_one_intends:
  fixes means immediateEnd :: "'a \<Rightarrow> 'g"
    and oath :: "'a"
    and divineHonor assurance :: "'g"
  assumes "means oath = divineHonor"
    "immediateEnd oath = assurance"
    "divineHonor \<noteq> assurance"
  shows "means oath \<noteq> immediateEnd oath"
  using assms by metis

lemma a_remedy_whose_worth_depends_on_its_use_can_be_good_in_need_and_improper_when_gratuitous:
  fixes usedAsRemedy lacksNeed appropriateUse :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "usedAsRemedy oath"
    "lacksNeed oath"
    "\<forall> a. usedAsRemedy a \<longrightarrow> appropriateUse a \<longrightarrow> \<not> lacksNeed a"
  shows "\<not> appropriateUse oath"
  using assms by (rule the_end_of_an_oath_limits_when_one_should_seek_it)

lemma jeromes_reading_of_matthew_lists_created_objects_without_settling_every_way_a_sign_may_be_used:
  fixes namedInMatthew creature prohibitedAsInvoked :: "'s \<Rightarrow> bool"
    and sign :: "'s"
  assumes "creature sign"
    "\<forall> s. creature s \<longrightarrow> namedInMatthew s"
    "\<forall> s. namedInMatthew s \<longrightarrow> prohibitedAsInvoked s"
  shows "prohibitedAsInvoked sign"
  using assms by blast

lemma penalizing_a_specified_clerical_practice_implies_fault_in_that_practice_under_the_objectors_legal_premise:
  fixes underCitedDiscipline culpable :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "underCitedDiscipline practice"
    "\<forall> a. underCitedDiscipline a \<longrightarrow> culpable a"
  shows "culpable practice"
  using assms by blast

lemma the_exclusion_of_creatures_from_divine_worship_addresses_the_recipient_of_worship:
  fixes createdSign namedInOath receivesDivineWorship :: "'s \<Rightarrow> bool"
    and object :: "'s"
  assumes "createdSign object"
    "\<forall> s. createdSign s \<longrightarrow> \<not> receivesDivineWorship s"
    "\<forall> s. namedInOath s \<longrightarrow> receivesDivineWorship s"
  shows "\<not> namedInOath object"
  using assms by blast

lemma the_cited_custom_of_swearing_upon_the_gospel_distinguishes_the_visible_sign_from_the_principal_witness:
  fixes manifests invokesThrough :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and principalWitness :: "'p \<Rightarrow> bool"
    and gospel :: "'s"
    and god :: "'p"
  assumes "manifests gospel god"
    "\<forall> s p. manifests s p \<longrightarrow> invokesThrough s p"
    "principalWitness god"
  shows "\<exists> p. invokesThrough gospel p \<and> principalWitness p"
  using assms by (rule an_oath_upon_the_gospel_can_refer_to_the_divine_witness)

lemma on_aquinass_reading_the_prohibition_turns_on_according_divine_reverence_to_the_creature_itself:
  fixes namesCreatedSign givesSignDivineHonor prohibitedByThisReading :: "'a \<Rightarrow> bool"
    and invocation :: "'a"
  assumes "namesCreatedSign invocation"
    "\<not> givesSignDivineHonor invocation"
    "\<forall> a. prohibitedByThisReading a \<longrightarrow> givesSignDivineHonor a"
  shows "namesCreatedSign invocation \<and> \<not> prohibitedByThisReading invocation"
  using assms by blast

lemma the_second_reply_applies_the_same_distinction_to_the_historical_canonical_censure:
  fixes namesCreatedSign givesSignDivineHonor censuredOnThisGround :: "'a \<Rightarrow> bool"
    and reference :: "'a"
  assumes "namesCreatedSign reference"
    "\<not> givesSignDivineHonor reference"
    "\<forall> a. censuredOnThisGround a \<longrightarrow> givesSignDivineHonor a"
  shows "namesCreatedSign reference \<and> \<not> censuredOnThisGround reference"
  using assms by (rule on_aquinass_reading_the_prohibition_turns_on_according_divine_reverence_to_the_creature_itself)

lemma the_testimony_invoked_determines_the_recipient_of_worship_independently_of_the_created_sign:
  fixes named :: "'s \<Rightarrow> bool"
    and receivesWorship :: "'p \<Rightarrow> bool"
    and sign :: "'s"
    and god other :: "'p"
  assumes "named sign"
    "\<forall> p. receivesWorship p \<longrightarrow> p = god"
    "other \<noteq> god"
  shows "named sign \<and> \<not> receivesWorship other"
  using assms by blast

end
