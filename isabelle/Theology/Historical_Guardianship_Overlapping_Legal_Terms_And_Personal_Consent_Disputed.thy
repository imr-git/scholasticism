theory Historical_Guardianship_Overlapping_Legal_Terms_And_Personal_Consent_Disputed
  imports The_Grading_Of_Acts_And_The_Judgment_Required_For_Imputation_In_Sleep_Disputed
begin

lemma being_unmarried_is_insufficient_to_identify_two_categories_when_one_has_an_additional_historical_status_condition:
  fixes unmarried withinGuardianship :: "'p \<Rightarrow> bool"
    and individual :: "'p"
  assumes "unmarried individual"
    "\<not> withinGuardianship individual"
  shows "\<not> (\<forall> p. unmarried p \<longrightarrow> withinGuardianship p)"
  using assms by blast

lemma ambroses_broader_use_of_stuprum_need_not_have_the_extension_of_the_canons_narrower_term:
  fixes broader strict :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "broader caseAtIssue \<and> \<not> strict caseAtIssue"
  shows "\<not> (\<forall> a. broader a \<longleftrightarrow> strict a)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=broader and narrowPolitical=strict and legislativeOffice=caseAtIssue, OF assms])

lemma a_historical_action_for_injury_does_not_make_injustice_the_only_possible_description_of_the_wrong:
  fixes sexualWrong legallyActionable :: "'a \<Rightarrow> bool"
    and double other :: "'a"
  assumes "sexualWrong double \<and> legallyActionable double"
    "sexualWrong other \<and> \<not> legallyActionable other"
  shows "(\<exists> a. sexualWrong a \<and> legallyActionable a) \<and> \<not> (\<forall> a. sexualWrong a \<longrightarrow> legallyActionable a)"
  by (rule accidentally_conjoined_species_can_diverge[where theft=sexualWrong and adulterousPurpose=legallyActionable and both=double and other=other, OF assms])

lemma the_strict_historical_category_depends_on_the_guardianship_and_added_injury_aquinas_assigns_to_it:
  fixes guarded addedInjury historicalClass :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "guarded act"
    "addedInjury act"
    "\<forall> a. guarded a \<longrightarrow> addedInjury a \<longrightarrow> historicalClass a"
  shows "historicalClass act"
  by (rule a_historical_social_condition_enters_the_authors_definition_of_stuprum[where withinGuardianship=guarded and includesSocialInjury=addedInjury and authorsStuprum=historicalClass and act=act, OF assms])

lemma absence_of_a_marriage_bond_does_not_entail_absence_of_every_status_a_medieval_institution_considered_relevant:
  fixes married guarded :: "'p \<Rightarrow> bool"
    and individual :: "'p"
  assumes "\<not> married individual"
    "guarded individual"
  shows "\<not> (\<forall> p. \<not> married p \<longrightarrow> \<not> guarded p)"
  using assms by blast

lemma ambroses_rebuke_treats_marital_fidelity_as_a_claim_on_the_husband_as_well_as_the_wife:
  fixes boundToFidelity owesFidelity :: "'p \<Rightarrow> bool"
    and husband wife :: "'p"
  assumes "boundToFidelity husband \<and> boundToFidelity wife"
    "\<forall> p. boundToFidelity p \<longrightarrow> owesFidelity p"
  shows "owesFidelity husband \<and> owesFidelity wife"
  using assms by blast

lemma the_medieval_argument_identifies_an_injury_to_the_woman_herself_even_when_it_also_asserts_a_distinct_guardians_claim:
  fixes injured owedReparation :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and incident :: "'a"
    and person guardian :: "'p"
  assumes "person \<noteq> guardian"
    "injured incident person \<and> injured incident guardian"
    "\<forall> a p. injured a p \<longrightarrow> owedReparation a p"
  shows "person \<noteq> guardian \<and> owedReparation incident person \<and> owedReparation incident guardian"
  using assms by blast

lemma isidores_pairing_of_raptus_and_stuprum_can_be_explained_by_intersection_without_identity: "(\<exists>x :: historical_case_features. forcible_taking x \<and> guarded_status_violation x) \<and> (\<exists>x :: historical_case_features. forcible_taking x \<and> \<not> guarded_status_violation x)"
  using the_two_historical_categories_overlap_without_being_identical by blast

lemma calling_coercion_incidental_to_a_sought_pleasure_does_not_remove_the_wrong_of_coercion:
  fixes seeksPleasure coercive unjust :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "seeksPleasure act"
    "coercive act"
    "\<forall> a. coercive a \<longrightarrow> unjust a"
  shows "seeksPleasure act \<and> unjust act"
  using assms by blast

lemma an_impediment_to_contracting_a_future_marriage_and_the_status_of_an_existing_union_are_distinct_legal_questions:
  fixes prohibitedToContract voidAfterContract :: "'a \<Rightarrow> bool"
    and exampleCase :: "'a"
  assumes "prohibitedToContract exampleCase"
    "\<not> voidAfterContract exampleCase"
  shows "\<not> (\<forall> a. prohibitedToContract a \<longrightarrow> voidAfterContract a)"
  using assms by blast

lemma a_preexisting_betrothal_does_not_make_the_infliction_of_violence_innocent:
  fixes betrothed coercive wrongful :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "betrothed act"
    "coercive act"
    "\<forall> a. coercive a \<longrightarrow> wrongful a"
  shows "betrothed act \<and> wrongful act"
  using assms by blast

lemma the_contrary_uses_isidores_moral_classification_of_the_act_without_transferring_it_to_the_person_harmed:
  fixes inflictedOn consent choseContraryAct :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and assault :: "'a"
    and person :: "'p"
  assumes "inflictedOn assault person"
    "\<not> consent assault person"
    "\<forall> a p. choseContraryAct a p \<longrightarrow> consent a p"
  shows "inflictedOn assault person \<and> \<not> choseContraryAct assault person"
  by (rule an_assault_without_the_persons_consent_cannot_make_the_person_morally_responsible_for_the_assailants_act[where inflictedOn=inflictedOn and consentedTo=consent and losesChastityBy=choseContraryAct and assault=assault and person=person, OF assms])

lemma an_instance_of_raptus_without_stuprum_and_an_instance_of_stuprum_without_raptus_block_identifying_their_extensions: "(\<exists>x :: historical_case_features. forcible_taking x \<and> \<not> guarded_status_violation x) \<and> (\<exists>x :: historical_case_features. \<not> forcible_taking x \<and> guarded_status_violation x)"
  by (rule conjunct2[OF the_two_historical_categories_overlap_without_being_identical])

lemma an_agents_choice_to_inflict_violence_can_reveal_the_disorder_of_a_deliberately_pursued_end:
  fixes choosesViolenceForEnd setsDesireAboveJustice wrongful :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "choosesViolenceForEnd act"
    "\<forall> a. choosesViolenceForEnd a \<longrightarrow> setsDesireAboveJustice a"
    "\<forall> a. setsDesireAboveJustice a \<longrightarrow> wrongful a"
  shows "wrongful act"
  using assms by blast

lemma a_medieval_canonical_obstacle_to_contracting_and_a_judgment_about_the_existing_bond_can_have_different_truth_values:
  fixes prohibitedToContract recognizedAfterContract :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "prohibitedToContract caseAtIssue"
    "recognizedAfterContract caseAtIssue"
  shows "\<not> (\<forall> a. prohibitedToContract a \<longrightarrow> \<not> recognizedAfterContract a)"
  using assms by blast

lemma an_exemption_from_a_particular_historical_charge_does_not_excuse_the_use_of_force:
  fixes coveredByHistoricalCharge coercive wrongful :: "'a \<Rightarrow> bool"
    and incident :: "'a"
  assumes "\<not> coveredByHistoricalCharge incident"
    "coercive incident"
    "\<forall> a. coercive a \<longrightarrow> wrongful a"
  shows "\<not> coveredByHistoricalCharge incident \<and> wrongful incident"
  using assms by blast

end
