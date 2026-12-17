theory Public_Judgment_And_The_Limits_Of_Ecclesial_Office_Disputed
  imports Providence_Life_And_The_Scope_Of_Penal_Analogies_Disputed
begin

lemma the_objection_from_exodus_treats_a_narrated_commission_as_if_it_were_ordinary_private_authority:
  fixes underNarratedCommission holdsOrdinaryPrerogative :: "'p \<Rightarrow> bool"
    and participant :: "'p"
  assumes "underNarratedCommission participant"
    "\<forall> p. underNarratedCommission p \<longrightarrow> holdsOrdinaryPrerogative p"
  shows "holdsOrdinaryPrerogative participant"
  using assms by blast

lemma the_comparison_to_an_animal_would_transfer_a_moral_rule_only_if_analogy_of_conduct_entails_identity_of_kind:
  fixes kind :: "'b \<Rightarrow> 'k"
    and comparedByConduct :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and person animal :: "'b"
  assumes "comparedByConduct person animal"
    "kind person \<noteq> kind animal"
  shows "comparedByConduct person animal \<and> person \<noteq> animal"
  using assms by (rule an_analogical_reference_to_beasts_does_not_change_a_persons_natural_kind)

lemma an_act_described_as_serving_a_common_good_does_not_acquire_a_private_commission_from_the_description_alone:
  fixes servesCommonGood privatelyCommissioned :: "'a \<Rightarrow> bool"
    and proposedAct :: "'a"
  assumes "servesCommonGood proposedAct"
    "\<forall> a. servesCommonGood a \<longrightarrow> privatelyCommissioned a"
  shows "privatelyCommissioned proposedAct"
  using assms by blast

lemma augustines_condemnation_of_usurpation_excludes_an_uncommissioned_private_claim_to_penal_office:
  fixes holdsPublicTrust entitledByOffice :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "\<not> holdsPublicTrust privatePerson"
    "\<forall> p. entitledByOffice p \<longrightarrow> holdsPublicTrust p"
  shows "\<not> entitledByOffice privatePerson"
  using assms by (rule care_for_a_community_does_not_belong_to_every_private_person_as_an_office)

lemma attributing_an_act_to_the_authority_named_by_a_narrative_does_not_make_its_minister_the_original_source_of_that_authority:
  fixes namedMinister sourceOfCommission :: "'p \<Rightarrow> bool"
    and participant :: "'p"
  assumes "namedMinister participant"
    "\<not> sourceOfCommission participant"
  shows "\<not> (\<forall> p. namedMinister p \<longrightarrow> sourceOfCommission p)"
  using assms by blast

lemma a_moral_accusation_does_not_change_the_natural_kind_shared_by_the_accused_and_another_person:
  fixes humanNature :: "'p \<Rightarrow> 'k"
    and accused comparison :: "'p"
    and commonKind :: "'k"
  assumes "humanNature accused = commonKind"
    "humanNature comparison = commonKind"
  shows "humanNature accused = humanNature comparison"
  using assms by metis

lemma a_statement_of_private_concern_for_the_common_good_does_not_confer_authority_to_bind_others:
  fixes statesTruth canBind holdsOffice :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "statesTruth privatePerson"
    "\<not> holdsOffice privatePerson"
    "\<forall> p. canBind p \<longrightarrow> holdsOffice p"
  shows "statesTruth privatePerson \<and> \<not> canBind privatePerson"
  using assms by (rule truth_in_the_content_of_a_statement_does_not_give_its_speaker_the_authority_to_bind_another_person)

lemma the_objection_from_scriptural_exemplars_requires_undifferentiated_imitation_across_offices_and_covenants:
  fixes narratedOfExemplar belongsToLaterOffice :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "narratedOfExemplar episode"
    "\<forall> e. narratedOfExemplar e \<longrightarrow> belongsToLaterOffice e"
  shows "belongsToLaterOffice episode"
  using assms by blast

lemma priority_of_a_spiritual_end_over_a_temporal_end_does_not_itself_include_all_the_functions_of_temporal_office:
  fixes temporalFunction spiritualFunction :: "'f \<Rightarrow> bool"
    and civilTask :: "'f"
  assumes "temporalFunction civilTask"
    "\<not> spiritualFunction civilTask"
  shows "\<not> (\<forall> f. temporalFunction f \<longrightarrow> spiritualFunction f)"
  using assms by blast

lemma holding_a_civil_title_would_make_every_personal_exercise_part_of_clerical_office_only_under_an_unqualified_inheritance_rule:
  fixes holdsCivilTitle :: "'p \<Rightarrow> bool"
    and attachedToTitle :: "'f \<Rightarrow> bool"
    and personallyExercises :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and prelate :: "'p"
    and civilTask :: "'f"
  assumes "holdsCivilTitle prelate"
    "attachedToTitle civilTask"
    "\<forall> p f. holdsCivilTitle p \<longrightarrow> attachedToTitle f \<longrightarrow> personallyExercises p f"
  shows "personallyExercises prelate civilTask"
  using assms by blast

lemma first_timothys_description_of_the_bishop_excludes_violent_conduct_from_the_office_norm_under_discussion:
  fixes bishopCalledToRestraint contraryToRestraint conformsToOffice :: "'p \<Rightarrow> bool"
    and prelate :: "'p"
  assumes "bishopCalledToRestraint prelate"
    "contraryToRestraint prelate"
    "\<forall> p. bishopCalledToRestraint p \<longrightarrow> conformsToOffice p \<longrightarrow> \<not> contraryToRestraint p"
  shows "\<not> conformsToOffice prelate"
  using assms by blast

lemma imitation_of_christ_in_altar_ministry_is_specified_by_the_exemplar_represented_in_that_ministry:
  fixes ministersAtAltar representsPassion calledToNonretaliation :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "ministersAtAltar minister"
    "\<forall> p. ministersAtAltar p \<longrightarrow> representsPassion p"
    "\<forall> p. representsPassion p \<longrightarrow> calledToNonretaliation p"
  shows "calledToNonretaliation minister"
  using assms by (rule imitation_of_christs_nonretaliation_shapes_the_ministry_of_the_altar)

lemma the_spiritual_end_of_ministry_can_limit_its_proper_functions_despite_its_rank_in_aquinas_account:
  fixes assignedToMinistry suitedToSpiritualEnd :: "'f \<Rightarrow> bool"
    and temporalFunction :: "'f"
  assumes "\<forall> f. assignedToMinistry f \<longrightarrow> suitedToSpiritualEnd f"
    "\<not> suitedToSpiritualEnd temporalFunction"
  shows "\<not> assignedToMinistry temporalFunction"
  using assms by blast

lemma a_prelates_historical_civil_title_does_not_identify_every_associated_public_function_with_personal_ministerial_action:
  fixes holdsTitle personallyPerformsAll :: "'p \<Rightarrow> bool"
    and prelate :: "'p"
  assumes "holdsTitle prelate"
    "\<not> personallyPerformsAll prelate"
  shows "\<not> (\<forall> p. holdsTitle p \<longrightarrow> personallyPerformsAll p)"
  using assms by blast

end
