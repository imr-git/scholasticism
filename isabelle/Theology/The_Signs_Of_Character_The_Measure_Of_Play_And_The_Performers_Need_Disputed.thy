theory The_Signs_Of_Character_The_Measure_Of_Play_And_The_Performers_Need_Disputed
  imports Play_And_Outward_Conduct Humility_And_Aspiration Charity_And_Alms The_Value_Of_Truth_The_Ends_Of_Enquiry_And_The_Case_Of_Alypius_Disputed
begin

lemma the_interior_location_of_conscience_does_not_settle_whether_it_can_be_expressed_by_an_exterior_sign:
  fixes interior :: "'s \<Rightarrow> bool"
    and expresses :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and gesture conscience :: "'s"
  assumes "\<not> interior gesture"
    "interior conscience"
    "expresses gesture conscience"
  shows "gesture \<noteq> conscience \<and> (\<exists> x y. \<not> interior x \<and> interior y \<and> expresses x y)"
  using assms by metis

lemma a_natural_disposition_to_quick_movement_can_underlie_different_deliberate_actions:
  fixes pace :: "'a \<Rightarrow> 'p"
    and deliberate :: "'a \<Rightarrow> bool"
    and trained ordinary :: "'a"
    and nativePace :: "'p"
  assumes "pace trained = nativePace \<and> pace ordinary = nativePace"
    "deliberate trained"
    "\<not> deliberate ordinary"
  shows "pace trained = pace ordinary \<and> trained \<noteq> ordinary"
  using assms by metis

lemma an_action_can_signify_a_passion_without_itself_being_a_passion:
  fixes passion :: "'a \<Rightarrow> bool"
    and signifies :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and gesture affection :: "'a"
  assumes "\<not> passion gesture"
    "passion affection"
    "signifies gesture affection"
  shows "\<not> (\<forall> x y. signifies x y \<longrightarrow> passion y \<longrightarrow> passion x)"
  using assms by blast

lemma ambroses_objection_to_affected_carriage_requires_distinguishing_two_kinds_of_attention:
  fixes diligent feigned :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "diligent correction"
    "\<not> feigned correction"
  shows "\<not> (\<forall> a. diligent a \<longrightarrow> feigned a)"
  using assms by blast

lemma ambroses_becoming_conduct_supplies_an_outward_case_relevant_to_moral_beauty:
  fixes bodily honorable judgedByVirtue :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "bodily gesture"
    "honorable gesture"
    "\<forall> a. honorable a \<longrightarrow> judgedByVirtue a"
  shows "\<exists> a. bodily a \<and> judgedByVirtue a"
  using assms by blast

lemma different_signs_from_speech_and_gait_can_make_the_same_disposition_recognizable:
  fixes signifies :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and speech gesture :: "'a"
    and agent :: "'p"
  assumes "signifies speech agent"
    "signifies gesture agent"
    "speech \<noteq> gesture"
  shows "\<exists> a c p. signifies a p \<and> signifies c p \<and> a \<noteq> c"
  by (rule a_disposition_can_be_manifested_by_different_outward_signs[where signifiesHumilityOf=signifies and words=speech and gesture=gesture and monk=agent, OF assms])

lemma reason_can_correct_the_expression_of_a_natural_propensity_while_the_propensity_remains:
  fixes impulse :: "'a \<Rightarrow> 'p"
    and fitting :: "'a \<Rightarrow> bool"
    and corrected initial :: "'a"
    and nativePace :: "'p"
  assumes "impulse corrected = nativePace \<and> impulse initial = nativePace"
    "fitting corrected \<and> \<not> fitting initial"
  shows "impulse corrected = impulse initial \<and> corrected \<noteq> initial"
  using assms by metis

lemma one_gesture_can_come_under_truthfulness_as_a_sign_and_affability_in_its_effect_on_neighbors:
  fixes manifests affects truthConcern sociableConcern :: "'a \<Rightarrow> bool"
    and bearing :: "'a"
  assumes "manifests bearing"
    "affects bearing"
    "\<forall> a. manifests a \<longrightarrow> truthConcern a"
    "\<forall> a. affects a \<longrightarrow> sociableConcern a"
  shows "\<exists> a. truthConcern a \<and> sociableConcern a"
  using assms by blast

lemma ambroses_demand_for_correction_and_his_rejection_of_a_counterfeit_appearance_are_consistent:
  fixes studied feigned :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "studied correction"
    "\<not> feigned correction"
  shows "\<not> (\<forall> a. studied a \<longrightarrow> feigned a)"
  by (rule ambroses_objection_to_affected_carriage_requires_distinguishing_two_kinds_of_attention[where diligent=studied and feigned=feigned and correction=correction, OF assms])

lemma a_restriction_on_joking_in_exposition_of_sacred_things_cannot_be_universalized_from_its_subject_alone:
  fixes sacred permitted :: "'a \<Rightarrow> bool"
    and instruction conversation :: "'a"
  assumes "sacred instruction"
    "\<forall> a. sacred a \<longrightarrow> \<not> permitted a"
    "permitted conversation"
  shows "\<not> permitted instruction \<and> \<not> sacred conversation \<and> \<not> (\<forall> a. \<not> permitted a)"
  using assms by blast

lemma the_fault_of_the_play_in_exodus_does_not_follow_from_its_being_play_alone:
  fixes play wrong :: "'a \<Rightarrow> bool"
    and atFeast atRest :: "'a"
  assumes "play atFeast \<and> wrong atFeast"
    "play atRest \<and> \<not> wrong atRest"
  shows "(\<exists> a. play a \<and> wrong a) \<and> \<not> (\<forall> a. play a \<longrightarrow> wrong a)"
  using assms by blast

lemma the_direct_enjoyment_of_a_game_can_mediate_an_end_beyond_the_game:
  fixes relieves restores furthersWork :: "'a \<Rightarrow> bool"
    and game :: "'a"
  assumes "relieves game"
    "\<forall> a. relieves a \<longrightarrow> restores a"
    "\<forall> a. restores a \<longrightarrow> furthersWork a"
  shows "furthersWork game"
  by (rule fitting_play_can_restore_finite_powers_for_further_work[where refreshesAttention=relieves and restoresCapacity=restores and servesGoodWork=furthersWork and recreation=game, OF assms])

lemma augustines_occasional_respite_gives_a_counterexample_to_the_exclusion_of_play_from_wise_conduct:
  fixes playful refreshes fitting :: "'a \<Rightarrow> bool"
    and respite :: "'a"
  assumes "playful respite \<and> refreshes respite"
    "\<forall> a. refreshes a \<longrightarrow> playful a \<longrightarrow> fitting a"
  shows "\<exists> a. playful a \<and> fitting a"
  using assms by blast

lemma an_orators_fitting_use_of_humor_depends_on_the_business_as_well_as_the_condition_of_fatigued_hearers:
  fixes fitsHearer fitsMatter fitting :: "'a \<Rightarrow> bool"
    and interlude :: "'a"
  assumes "fitsHearer interlude"
    "\<not> fitsMatter interlude"
    "\<forall> a. fitting a \<longrightarrow> fitsMatter a"
  shows "\<exists> a. fitsHearer a \<and> \<not> fitting a"
  by (rule a_gesture_can_fit_a_person_yet_fail_to_fit_an_occasion[where fitsPerson=fitsHearer and fitsOccasion=fitsMatter and fittingInAllRespects=fitting and gesture=interlude, OF assms])

lemma chrysostoms_warning_applies_when_pleasure_in_play_is_made_the_end_of_life:
  fixes usesPlay treatsAsLastEnd condemnedHere :: "'a \<Rightarrow> bool"
    and devotion rest :: "'a"
  assumes "usesPlay devotion \<and> treatsAsLastEnd devotion"
    "usesPlay rest \<and> \<not> treatsAsLastEnd rest"
    "\<forall> a. condemnedHere a \<longleftrightarrow> treatsAsLastEnd a"
  shows "condemnedHere devotion \<and> \<not> condemnedHere rest"
  using assms by blast

lemma play_can_be_chosen_for_the_rest_afforded_by_its_pleasure_although_it_has_no_external_product:
  fixes directProduct refreshes restores serves :: "'a \<Rightarrow> bool"
    and game :: "'a"
  assumes "\<not> directProduct game"
    "refreshes game"
    "\<forall> a. refreshes a \<longrightarrow> restores a"
    "\<forall> a. restores a \<longrightarrow> serves a"
  shows "\<not> directProduct game \<and> serves game"
  by (intro conjI; (rule assms(1) | rule the_direct_enjoyment_of_a_game_can_mediate_an_end_beyond_the_game[where relieves=refreshes and restores=restores and furthersWork=serves and game=game, OF assms(2-4)]))

lemma the_fact_that_a_joke_can_remove_one_ground_of_wrong_does_not_remove_every_ground_of_wrong:
  fixes playful wrongful fitting :: "'a \<Rightarrow> bool"
    and amusement :: "'a"
  assumes "playful amusement"
    "wrongful amusement"
    "\<forall> a. fitting a \<longrightarrow> \<not> wrongful a"
  shows "\<exists> a. playful a \<and> \<not> fitting a"
  by (rule a_playful_purpose_does_not_remove_a_wrong_in_the_kind_of_act[where playful=playful and wrongfulMatter=wrongful and fittingPlay=fitting and amusement=amusement, OF assms])

lemma gregorys_list_of_capital_vices_need_not_name_excessive_play_to_give_it_a_genealogy:
  fixes formOf daughterOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and excess mirth gluttony :: "'v"
  assumes "formOf excess mirth"
    "daughterOf mirth gluttony"
  shows "\<exists> v. formOf excess v \<and> daughterOf v gluttony"
  using assms by blast

lemma the_juggler_in_the_account_of_paphnutius_challenges_a_universal_exclusion_of_professional_performers:
  fixes performer sharesBeatitude :: "'p \<Rightarrow> bool"
    and juggler :: "'p"
  assumes "performer juggler"
    "sharesBeatitude juggler"
  shows "\<not> (\<forall> p. performer p \<longrightarrow> \<not> sharesBeatitude p)"
  using assms by blast

lemma the_gloss_on_sorrow_after_laughter_requires_a_perpetual_sorrow_to_infer_mortal_fault:
  fixes sorrow lasting mortal :: "'a \<Rightarrow> bool"
    and disordered other :: "'a"
  assumes "sorrow disordered \<and> lasting disordered"
    "sorrow other \<and> \<not> mortal other"
    "\<forall> a. lasting a \<longrightarrow> mortal a"
  shows "mortal disordered \<and> \<not> (\<forall> a. sorrow a \<longrightarrow> mortal a)"
  using assms by blast

lemma a_playful_intention_can_remove_an_intended_insult_while_leaving_a_wrong_in_the_chosen_act:
  fixes offendsByIntention wrongInKind wrong :: "'a \<Rightarrow> bool"
    and banter harmfulAct :: "'a"
  assumes "wrong banter \<longleftrightarrow> offendsByIntention banter"
    "\<not> offendsByIntention banter"
    "wrongInKind harmfulAct"
    "\<forall> a. wrongInKind a \<longrightarrow> wrong a"
  shows "\<not> wrong banter \<and> wrong harmfulAct \<and> banter \<noteq> harmfulAct"
  using assms by metis

lemma foolish_mirth_supplies_the_intermediate_term_between_gluttony_and_excess_in_play:
  fixes formOf daughterOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and excess mirth gluttony :: "'v"
  assumes "formOf excess mirth"
    "daughterOf mirth gluttony"
  shows "\<exists> v. formOf excess v \<and> daughterOf v gluttony"
  by (rule gregorys_list_of_capital_vices_need_not_name_excessive_play_to_give_it_a_genealogy[where formOf=formOf and daughterOf=daughterOf and excess=excess and mirth=mirth and gluttony=gluttony, OF assms])

lemma a_duty_to_feed_a_performer_in_extreme_need_can_coexist_with_a_prohibition_on_subsidizing_a_wrongful_performance:
  fixes urgent lacksOther :: "'p \<Rightarrow> bool"
    and surplus :: "'g \<Rightarrow> bool"
    and aid subsidizes :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and permittedSubsidy :: "'g \<Rightarrow> bool"
    and performer :: "'p"
    and food payment :: "'g"
  assumes "urgent performer"
    "lacksOther performer"
    "surplus food"
    "\<forall> g p. surplus g \<longrightarrow> urgent p \<longrightarrow> lacksOther p \<longrightarrow> aid g p"
    "subsidizes payment performer"
    "\<forall> g. subsidizes g performer \<longrightarrow> \<not> permittedSubsidy g"
  shows "(\<exists> g. surplus g \<and> aid g performer) \<and> \<not> permittedSubsidy payment"
proof
 show "\<exists>g. surplus g \<and> aid g performer"
   by (rule an_unmet_extreme_need_can_make_assistance_obligatory[where urgent=urgent and lacksOtherAid=lacksOther and surplus=surplus and dutyToGive=aid and person=performer and goods=food, OF assms(1-4)])
 from assms(5,6) show "\<not> permittedSubsidy payment" by blast
qed

lemma the_prescription_of_abstinence_in_penance_supplies_only_a_case_of_fitting_abstinence:
  fixes abstains enjoined fitting :: "'a \<Rightarrow> bool"
    and penance obstruction :: "'a"
  assumes "abstains penance \<and> enjoined penance"
    "\<forall> a. enjoined a \<longrightarrow> fitting a"
    "abstains obstruction \<and> \<not> fitting obstruction"
  shows "fitting penance \<and> \<not> (\<forall> a. abstains a \<longrightarrow> fitting a)"
  using assms by blast

lemma jeremiahs_solitude_and_sarahs_testimony_do_not_give_every_abstention_their_particular_reason:
  fixes abstains mourning refusesLevity :: "'a \<Rightarrow> bool"
    and prophet sarah rigid :: "'a"
  assumes "abstains prophet \<and> mourning prophet"
    "abstains sarah \<and> refusesLevity sarah"
    "abstains rigid \<and> \<not> mourning rigid \<and> \<not> refusesLevity rigid"
  shows "(\<exists> a. abstains a \<and> mourning a) \<and> (\<exists> a. abstains a \<and> refusesLevity a) \<and> \<not> (\<forall> a. abstains a \<longrightarrow> mourning a \<or> refusesLevity a)"
  using assms by blast

lemma the_praise_of_austerity_depends_on_which_conversational_pleasures_are_refused:
  fixes welcomed :: "'a \<Rightarrow> bool"
    and fitting excessive :: "'a"
  assumes "welcomed fitting"
    "\<not> welcomed excessive"
  shows "fitting \<noteq> excessive \<and> \<not> (\<forall> a. \<not> welcomed a)"
  using assms by metis

lemma aristotles_defect_in_play_can_be_seen_in_the_burden_imposed_on_ones_companions:
  fixes refuses burdens sociable :: "'a \<Rightarrow> bool"
    and obstruction :: "'a"
  assumes "refuses obstruction"
    "\<forall> a. refuses a \<longrightarrow> burdens a"
    "\<forall> a. sociable a \<longrightarrow> \<not> burdens a"
  shows "\<not> sociable obstruction"
  by (rule a_defect_of_play_can_burden_other_people_in_common_life[where refusesFittingPlay=refuses and burdensCompanions=burdens and sociable=sociable and refusal=obstruction, OF assms])

lemma prescribed_mourning_supplies_a_reason_that_excludes_the_fault_of_an_unreasonable_deficiency:
  fixes fitting abstains deficient :: "'a \<Rightarrow> bool"
    and mourner :: "'a"
  assumes "abstains mourner \<and> fitting mourner"
    "\<forall> a. deficient a \<longrightarrow> \<not> fitting a"
  shows "\<exists> a. abstains a \<and> \<not> deficient a"
  using assms by blast

lemma the_following_words_in_each_biblical_testimony_supply_a_different_ground_for_abstention:
  fixes mourning refusesLevity justified :: "'a \<Rightarrow> bool"
    and prophet sarah :: "'a"
  assumes "mourning prophet"
    "refusesLevity sarah"
    "\<forall> a. mourning a \<or> refusesLevity a \<longrightarrow> justified a"
  shows "justified prophet \<and> justified sarah"
  using assms by blast

lemma austerity_can_refuse_every_excessive_pleasure_and_still_admit_some_fitting_pleasure:
  fixes excessive admits :: "'a \<Rightarrow> bool"
    and fitting :: "'a"
  assumes "\<forall> a. excessive a \<longrightarrow> \<not> admits a"
    "admits fitting"
  shows "\<not> excessive fitting \<and> \<not> (\<forall> a. \<not> admits a)"
  using assms by blast

end
