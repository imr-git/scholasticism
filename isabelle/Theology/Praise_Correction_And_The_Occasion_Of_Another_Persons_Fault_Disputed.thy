theory Praise_Correction_And_The_Occasion_Of_Another_Persons_Fault_Disputed
  imports Common_Goodwill_And_The_Debt_Of_Courtesy_Disputed Flattery_And_Pleasure Moral_Goodness
begin

lemma pauls_effort_to_please_others_supplies_a_counterexample_only_to_a_prohibition_of_all_pleasing:
  fixes pleases vicious :: "'a \<Rightarrow> bool"
    and paulineAct :: "'a"
  assumes "pleases paulineAct"
    "\<not> vicious paulineAct"
  shows "\<not> (\<forall> a. pleases a \<longrightarrow> vicious a)"
  using assms by blast

lemma the_objection_passes_from_blame_of_evil_to_praise_of_good_by_a_symmetry_of_fitting_speech:
  fixes fitting :: "'a \<Rightarrow> bool"
    and blameOfEvil praiseOfGood :: "'a"
  assumes "fitting blameOfEvil"
    "fitting blameOfEvil \<longrightarrow> fitting praiseOfGood"
  shows "fitting praiseOfGood"
  using assms by blast

lemma gregorys_comparison_with_detraction_implies_the_goodness_of_flattery_only_if_opposite_vices_are_impossible:
  fixes contrary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and vicious good :: "'a \<Rightarrow> bool"
    and flattery detraction :: "'a"
  assumes "contrary flattery detraction"
    "vicious detraction"
    "\<forall> a b. contrary a b \<longrightarrow> vicious b \<longrightarrow> good a"
  shows "good flattery"
  using assms by blast

lemma the_gloss_on_ezekiel_reads_the_prophetic_rebuke_as_including_soft_flattery:
  fixes inGloss rebuked :: "'a \<Rightarrow> bool"
    and softFlattery :: "'a"
  assumes "inGloss softFlattery"
    "\<forall> a. inGloss a \<longrightarrow> rebuked a"
  shows "rebuked softFlattery"
  using assms by blast

lemma fitting_praise_for_consolation_requires_due_circumstances_as_well_as_a_good_stated_purpose:
  fixes properObject entirelyGood :: "'a \<Rightarrow> bool"
    and required observed :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and praise :: "'a"
    and evidence :: "'c"
  assumes "properObject praise"
    "required praise evidence"
    "\<not> observed praise evidence"
    "\<forall> a c. entirelyGood a \<longrightarrow> required a c \<longrightarrow> observed a c"
  shows "properObject praise \<and> \<not> entirelyGood praise"
  by (rule circumstance_can_spoil_an_objectively_fitting_act[where required=required and observed=observed and missing=evidence]) (use assms in auto)+

lemma a_fitting_subject_does_not_settle_the_appropriateness_of_either_praise_or_blame:
  fixes appropriateSubject fittingOccasion entirelyGood :: "'a \<Rightarrow> bool"
    and blame :: "'a"
  assumes "appropriateSubject blame"
    "\<not> fittingOccasion blame"
    "\<forall> a. entirelyGood a \<longrightarrow> fittingOccasion a"
  shows "\<not> (\<forall> a. appropriateSubject a \<longrightarrow> entirelyGood a)"
  using assms by blast

lemma opposed_verbal_contents_can_share_moral_fault_and_have_different_ends:
  fixes fault :: "'a \<Rightarrow> bool"
    and purpose :: "'a \<Rightarrow> 'e"
    and flattery detraction :: "'a"
    and pleasing disrepute :: "'e"
  assumes "fault flattery \<and> fault detraction"
    "purpose flattery = pleasing"
    "purpose detraction = disrepute"
    "pleasing \<noteq> disrepute"
  shows "fault flattery \<and> fault detraction \<and> purpose flattery \<noteq> purpose detraction"
  using assms by metis

lemma the_severe_testimonies_about_harm_to_the_recipient_turn_on_praise_that_confirms_a_fault:
  fixes praisesWrong confirmsInWrong opposedToCharity :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "praisesWrong praise"
    "\<forall> a. praisesWrong a \<longrightarrow> confirmsInWrong a"
    "\<forall> a. confirmsInWrong a \<longrightarrow> opposedToCharity a"
  shows "opposedToCharity praise"
  by (rule praise_of_a_wrong_can_harm_the_person_flattered[where praisesWrong=praisesWrong and confirmsInWrong=confirmsInWrong]) (use assms in auto)+

lemma inferring_the_speakers_gravity_from_the_recipients_fault_requires_a_corresponding_attribution_of_responsibility:
  fixes flatters leadsToGraveSin graveForSpeaker :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. flatters a \<longrightarrow> leadsToGraveSin a"
    "\<forall> a. leadsToGraveSin a \<longrightarrow> graveForSpeaker a"
  shows "\<forall> a. flatters a \<longrightarrow> graveForSpeaker a"
  using assms by blast

lemma the_argument_from_deposition_depends_on_which_conduct_the_canonical_text_sanctions:
  fixes withinDecree incursSanction grave :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "withinDecree conduct"
    "\<forall> a. withinDecree a \<longrightarrow> incursSanction a"
    "\<forall> a. incursSanction a \<longrightarrow> grave a"
  shows "grave conduct"
  using assms by blast

lemma augustines_enumeration_of_small_faults_supplies_a_case_outside_universal_gravity:
  fixes flatters minorFault mortal :: "'a \<Rightarrow> bool"
    and exampleAct :: "'a"
  assumes "flatters exampleAct"
    "minorFault exampleAct"
    "\<forall> a. minorFault a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. flatters a \<longrightarrow> mortal a)"
  using assms by blast

lemma a_graver_good_at_risk_does_not_make_flattery_a_sufficient_cause_of_another_persons_sin:
  fixes occasionsSin actualSin :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "occasionsSin praise"
    "\<not> actualSin praise"
  shows "\<not> (\<forall> a. occasionsSin a \<longrightarrow> actualSin a)"
  by (rule a_stumbling_block_provides_an_occasion_without_necessitating_a_fall[where incident=praise]) (use assms in auto)+

lemma a_chosen_harmful_end_can_belong_to_the_speaker_without_the_recipient_having_consented:
  fixes speakerIntendsHarm speakerCulpable hearerConsents hearerCulpable :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "speakerIntendsHarm praise"
    "\<forall> a. speakerIntendsHarm a \<longrightarrow> speakerCulpable a"
    "\<not> hearerConsents praise"
    "\<forall> a. hearerCulpable a \<longrightarrow> hearerConsents a"
  shows "speakerCulpable praise \<and> \<not> hearerCulpable praise"
  using assms by blast

lemma the_decree_about_treacherous_flattery_has_a_more_restricted_scope_than_all_attempts_to_please:
  fixes withinDecree treacherous pleases :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. withinDecree a \<longrightarrow> treacherous a"
    "\<not> treacherous act"
    "pleases act"
  shows "pleases act \<and> \<not> withinDecree act"
  using assms by blast

end
