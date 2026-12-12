theory The_Freedom_To_Resist_The_Instrument_And_The_Moral_Sense_Of_Genesis_Disputed
  imports Temptation_And_Providence Lombard_Consent_And_Free_Judgment_Arguments Original_Privileges_The_Tree_Of_Life_And_The_Opening_Of_The_Eyes_Disputed
begin

lemma two_offenses_can_incur_the_same_final_penalty_without_having_the_same_external_occasion:
  fixes penalty :: "'a \<Rightarrow> 'p"
    and externallySuggested :: "'a \<Rightarrow> bool"
    and angel human :: "'a"
  assumes "penalty angel = penalty human"
    "\<not> externallySuggested angel"
    "externallySuggested human"
  shows "\<not> (\<forall> a b. penalty a = penalty b \<longrightarrow> (externallySuggested a \<longleftrightarrow> externallySuggested b))"
  using assms by blast

lemma knowledge_that_a_free_person_will_consent_does_not_of_itself_remove_the_power_to_resist:
  fixes tempted resistsByChoice necessaryConsent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "tempted person"
    "resistsByChoice person"
    "\<forall> p. resistsByChoice p \<longrightarrow> \<not> necessaryConsent p"
  shows "\<exists> p. tempted p \<and> \<not> necessaryConsent p"
  by (rule permission_to_be_tried_is_compatible_with_the_ability_to_resist[where exposedToTemptation=tempted and canResist=resistsByChoice and necessitatedToConsent=necessaryConsent and person=person, OF assms])

lemma reconciliation_with_enemies_as_a_reward_does_not_make_every_prior_encounter_a_punishment:
  fixes facesTrial resistsWithoutDifficulty punitiveBurden :: "'p \<Rightarrow> bool"
    and innocent :: "'p"
  assumes "facesTrial innocent"
    "resistsWithoutDifficulty innocent"
    "\<forall> p. punitiveBurden p \<longrightarrow> \<not> resistsWithoutDifficulty p"
  shows "\<exists> p. facesTrial p \<and> \<not> punitiveBurden p"
  using assms by blast

lemma sirachs_appeal_to_experience_distinguishes_being_tried_from_having_failed_the_trial:
  fixes hears consents guilty :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "hears hearer"
    "\<not> consents hearer"
    "\<forall> p. guilty p \<longrightarrow> consents p"
  shows "(\<not> guilty hearer) \<and> \<not> (\<forall> p. hears p \<longrightarrow> guilty p)"
  by (rule an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=hearer and suggested=hears and consents=consents and guiltyOfAssent=guilty, OF assms])

lemma the_narrative_distinguishes_an_available_corrupt_superior_from_a_good_superior_who_does_not_entice_to_evil:
  fixes superior solicits :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and god angel :: "'b"
  assumes "\<forall> x. superior x angel \<longrightarrow> x = god"
    "\<not> solicits god angel"
  shows "\<not> (\<exists> x. superior x angel \<and> solicits x angel)"
  using assms by metis

lemma the_ability_to_refuse_remains_while_the_actual_consent_is_foreknown:
  fixes actual alternative :: "'c"
    and consents available :: "'c \<Rightarrow> bool"
  assumes "consents actual"
    "available alternative \<and> \<not> consents alternative"
  shows "consents actual \<and> (\<exists> c. available c \<and> \<not> consents c) \<and> actual \<noteq> alternative"
  using assms by metis

lemma a_trial_resistible_without_difficulty_need_not_be_a_penalty_before_any_fault:
  fixes facesTrial easy penalBurden :: "'p \<Rightarrow> bool"
    and innocent :: "'p"
  assumes "facesTrial innocent"
    "easy innocent"
    "\<forall> p. penalBurden p \<longrightarrow> \<not> easy p"
  shows "\<exists> p. facesTrial p \<and> \<not> penalBurden p"
  by (rule reconciliation_with_enemies_as_a_reward_does_not_make_every_prior_encounter_a_punishment[where facesTrial=facesTrial and resistsWithoutDifficulty=easy and punitiveBurden=penalBurden and innocent=innocent, OF assms])

lemma an_order_ascribed_to_natures_cannot_settle_the_direction_in_which_every_instrument_operates:
  fixes assists higher :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and helper recipient :: "'b"
  assumes "assists helper recipient"
    "\<not> higher helper recipient"
  shows "\<not> (\<forall> a b. assists a b \<longrightarrow> higher a b)"
  using assms by blast

lemma one_story_of_an_inward_suggestion_does_not_entail_that_every_temptation_uses_the_inward_mode:
  fixes judas :: "'p"
    and suggested outward visible :: "'p \<Rightarrow> bool"
  assumes "suggested judas"
    "\<not> outward judas"
    "\<not> visible judas"
  shows "suggested judas \<and> \<not> (\<forall> p. suggested p \<longrightarrow> outward p \<or> visible p)"
  by (rule judass_inward_suggestion_does_not_require_the_tempters_visible_or_local_approach[where judas=judas and suggested=suggested and outwardEncounter=outward and visibleAssailant=visible, OF assms])

lemma the_comparison_of_animals_by_attractiveness_assumes_the_speaker_could_choose_any_of_them:
  fixes preferable permitted :: "'b \<Rightarrow> bool"
    and other :: "'b"
  assumes "preferable other"
    "\<not> permitted other"
  shows "\<not> (\<forall> x. preferable x \<longrightarrow> permitted x)"
  using assms by blast

lemma speech_attributed_to_an_animal_does_not_make_the_animal_the_rational_author_of_what_is_said:
  fixes devil serpent :: "'b"
    and speaksThrough :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and rational author :: "'b \<Rightarrow> bool"
  assumes "speaksThrough devil serpent"
    "\<not> rational serpent"
    "\<forall> x. author x \<longrightarrow> rational x"
  shows "speaksThrough devil serpent \<and> \<not> author serpent"
  by (rule the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author[where devil=devil and serpent=serpent and speaksThrough=speaksThrough and rational=rational and authors=author, OF assms])

lemma the_augustinian_figure_of_two_rational_offices_does_not_require_two_rational_subjects:
  fixes higher lower :: "'o"
    and bearer :: "'o \<Rightarrow> 'm"
    and attendsEternal :: "'o \<Rightarrow> bool"
  assumes "bearer higher = bearer lower"
    "attendsEternal higher"
    "\<not> attendsEternal lower"
  shows "higher \<noteq> lower \<and> bearer higher = bearer lower"
  by (rule distinct_offices_of_one_reason_do_not_require_two_rational_souls[where higher=higher and lower=lower and bearer=bearer and attendsEternal=attendsEternal, OF assms])

lemma the_principal_agent_and_an_instrument_are_assessed_under_different_conditions_in_the_sources_account:
  fixes principal instrument ranksAbove :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and agent helper recipient :: "'b"
  assumes "principal agent recipient"
    "instrument helper recipient"
    "\<forall> x y. principal x y \<longrightarrow> ranksAbove x y"
    "\<not> ranksAbove helper recipient"
  shows "ranksAbove agent recipient \<and> \<not> (\<forall> x y. instrument x y \<longrightarrow> ranksAbove x y)"
  using assms by blast

lemma a_bar_on_an_inward_change_of_imagination_leaves_an_exterior_suggestion_available:
  fixes inward externalSuggestion changesImagination :: "'c \<Rightarrow> bool"
    and firstTrial :: "'c"
  assumes "externalSuggestion firstTrial"
    "\<not> changesImagination firstTrial"
    "\<forall> c. inward c \<longrightarrow> changesImagination c"
  shows "externalSuggestion firstTrial \<and> \<not> inward firstTrial"
  using assms by blast

lemma a_unique_permitted_instrument_excludes_a_free_choice_among_all_apparently_attractive_instruments:
  fixes permitted used :: "'b \<Rightarrow> bool"
    and serpent :: "'b"
  assumes "\<forall> x. permitted x \<longrightarrow> x = serpent"
    "\<forall> x. used x \<longrightarrow> permitted x"
  shows "\<forall> x. used x \<longrightarrow> x = serpent"
  using assms by blast

lemma an_utterance_through_the_serpent_leaves_rational_authorship_with_the_agent_and_the_resisted_suggestion_without_assent:
  fixes actor animal :: "'b"
    and speaksThrough :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and rational authors :: "'b \<Rightarrow> bool"
    and hearer :: "'p"
    and receives assents guiltyOfAssent :: "'p \<Rightarrow> bool"
  assumes "speaksThrough actor animal"
    "\<not> rational animal"
    "\<forall> x. authors x \<longrightarrow> rational x"
    "receives hearer"
    "\<not> assents hearer"
    "\<forall> p. guiltyOfAssent p \<longrightarrow> assents p"
  shows "(speaksThrough actor animal \<and> \<not> authors animal) \<and> (\<not> guiltyOfAssent hearer \<and> \<not> (\<forall> p. receives p \<longrightarrow> guiltyOfAssent p))"
proof
 show "speaksThrough actor animal \<and> \<not> authors animal" by (rule the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author[where devil=actor and serpent=animal and speaksThrough=speaksThrough and rational=rational and authors=authors, OF assms(1-3)])
 show "\<not> guiltyOfAssent hearer \<and> \<not> (\<forall>p. receives p \<longrightarrow> guiltyOfAssent p)" by (rule an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=hearer and suggested=receives and consents=assents and guiltyOfAssent=guiltyOfAssent, OF assms(4-6)])
qed

end
