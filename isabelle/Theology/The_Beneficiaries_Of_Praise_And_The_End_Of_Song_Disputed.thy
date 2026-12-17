theory The_Beneficiaries_Of_Praise_And_The_End_Of_Song_Disputed
  imports Petition_Jurisdiction_And_The_Addressee_Disputed Praise_And_Song
begin

lemma exceeding_every_adequate_form_of_praise_does_not_exclude_every_fitting_praise_for_a_benefit:
  fixes adequateToDivineExcellence fittingForBenefit :: "'a \<Rightarrow> bool"
    and thanksgiving :: "'a"
  assumes "\<not> adequateToDivineExcellence thanksgiving"
    "fittingForBenefit thanksgiving"
  shows "\<not> (\<forall> a. fittingForBenefit a \<longrightarrow> adequateToDivineExcellence a)"
  using assms by blast

lemma the_prophetic_rebuke_of_lip_service_exhibits_a_failure_of_the_heart_in_a_particular_instance:
  fixes onLips fromHeart :: "'a \<Rightarrow> bool"
    and reproved :: "'a"
  assumes "onLips reproved"
    "\<not> fromHeart reproved"
  shows "\<not> (\<forall> a. onLips a \<longrightarrow> fromHeart a)"
  using assms by blast

lemma an_argument_about_improving_the_praised_person_reaches_god_only_if_that_is_the_sole_end_of_praise:
  fixes improvesGod usefulPraise :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "\<not> improvesGod praise"
    "\<forall> a. usefulPraise a \<longrightarrow> improvesGod a"
  shows "\<not> usefulPraise praise"
  using assms by blast

lemma the_psalms_speaker_explicitly_gives_vocal_expression_to_praise:
  fixes vocal praisesGod :: "'a \<Rightarrow> bool"
    and exultation :: "'a"
  assumes "vocal exultation"
    "praisesGod exultation"
  shows "\<not> (\<forall> a. praisesGod a \<longrightarrow> \<not> vocal a)"
  using assms by blast

lemma praise_for_divine_effects_and_inability_to_comprehend_the_divine_essence_can_hold_together:
  fixes divineEffect beneficial commemorated :: "'g \<Rightarrow> bool"
    and mercy :: "'g"
    and comprehendsEssence :: "bool"
  assumes "divineEffect mercy"
    "beneficial mercy"
    "\<forall> g. divineEffect g \<longrightarrow> beneficial g \<longrightarrow> commemorated g"
    "\<not> comprehendsEssence"
  shows "(\<exists> g. divineEffect g \<and> commemorated g) \<and> \<not> comprehendsEssence"
  using assms by blast

lemma the_voice_in_praise_can_direct_human_attention_to_what_divine_knowledge_already_contains:
  fixes directsAttention knowsAlready :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and listener god :: "'p"
    and work :: "'g"
  assumes "directsAttention listener work"
    "knowsAlready god work"
  shows "\<exists> g. directsAttention listener g \<and> knowsAlready god g"
  using assms by (rule an_audible_petition_can_direct_the_listeners_attention_to_what_is_already_known_to_god)

lemma the_listener_can_benefit_from_praise_that_communicates_no_new_information_to_god:
  fixes heard stirsReverence informsGod :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "heard praise"
    "\<forall> a. heard a \<longrightarrow> stirsReverence a"
    "\<not> informsGod praise"
  shows "\<exists> a. stirsReverence a \<and> \<not> informsGod a"
  using assms by (rule spoken_praise_can_move_a_hearer_without_informing_god)

lemma the_exclusion_of_audible_song_requires_the_term_spiritual_in_colossians_to_exclude_it:
  fixes spiritual sungAloud fitting :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. fitting s \<longrightarrow> spiritual s"
    "\<forall> s. spiritual s \<longrightarrow> \<not> sungAloud s"
  shows "\<not> (\<exists> s. fitting s \<and> sungAloud s)"
  using assms by blast

lemma jeromes_rebuke_of_theatrical_performance_excludes_all_song_only_when_every_performance_is_theatrical:
  fixes sungInChurch theatrical censured :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. theatrical s \<longrightarrow> censured s"
    "\<forall> s. sungInChurch s \<longrightarrow> theatrical s"
  shows "\<forall> s. sungInChurch s \<longrightarrow> censured s"
  using assms by blast

lemma a_restriction_on_the_ministerial_manner_of_praising_is_compatible_with_a_common_call_to_praise:
  fixes calledToPraise mayDevoteOfficeToSinging :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "calledToPraise minister"
    "\<not> mayDevoteOfficeToSinging minister"
  shows "\<not> (\<forall> p. calledToPraise p \<longrightarrow> mayDevoteOfficeToSinging p)"
  using assms by blast

lemma excluding_instruments_in_a_later_practice_extends_to_voice_only_through_an_analogy_of_relevant_effect:
  fixes retainedInPractice :: "'m \<Rightarrow> bool"
    and instrument voice :: "'m"
  assumes "\<not> retainedInPractice instrument"
    "retainedInPractice voice \<longrightarrow> retainedInPractice instrument"
  shows "\<not> retainedInPractice voice"
  using assms by blast

lemma the_objection_from_distraction_requires_every_sung_instance_to_prevent_attention_to_its_words:
  fixes sung attentiveToWords :: "'s \<Rightarrow> bool"
    and attentiveSong :: "'s"
  assumes "sung attentiveSong"
    "attentiveToWords attentiveSong"
  shows "\<not> (\<forall> s. sung s \<longrightarrow> \<not> attentiveToWords s)"
  using assms by blast

lemma augustines_report_about_ambrose_supplies_a_milanese_instance_of_ecclesial_song:
  fixes sungInChurch acceptedForPraise :: "'s \<Rightarrow> bool"
    and milanesePractice :: "'s"
  assumes "sungInChurch milanesePractice"
    "acceptedForPraise milanesePractice"
  shows "\<not> (\<forall> s. sungInChurch s \<longrightarrow> \<not> acceptedForPraise s)"
  using assms by blast

lemma a_song_can_be_called_spiritual_by_the_devotion_it_evokes_in_its_hearers:
  fixes audible evokesDevotion spiritualSong :: "'s \<Rightarrow> bool"
    and hymn :: "'s"
  assumes "audible hymn"
    "evokesDevotion hymn"
    "\<forall> s. evokesDevotion s \<longrightarrow> spiritualSong s"
  shows "\<exists> s. spiritualSong s \<and> audible s"
  using assms by blast

lemma the_censure_of_display_with_jerome_leaves_room_for_song_directed_to_devotion:
  fixes sung seeksDisplay servesDevotion censuredForDisplay :: "'s \<Rightarrow> bool"
    and exhibition hymn :: "'s"
  assumes "sung exhibition"
    "seeksDisplay exhibition"
    "sung hymn"
    "servesDevotion hymn"
    "\<forall> s. seeksDisplay s \<longrightarrow> censuredForDisplay s"
    "\<forall> s. servesDevotion s \<longrightarrow> \<not> censuredForDisplay s"
  shows "(\<exists> s. sung s \<and> censuredForDisplay s) \<and> (\<exists> s. sung s \<and> \<not> censuredForDisplay s)"
  using assms by blast

lemma a_ministers_prior_obligation_to_teach_can_limit_the_time_given_to_singing:
  fixes displacesPriorityDuty permittedForMinister :: "'a \<Rightarrow> bool"
    and performance :: "'a"
  assumes "displacesPriorityDuty performance"
    "\<forall> a. permittedForMinister a \<longrightarrow> \<not> displacesPriorityDuty a"
  shows "\<not> permittedForMinister performance"
  using assms by blast

lemma the_question_about_instruments_turns_on_the_effect_assigned_to_them_and_their_figural_role:
  fixes hadFiguralUse helpsFormation adoptedForFormation :: "'m \<Rightarrow> bool"
    and instrument :: "'m"
  assumes "hadFiguralUse instrument"
    "\<not> helpsFormation instrument"
    "\<forall> m. adoptedForFormation m \<longrightarrow> helpsFormation m"
  shows "hadFiguralUse instrument \<and> \<not> adoptedForFormation instrument"
  using assms by blast

lemma a_hearer_may_grasp_the_end_of_worship_while_missing_words_of_the_song:
  fixes knowsLiturgicalEnd understandsEveryWord movedToDevotion :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and hearer :: "'p"
    and hymn :: "'s"
  assumes "knowsLiturgicalEnd hearer hymn"
    "\<not> understandsEveryWord hearer hymn"
    "\<forall> p s. knowsLiturgicalEnd p s \<longrightarrow> movedToDevotion p s"
  shows "movedToDevotion hearer hymn \<and> \<not> understandsEveryWord hearer hymn"
  using assms by blast

end
