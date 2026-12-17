theory The_Two_Companions_And_The_Subject_Of_The_Passion
  imports The_Anointing_Divinity_And_The_Anointed_Humanity The_Calendars_Of_Passover_And_The_Place_Of_The_Offering
begin

lemma excluding_communion_in_injustice_does_not_exclude_physical_company_without_an_extra_premise:
  fixes christ companion :: "'p"
    and just unjust :: "'p \<Rightarrow> bool"
    and withOther sharesInFault :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "just christ"
    "unjust companion"
    "\<forall> p q. just p \<longrightarrow> unjust q \<longrightarrow> \<not> sharesInFault p q"
    "\<forall> p q. withOther p q \<longrightarrow> sharesInFault p q"
  shows "\<not> withOther christ companion"
  using assms by blast

lemma voluntarily_accepting_a_place_among_the_condemned_is_compatible_with_innocence:
  fixes christ :: "'p"
    and placedAmongCondemned deservesPlacement innocent :: "'p \<Rightarrow> bool"
  assumes "placedAmongCondemned christ"
    "innocent christ"
    "\<forall> p. innocent p \<longrightarrow> \<not> deservesPlacement p"
  shows "(placedAmongCondemned christ \<and> \<not> deservesPlacement christ) \<and> \<not> (\<forall> p. placedAmongCondemned p \<longrightarrow> deservesPlacement p)"
  using assms by blast

lemma ambroses_exclusion_of_peers_limits_an_identification_of_the_sufferings_of_others_with_christs_passion:
  fixes christ companion :: "'p"
    and peer sharesRedemptiveAgency :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> peer companion christ"
    "\<forall> p q. sharesRedemptiveAgency p q \<longrightarrow> peer p q"
  shows "\<not> sharesRedemptiveAgency companion christ"
  using assms by blast

lemma a_companion_who_needs_redemption_can_share_the_occasion_without_sharing_its_unique_redemptive_cause:
  fixes companion :: "'p"
    and sameOccasion needsAnother actsAsRedeemer :: "'p \<Rightarrow> bool"
  assumes "sameOccasion companion"
    "needsAnother companion"
    "\<forall> p. needsAnother p \<longrightarrow> \<not> actsAsRedeemer p"
  shows "(sameOccasion companion \<and> \<not> actsAsRedeemer companion) \<and> \<not> (\<forall> p. sameOccasion p \<longrightarrow> actsAsRedeemer p)"
  using assms by blast

lemma a_strict_plural_and_an_unqualified_opposition_between_reproach_and_faith_would_conflict_with_lukes_pair:
  fixes believer :: "'p"
    and companion reproaches :: "'p \<Rightarrow> bool"
  assumes "companion believer \<and> \<not> reproaches believer"
    "\<forall> p. companion p \<longrightarrow> reproaches p"
  shows "False"
  using assms by blast

lemma the_same_two_companions_allow_either_a_collective_plural_or_a_change_of_response_over_time:
  fixes one other :: "'p"
    and early late :: "'t"
    and reproaches believes :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "one \<noteq> other"
    "reproaches one early \<and> reproaches other early"
    "reproaches one late \<and> believes other late"
    "\<forall> p t. believes p t \<longrightarrow> \<not> reproaches p t"
  shows "one \<noteq> other \<and> early \<noteq> late \<and> (\<exists> p. reproaches p early \<and> \<not> reproaches p late)"
  using assms by metis

lemma being_numbered_among_offenders_is_a_classification_in_the_saying_of_isaiah:
  fixes servant :: "'p"
    and numberedAmongOffenders :: "'p \<Rightarrow> bool"
    and ownMisconduct :: "'p \<Rightarrow> bool"
  assumes "numberedAmongOffenders servant"
    "\<not> ownMisconduct servant"
  shows "\<not> (\<forall> p. numberedAmongOffenders p \<longrightarrow> ownMisconduct p)"
  using assms by blast

lemma a_shared_outward_discipline_does_not_by_itself_identify_its_practitioners_ends:
  fixes first second :: "'p"
    and practice :: "'e"
    and performs :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and seeksDivineGlory :: "'p \<Rightarrow> bool"
  assumes "performs first practice \<and> performs second practice"
    "seeksDivineGlory first"
    "\<not> seeksDivineGlory second"
  shows "(\<exists> e. performs first e \<and> performs second e) \<and> \<not> (\<forall> a b e. performs a e \<longrightarrow> performs b e \<longrightarrow> (seeksDivineGlory a \<longleftrightarrow> seeksDivineGlory b))"
  using assms by blast

lemma a_title_derived_from_divinity_identifies_the_bearer_harmed_without_yet_identifying_the_nature_in_which_harm_occurs:
  fixes christ lordOfGlory :: "'p"
    and suffers :: "'p \<Rightarrow> bool"
  assumes "suffers lordOfGlory"
    "lordOfGlory = christ"
  shows "suffers christ"
  using assms by simp

lemma the_lord_of_glory_has_a_ground_for_suffering_in_his_humanity_while_deity_remains_impassible:
  fixes lord christ :: "'p"
    and human divine :: "'n"
    and passible :: "'n \<Rightarrow> bool"
    and ground :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "lord = christ"
    "ground christ human"
    "\<forall> n. passible n \<longrightarrow> n = human"
    "divine \<noteq> human"
  shows "(\<exists> n. ground lord n) \<and> \<not> passible divine"
proof -
  have respects: "(\<exists> n. ground christ n) \<and> \<not> passible divine \<and> \<not> (\<forall> n. ground christ human \<longrightarrow> passible n)"
    apply (rule the_person_who_suffers_has_a_ground_for_passion_without_making_deity_passible[where son=christ and human=human and divine=divine and ground=ground and passible=passible])
    using assms(2-4) by blast+
  with assms(1) show ?thesis by simp
qed

lemma the_objection_from_salvific_efficacy_needs_to_identify_divine_causality_with_a_divine_nature_undergoing_change:
  fixes passion :: "'e"
    and saves divineAgency deitySuffers :: "'e \<Rightarrow> bool"
  assumes "saves passion"
    "\<forall> e. saves e \<longrightarrow> divineAgency e"
    "\<forall> e. divineAgency e \<longrightarrow> deitySuffers e"
  shows "deitySuffers passion"
  using assms by blast

lemma the_salvific_suffering_of_a_divine_person_does_not_require_change_in_the_divine_nature:
  fixes passion :: "'e"
    and deathOfDivinePerson saves altersDeity :: "'e \<Rightarrow> bool"
  assumes "deathOfDivinePerson passion"
    "\<forall> e. deathOfDivinePerson e \<longrightarrow> saves e"
    "\<not> altersDeity passion"
  shows "(saves passion \<and> \<not> altersDeity passion) \<and> \<not> (\<forall> e. saves e \<longrightarrow> altersDeity e)"
  using assms by blast

lemma an_inference_from_the_gravity_of_an_offense_to_injury_of_the_divine_nature_requires_an_extra_rule:
  fixes act :: "'a"
    and gravityOfferedAsSign directedAgainstDivinePerson harmsDivineNature :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. gravityOfferedAsSign a \<longrightarrow> directedAgainstDivinePerson a"
    "\<forall> a. directedAgainstDivinePerson a \<longrightarrow> harmsDivineNature a"
  shows "gravityOfferedAsSign act \<longrightarrow> harmsDivineNature act"
  using assms by blast

lemma the_offense_against_an_imperial_word_need_not_consist_in_a_physical_injury_to_the_word_itself:
  fixes act :: "'e"
    and damagesDocument aimsToReject repudiatesCommand injuresWordPhysically :: "'e \<Rightarrow> bool"
  assumes "damagesDocument act"
    "aimsToReject act"
    "\<forall> e. damagesDocument e \<longrightarrow> aimsToReject e \<longrightarrow> repudiatesCommand e"
    "\<not> injuresWordPhysically act"
  shows "(repudiatesCommand act \<and> \<not> injuresWordPhysically act) \<and> \<not> (\<forall> e. repudiatesCommand e \<longrightarrow> injuresWordPhysically e)"
  using assms by blast

lemma the_words_impassible_by_nature_exclude_divine_natural_suffering_while_leaving_the_personal_subject_to_be_specified:
  fixes word :: "'p"
    and divine :: "'n"
    and impassible :: "'n \<Rightarrow> bool"
    and suffersIn :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "impassible divine"
    "\<forall> p n. impassible n \<longrightarrow> \<not> suffersIn p n"
  shows "\<not> suffersIn word divine"
  using assms by blast

end
