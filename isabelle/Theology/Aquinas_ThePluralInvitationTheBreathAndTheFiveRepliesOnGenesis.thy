theory Aquinas_ThePluralInvitationTheBreathAndTheFiveRepliesOnGenesis
  imports Aquinas_TheIronSawTheHumanHandAndTheOrientationOfLivingThings
begin

lemma a_change_in_the_narrators_formula_does_not_entail_a_change_in_the_maker_of_its_subject:
  fixes human other :: "'work"
    and formula :: "'work \<Rightarrow> 'form"
    and divineWork :: "'work \<Rightarrow> bool"
  assumes "divineWork human \<and> divineWork other"
    "formula human \<noteq> formula other"
  shows "(divineWork human \<and> divineWork other) \<and> \<not> (\<forall> x y. divineWork x \<longrightarrow> divineWork y \<longrightarrow> formula x = formula y)"
  using assms by blast

lemma a_plural_of_speakers_entails_two_creative_sources_only_if_distinct_persons_must_act_by_distinct_powers:
  fixes first second :: "'person"
    and speaks :: "'person \<Rightarrow> bool"
    and power :: "'person \<Rightarrow> 'power"
  assumes "speaks first \<and> speaks second \<and> first \<noteq> second"
    "power first = power second"
  shows "(\<exists> x y. speaks x \<and> speaks y \<and> x \<noteq> y \<and> power x = power y) \<and> \<not> (\<forall> x y. speaks x \<longrightarrow> speaks y \<longrightarrow> x \<noteq> y \<longrightarrow> power x \<noteq> power y)"
  using assms by blast

lemma a_second_clause_about_the_breath_can_explain_the_first_clause_without_introducing_a_later_act:
  fixes formed breathed :: "'clause"
    and position :: "'clause \<Rightarrow> nat"
    and event :: "'clause \<Rightarrow> 'event"
  assumes "position formed < position breathed"
    "event formed = event breathed"
  shows "formed \<noteq> breathed \<and> \<not> (\<forall> x y. position x < position y \<longrightarrow> event x \<noteq> event y)"
  using assms by (metis less_irrefl)

lemma presence_of_the_soul_throughout_the_body_does_not_require_naming_every_place_in_which_life_is_exercised:
  fixes face heart :: "'part"
    and alive manifests named :: "'part \<Rightarrow> bool"
  assumes "alive face \<and> alive heart"
    "manifests face"
    "\<forall> p. manifests p \<longrightarrow> named p"
    "face \<noteq> heart"
  shows "(named face \<and> alive heart) \<and> \<not> (\<forall> p. named p \<longrightarrow> p = heart)"
  using assms by blast

lemma a_sixth_day_statement_about_soul_and_sex_requires_distinguishing_what_is_actual_from_what_is_causally_provided:
  fixes image sex :: "'feature"
    and actual provided :: "'feature \<Rightarrow> bool"
  assumes "actual image"
    "provided sex \<and> \<not> actual sex"
  shows "actual image \<and> image \<noteq> sex \<and> \<not> (\<forall> f. provided f \<longrightarrow> actual f)"
  using assms by blast

lemma the_authority_of_the_text_and_the_appropriateness_of_every_proposed_explanation_are_distinct_claims:
  fixes candidate :: "'reading"
    and clause :: "'claim"
    and denies :: "'reading \<Rightarrow> 'claim \<Rightarrow> bool"
    and warranted :: "'claim \<Rightarrow> bool"
    and sound :: "'reading \<Rightarrow> bool"
  assumes "warranted clause"
    "denies candidate clause"
    "\<forall> r c. sound r \<longrightarrow> warranted c \<longrightarrow> \<not> denies r c"
  shows "\<not> sound candidate \<and> \<not> (\<forall> r c. warranted c \<longrightarrow> sound r)"
  using assms by blast

lemma augustines_heavens_and_dry_land_both_count_as_divine_handwork_without_sharing_the_specifically_intellectual_image:
  fixes human heavens land :: "'work"
    and divineWork image :: "'work \<Rightarrow> bool"
  assumes "divineWork heavens"
    "image human"
    "\<not> image heavens"
    "divineWork land \<and> \<not> image land"
  shows "(image human \<and> divineWork heavens \<and> divineWork land) \<and> \<not> (\<forall> x. divineWork x \<longrightarrow> image x) \<and> human \<noteq> land"
  using divine_workmanship_is_shared_by_humankind_and_the_heavens[where human=human and heavens=heavens and divineWork=divineWork and bearsImage=image, OF assms(1-3)] assms(1,4) by blast

lemma the_other_person_addressed_in_let_us_make_shares_the_exemplar_which_excludes_a_creaturely_angel_from_that_role:
  fixes speaker :: "'person"
    and speaks angel :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'model"
    and model :: "'model"
  assumes "\<exists> p. speaks p \<and> p \<noteq> speaker"
    "\<forall> p. speaks p \<longrightarrow> nature p = model"
    "speaks speaker"
    "\<forall> p. angel p \<longrightarrow> nature p \<noteq> nature speaker"
  shows "\<exists> p. speaks p \<and> p \<noteq> speaker \<and> \<not> angel p \<and> nature p = nature speaker"
  using the_addressee_sharing_the_speakers_image_cannot_be_an_angel[where speaker=speaker and speaks=speaks and angel=angel and nature=nature and model=model, OF assms] assms(2,3) by metis

lemma original_integrity_excludes_an_interval_with_only_one_of_the_two_parts_of_the_first_human:
  fixes bodyStart soulStart :: "nat"
    and bodyAlone soulAlone :: "bool"
  assumes "bodyStart < soulStart \<longrightarrow> bodyAlone"
    "soulStart < bodyStart \<longrightarrow> soulAlone"
    "\<not> bodyAlone \<and> \<not> soulAlone"
  shows "bodyStart = soulStart"
  using assms by arith

lemma pauls_application_to_the_first_animal_life_and_johns_distinct_gift_explain_why_identical_breathing_imagery_does_not_settle_its_referent:
  fixes genesis john :: "'event"
    and explainsAnimalLife mereGift animates breathSign :: "'event \<Rightarrow> bool"
  assumes "explainsAnimalLife genesis"
    "\<forall> x. mereGift x \<longrightarrow> \<not> explainsAnimalLife x"
    "animates genesis \<or> mereGift genesis"
    "breathSign genesis \<and> breathSign john"
    "mereGift john"
  shows "(animates genesis \<and> \<not> mereGift genesis) \<and> (breathSign john \<and> mereGift john) \<and> \<not> (\<forall> x. breathSign x \<longrightarrow> mereGift x)"
  using the_living_soul_clause_identifies_the_breath_as_animation[where breath=genesis and explainsAnimalLife=explainsAnimalLife and mereGiftOfSpirit=mereGift and animates=animates, OF assms(1-3)] assms(1,2,4,5) by blast

lemma naming_the_face_by_its_manifest_operations_does_not_confine_the_soul_to_the_face:
  fixes face hand :: "'part"
    and organs manifest named lives :: "'part \<Rightarrow> bool"
  assumes "organs face"
    "\<forall> p. organs p \<longrightarrow> manifest p"
    "\<forall> p. manifest p \<longrightarrow> named p"
    "lives face \<and> lives hand"
    "hand \<noteq> face"
  shows "(named face \<and> lives face \<and> lives hand) \<and> \<not> (\<forall> p. lives p \<longrightarrow> p = face)"
  using the_sensible_organs_explain_the_narrative_reference_to_the_face[where face=face and sensesLocated=organs and lifeManifest=manifest and narrativelyNamed=named, OF assms(1-3)] assms(4,5) by blast

lemma simultaneous_days_make_the_soul_created_with_the_angels_present_on_the_sixth_while_the_body_can_be_provided_causally:
  fixes first sixth :: "'day"
    and date :: "'day \<Rightarrow> 'time"
    and soulAt bodyActual bodyProvided :: "'time \<Rightarrow> bool"
  assumes "date first = date sixth"
    "soulAt (date first)"
    "bodyProvided (date sixth)"
    "\<not> bodyActual (date sixth)"
  shows "(soulAt (date sixth) \<and> bodyProvided (date sixth) \<and> \<not> bodyActual (date sixth)) \<and> \<not> (\<forall> t. bodyProvided t \<longrightarrow> bodyActual t)"
  using simultaneous_six_days_place_the_soul_at_the_sixth[where firstDay=first and sixthDay=sixth and timeOf=date and soulAt=soulAt, OF assms(1,2)] assms(3,4) by blast

end
