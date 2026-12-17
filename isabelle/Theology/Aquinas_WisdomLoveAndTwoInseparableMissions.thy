theory Aquinas_WisdomLoveAndTwoInseparableMissions
  imports Aquinas_CommonIndwellingAndThePersonalConditionOfMission Sources_Objects_And_Acts_Of_Wisdom_Disputed
begin

lemma attributing_all_gifts_to_the_spirit_excludes_a_mission_of_the_son_only_if_attribution_is_exclusive:
  fixes son spirit :: "'person"
    and grace :: "'kind \<Rightarrow> bool"
    and attributed signifies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> g. grace g \<longrightarrow> attributed g spirit"
    "\<forall> g p q. attributed g p \<longrightarrow> signifies g q \<longrightarrow> q = p"
    "son \<noteq> spirit"
  shows "\<not> (\<exists> g. grace g \<and> signifies g son)"
  using assms by blast

lemma pauls_case_of_all_knowledge_without_charity_excludes_intellect_alone_as_a_sufficient_sign_of_mission:
  fixes knower :: "'person"
    and knows hasCharity sanctifying :: "'person \<Rightarrow> bool"
  assumes "knows knower \<and> \<not> hasCharity knower"
    "\<forall> p. sanctifying p \<longrightarrow> hasCharity p"
  shows "(knows knower \<and> \<not> sanctifying knower) \<and> \<not> (\<forall> p. knows p \<longrightarrow> sanctifying p)"
  using assms by blast

lemma two_distinct_missions_would_make_one_superfluous_if_a_shared_end_exhausted_their_significance:
  fixes wordMission loveMission :: "'kind"
    and sanctifies superfluous :: "'kind \<Rightarrow> bool"
  assumes "wordMission \<noteq> loveMission"
    "sanctifies wordMission \<and> sanctifies loveMission"
    "\<forall> x y. x \<noteq> y \<longrightarrow> sanctifies x \<longrightarrow> sanctifies y \<longrightarrow> superfluous x \<or> superfluous y"
  shows "superfluous wordMission \<or> superfluous loveMission"
  using assms by blast

lemma the_prayer_for_wisdom_to_labour_with_the_petitioner_admits_a_mission_without_bodily_appearance:
  fixes petition :: "'kind"
    and asksSending asksInstruction asksAppearance :: "'kind \<Rightarrow> bool"
  assumes "asksSending petition \<and> asksInstruction petition"
    "\<not> asksAppearance petition"
  shows "(\<exists> p. asksSending p \<and> asksInstruction p \<and> \<not> asksAppearance p) \<and> \<not> (\<forall> p. asksSending p \<longrightarrow> asksAppearance p)"
  using assms by blast

lemma common_new_indwelling_and_distinct_personal_origins_identify_the_two_invisible_missions:
  fixes father son spirit :: "'person"
    and comesFromAnother newDwelling invisibleMission :: "'person \<Rightarrow> bool"
  assumes "comesFromAnother son \<and> comesFromAnother spirit"
    "\<not> comesFromAnother father"
    "newDwelling father \<and> newDwelling son \<and> newDwelling spirit"
    "\<forall> p. invisibleMission p \<longleftrightarrow> newDwelling p \<and> comesFromAnother p"
  shows "(invisibleMission son \<and> invisibleMission spirit) \<and> (newDwelling father \<and> \<not> invisibleMission father)"
  using assms by blast

lemma intellectual_grace_belongs_to_the_spirit_as_a_gift_and_is_appropriated_to_the_word_under_its_specific_character:
  fixes son spirit :: "'person"
    and wisdom :: "'kind"
    and gift intellectual :: "'kind \<Rightarrow> bool"
    and attributedAsGift appropriatedByEffect :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "gift wisdom \<and> intellectual wisdom"
    "\<forall> x. gift x \<longrightarrow> attributedAsGift x spirit"
    "\<forall> x. intellectual x \<longrightarrow> appropriatedByEffect x son"
    "son \<noteq> spirit"
  shows "(attributedAsGift wisdom spirit \<and> appropriatedByEffect wisdom son) \<and> \<not> (\<forall> g p q. attributedAsGift g p \<longrightarrow> appropriatedByEffect g q \<longrightarrow> q = p)"
  using assms by blast

lemma conformity_to_the_word_breathing_love_requires_a_knowledge_that_issues_in_love:
  fixes learner bystander :: "'person"
    and instructed loves experiential conformsWord conformsLove :: "'person \<Rightarrow> bool"
  assumes "(instructed learner \<and> loves learner) \<and> (instructed bystander \<and> \<not> loves bystander)"
    "\<forall> p. experiential p \<longleftrightarrow> instructed p \<and> loves p"
    "\<forall> p. conformsWord p \<longleftrightarrow> experiential p"
    "\<forall> p. conformsLove p \<longleftrightarrow> loves p"
  shows "(conformsWord learner \<and> conformsLove learner) \<and> (instructed bystander \<and> \<not> conformsWord bystander) \<and> \<not> (\<forall> p. instructed p \<longrightarrow> experiential p)"
  using assms by blast

lemma augustines_approval_of_knowing_what_a_vice_is_does_not_approve_the_vice:
  fixes intemperance itsDefinition :: "'kind"
    and known approved :: "'kind \<Rightarrow> bool"
  assumes "known intemperance \<and> known itsDefinition"
    "\<not> approved intemperance \<and> approved itsDefinition"
  shows "(intemperance \<noteq> itsDefinition \<and> approved itsDefinition) \<and> \<not> (\<forall> x. known x \<longrightarrow> approved x)"
  using assms by metis

lemma the_latin_analogy_of_tasted_knowledge_supports_an_exposition_without_determining_the_meaning_of_sirach_in_every_language:
  fixes latin greek :: "'kind"
    and hasWordplay describesExperience :: "'kind \<Rightarrow> bool"
  assumes "hasWordplay latin"
    "\<not> hasWordplay greek"
    "\<forall> language. hasWordplay language \<longrightarrow> describesExperience language"
  shows "(describesExperience latin \<and> \<not> (\<forall> language. hasWordplay language)) \<and> latin \<noteq> greek"
  using a_latin_wordplay_absent_in_greek_cannot_by_itself_establish_a_reading_independent_of_the_language[where supportsWordplay=hasWordplay and latin=latin and greek=greek, OF assms(1,2)] assms by metis

lemma a_common_root_in_sanctifying_grace_gives_coincident_missions_with_distinct_origins_and_effects:
  fixes word love :: "'kind"
    and root illuminated kindled wordSent loveSent :: "'person \<Rightarrow> bool"
    and origin effect :: "'kind \<Rightarrow> 'kind"
  assumes "origin word \<noteq> origin love \<and> effect word \<noteq> effect love"
    "\<forall> p. root p \<longrightarrow> illuminated p \<and> kindled p"
    "\<forall> p. wordSent p \<longleftrightarrow> root p \<and> illuminated p"
    "\<forall> p. loveSent p \<longleftrightarrow> root p \<and> kindled p"
  shows "(origin word \<noteq> origin love \<and> effect word \<noteq> effect love) \<and> (\<forall> p. wordSent p \<longleftrightarrow> loveSent p)"
  using assms by blast

end
