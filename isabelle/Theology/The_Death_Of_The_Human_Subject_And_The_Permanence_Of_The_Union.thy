theory The_Death_Of_The_Human_Subject_And_The_Permanence_Of_The_Union
  imports Order_Of_Assumption Lombard_Death_And_Personal_Union_Arguments Prior_Love_Opened_Access_And_The_Glory_Of_The_Body
begin

lemma the_objection_from_the_fountain_of_life_requires_predication_in_one_respect:
  fixes divinity :: "'r"
    and sourceOfLife dies :: "'r \<Rightarrow> bool"
  assumes "sourceOfLife divinity"
    "\<forall> r. sourceOfLife r \<longrightarrow> \<not> dies r"
  shows "\<not> dies divinity"
  using assms by blast

lemma the_words_about_the_fountain_of_life_exclude_losing_divine_power_when_death_is_predicated_of_its_subject:
  fixes word :: "'s"
    and undergoesDeath givesLife :: "'s \<Rightarrow> bool"
  assumes "undergoesDeath word"
    "givesLife word"
  shows "(undergoesDeath word \<and> givesLife word) \<and> \<not> (\<forall> p. undergoesDeath p \<longrightarrow> \<not> givesLife p)"
proof -
  have limit: "\<not> (\<forall> p. undergoesDeath p \<longrightarrow> \<not> givesLife p)" by (rule the_loss_of_human_life_does_not_end_the_sources_power_to_give_life[where word=word and undergoesDeath=undergoesDeath and givesLife=givesLife, OF assms(1-2)])
  with assms show ?thesis by blast
qed

lemma a_greater_defect_would_be_unfitting_if_fittingness_depended_on_severity_alone:
  fixes illness death :: "'f"
    and moreSevere :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and fitting :: "'f \<Rightarrow> bool"
  assumes "moreSevere death illness"
    "\<not> fitting illness"
    "\<forall> a b. moreSevere a b \<longrightarrow> fitting a \<longrightarrow> fitting b"
  shows "\<not> fitting death"
  using assms by blast

lemma voluntary_acceptance_and_absence_of_death_by_illness_answer_different_questions:
  fixes christ :: "'p"
    and died byIllness willinglyAccepted :: "'p \<Rightarrow> bool"
  assumes "died christ \<and> willinglyAccepted christ"
    "\<not> byIllness christ"
  shows "(died christ \<and> willinglyAccepted christ) \<and> \<not> (\<forall> p. died p \<longrightarrow> byIllness p)"
  using assms by blast

lemma a_prohibition_on_direct_causation_between_opposites_reaches_only_the_direct_relation:
  fixes death life :: "'e"
    and contrary directlyProduces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "contrary death life"
    "\<forall> a b. contrary a b \<longrightarrow> \<not> directlyProduces a b"
  shows "\<not> directlyProduces death life"
  using assms by blast

lemma removing_an_obstacle_to_life_explains_an_indirect_relation_of_death_to_life:
  fixes death penalty life :: "'e"
    and removes obstructs direct :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "removes death penalty"
    "obstructs penalty life"
    "\<not> direct death life"
  shows "(\<exists> middle. removes death middle \<and> obstructs middle life) \<and> \<not> direct death life"
  using assms by blast

lemma the_evangelists_interpretation_can_assign_a_prophetic_sense_to_caiaphass_speech:
  fixes utterance :: "'u"
    and people :: "'p"
    and spokenOf propheticFor :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and construedAsProphecy :: "'u \<Rightarrow> bool"
  assumes "spokenOf utterance people"
    "construedAsProphecy utterance"
    "\<forall> u p. spokenOf u p \<longrightarrow> construedAsProphecy u \<longrightarrow> propheticFor u p"
  shows "\<exists> u. propheticFor u people \<and> spokenOf u people"
  using assms by blast

lemma the_possibility_of_a_phantom_reading_marks_the_evidential_difference_between_disappearance_and_attested_death:
  fixes departure passion :: "'e"
    and suggestsPhantom witnessToMortality :: "'e \<Rightarrow> bool"
    and died rose :: "'e \<Rightarrow> bool"
  assumes "suggestsPhantom departure \<and> \<not> witnessToMortality departure"
    "died passion \<and> rose passion"
    "\<forall> e. died e \<longrightarrow> rose e \<longrightarrow> witnessToMortality e"
  shows "(suggestsPhantom departure \<and> witnessToMortality passion) \<and> departure \<noteq> passion"
  using assms by metis

lemma a_literal_personal_separation_would_follow_if_the_cry_of_abandonment_meant_the_dissolution_of_union:
  fixes cry :: "'t"
    and forsaken united :: "'t \<Rightarrow> bool"
  assumes "forsaken cry"
    "\<forall> t. forsaken t \<longrightarrow> \<not> united t"
  shows "\<not> united cry"
  using assms by blast

lemma abandonment_as_withholding_protection_is_compatible_with_continuing_personal_union:
  fixes died protectedFromDeath united :: "bool"
  assumes "died"
    "protectedFromDeath \<longrightarrow> \<not> died"
    "united"
  shows "\<not> protectedFromDeath \<and> united \<and> \<not> (\<not> protectedFromDeath \<longrightarrow> \<not> united)"
  by (rule the_actual_death_excludes_the_exercise_of_the_protection_that_would_have_prevented_it[where died=died and exertedProtection=protectedFromDeath and united=united, OF assms(1-3)])

lemma loss_of_a_middle_term_ends_union_only_if_the_middle_term_remains_necessary_to_it:
  fixes death :: "'t"
    and soulPresent united :: "'t \<Rightarrow> bool"
  assumes "\<not> soulPresent death"
    "\<forall> t. united t \<longrightarrow> soulPresent t"
  shows "\<not> united death"
  using assms by blast

lemma the_source_of_fleshly_aptitude_at_assumption_need_not_be_a_link_required_to_preserve_the_union:
  fixes orderedToRising personallyUnited :: "bool"
  assumes "orderedToRising"
    "orderedToRising \<longrightarrow> personallyUnited"
  shows "personallyUnited \<and> (\<exists> (present :: bool \<Rightarrow> bool) persists. persists True \<and> \<not> present True \<and> \<not> (\<forall> t. persists t \<longrightarrow> present t))"
proof -
  have model: "\<exists>present begins persists. begins False \<and> present False \<and> (\<forall>t. begins t \<longrightarrow> present t) \<and> persists True \<and> \<not> present True \<and> \<not> (\<forall>t. persists t \<longrightarrow> present t)" by (rule mediation_at_inception_does_not_imply_continued_presence)
  with assms show ?thesis by blast
qed

lemma power_rank_would_entail_living_flesh_only_if_greater_power_ensured_the_same_mode_of_vivification:
  fixes divinity soul :: "'a"
    and stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and necessitatesLife :: "'a \<Rightarrow> bool"
  assumes "stronger divinity soul"
    "necessitatesLife soul"
    "\<forall> a b. stronger a b \<longrightarrow> necessitatesLife b \<longrightarrow> necessitatesLife a"
  shows "necessitatesLife divinity"
  using assms by blast

lemma formal_animation_and_efficient_power_have_different_conditions_for_the_life_of_a_body:
  fixes body :: "'b"
    and animated alive efficientUnion :: "'b \<Rightarrow> bool"
  assumes "\<not> alive body"
    "\<forall> b. animated b \<longrightarrow> alive b"
    "efficientUnion body"
  shows "(efficientUnion body \<and> \<not> animated body) \<and> \<not> (\<forall> b. efficientUnion b \<longrightarrow> animated b)"
  using assms by blast

lemma the_creeds_burial_predicate_requires_a_personal_subject_for_the_body_in_the_tomb:
  fixes burial :: "'t"
    and predicatedOfSon bodilyEvent united :: "'t \<Rightarrow> bool"
  assumes "predicatedOfSon burial"
    "bodilyEvent burial"
    "\<forall> t. predicatedOfSon t \<longrightarrow> bodilyEvent t \<longrightarrow> united t"
  shows "\<exists> t. bodilyEvent t \<and> united t"
  using assms by blast

lemma the_objection_identifies_the_speaker_of_john_ten_with_what_is_sundered_from_the_soul:
  fixes word :: "'p"
    and exercises partedFromSoul :: "'p \<Rightarrow> bool"
  assumes "exercises word"
    "\<forall> p. exercises p \<longrightarrow> partedFromSoul p"
  shows "partedFromSoul word"
  using assms by blast

lemma the_flesh_can_be_the_party_that_parts_with_the_soul_while_the_word_is_the_source_of_its_power:
  fixes flesh word soul :: "'p"
    and laysDown :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and empowers :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "laysDown flesh soul"
    "\<not> laysDown word soul"
    "empowers word flesh"
  shows "(laysDown flesh soul \<and> empowers word flesh) \<and> flesh \<noteq> word"
  using assms by metis

lemma a_new_assumption_of_every_constituent_would_include_a_prior_loss_of_the_soul:
  fixes soul flesh :: "'p"
    and partOfWhole lost :: "'p \<Rightarrow> bool"
    and assumption :: "bool"
  assumes "partOfWhole soul \<and> partOfWhole flesh"
    "assumption \<longrightarrow> (\<forall> p. partOfWhole p \<longrightarrow> lost p)"
    "assumption"
  shows "lost soul \<and> lost flesh"
  using assms by blast

lemma renewed_wholeness_by_reunion_of_parts_can_coexist_with_continuing_assumption_of_the_parts:
  fixes soul flesh :: "'p"
    and partOfWhole lost :: "'p \<Rightarrow> bool"
    and newUnion reunited :: "bool"
  assumes "partOfWhole soul \<and> partOfWhole flesh"
    "newUnion \<longrightarrow> (\<forall> p. partOfWhole p \<longrightarrow> lost p)"
    "\<not> lost soul"
    "reunited"
  shows "reunited \<and> \<not> newUnion"
proof -
  have limit: "\<not> newUnion" by (rule reassuming_the_whole_man_as_a_new_personal_union_would_require_losing_the_soul[where soul=soul and flesh=flesh and partOfWhole=partOfWhole and lost=lost and newPersonalUnion=newUnion, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma identifying_the_word_with_every_united_part_would_identify_him_with_the_form_of_the_body:
  fixes word soul :: "'p"
    and formOfBody :: "'p \<Rightarrow> bool"
  assumes "formOfBody soul"
    "\<not> formOfBody word"
  shows "word \<noteq> soul"
  using assms by metis

lemma having_a_soul_and_being_the_soul_are_distinct_forms_of_predication:
  fixes word soul :: "'p"
    and has :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and formalPrinciple :: "'p \<Rightarrow> bool"
  assumes "has word soul"
    "formalPrinciple soul"
    "\<not> formalPrinciple word"
  shows "has word soul \<and> \<not> (\<forall> a b. has a b \<longrightarrow> a = b)"
  using assms by metis

lemma numerically_distinct_personal_subjects_would_follow_if_separated_parts_had_to_subsist_independently:
  fixes body soul :: "'p"
    and hypostasis :: "'p \<Rightarrow> 'h"
    and separate :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "separate body soul"
    "\<forall> a b. separate a b \<longrightarrow> hypostasis a \<noteq> hypostasis b"
  shows "hypostasis body \<noteq> hypostasis soul"
  using assms by blast

lemma different_locations_of_the_parts_leave_one_hypostasis_as_the_subject_of_burial_and_descent:
  fixes word :: "'h"
    and body soul :: "'p"
    and tomb below :: "'l"
    and whereAt :: "'p \<Rightarrow> 'l"
    and subject :: "'p \<Rightarrow> 'h"
  assumes "whereAt body = tomb"
    "whereAt soul = below"
    "tomb \<noteq> below"
    "subject body = word"
    "subject soul = word"
  shows "(whereAt body \<noteq> whereAt soul \<and> subject body = subject soul) \<and> \<not> (\<forall> a b. whereAt a \<noteq> whereAt b \<longrightarrow> subject a \<noteq> subject b)"
proof -
  have pair: "whereAt body \<noteq> whereAt soul \<and> subject body = subject soul" by (rule different_locations_of_soul_and_body_do_not_require_two_personal_subjects[where word=word and body=body and soul=soul and tomb=tomb and below=below and whereAt=whereAt and subject=subject, OF assms(1-5)])
  then show ?thesis by blast
qed

lemma damascenes_distinct_unions_block_transitivity_of_the_separation:
  fixes word flesh soul :: "'p"
    and united :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "united word flesh \<and> united word soul"
    "\<not> united flesh soul"
  shows "\<not> (\<forall> a b c. united a b \<longrightarrow> united a c \<longrightarrow> united b c)"
  using assms by blast

end
