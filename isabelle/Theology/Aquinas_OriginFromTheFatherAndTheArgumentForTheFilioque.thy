theory Aquinas_OriginFromTheFatherAndTheArgumentForTheFilioque
  imports Aquinas_TheCommonWordsAndTheProperNameHolySpirit
begin

lemma requiring_explicit_scriptural_words_for_every_confession_would_exclude_an_uncited_formula:
  fixes fromFather fromSon :: "'kind"
    and expressed confessed :: "'kind \<Rightarrow> bool"
  assumes "expressed fromFather \<and> \<not> expressed fromSon"
    "\<forall> f. confessed f \<longrightarrow> expressed f"
  shows "expressed fromFather \<and> \<not> confessed fromSon"
  using assms by blast

lemma a_prohibition_of_every_new_creedal_phrase_would_apply_to_the_latin_addition:
  fixes creed phrase :: "'kind"
    and alreadyIn added prohibited :: "'kind \<Rightarrow> bool"
  assumes "alreadyIn creed \<and> \<not> alreadyIn phrase"
    "added phrase"
    "\<forall> f. added f \<longrightarrow> prohibited f"
  shows "prohibited phrase \<and> phrase \<noteq> creed"
  using assms by metis

lemma damascenes_two_spirit_titles_alone_admit_a_model_reserving_origin_to_the_father:
  fixes father son spirit :: "'person"
    and spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "spiritOf spirit father"
    "spiritOf spirit son"
    "father \<noteq> son"
  shows "\<exists> source::'person \<Rightarrow> bool. source father \<and> \<not> source son \<and> spiritOf spirit father \<and> spiritOf spirit son \<and> \<not> (\<forall> p. spiritOf spirit p \<longrightarrow> source p)"
  using the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father[where father=father and son=son and spirit=spirit and spiritOf=spiritOf, OF assms] .

lemma the_testimony_about_remaining_in_the_son_excludes_origin_from_him_only_if_remaining_and_origin_are_incompatible:
  fixes father son spirit :: "'person"
    and remains proceeds :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "proceeds spirit father \<and> remains spirit son"
    "\<forall> p q. remains p q \<longrightarrow> \<not> proceeds p q"
  shows "proceeds spirit father \<and> \<not> proceeds spirit son"
  using assms by blast

lemma using_vocal_breath_as_the_governing_analogy_would_transfer_the_wrong_direction_of_dependence:
  fixes human divine :: "'kind"
    and breathFromWord :: "'kind \<Rightarrow> bool"
  assumes "\<not> breathFromWord human"
    "breathFromWord divine \<longrightarrow> breathFromWord human"
  shows "\<not> breathFromWord divine"
  using assms by blast

lemma a_second_completing_source_is_superfluous_if_the_first_already_supplies_every_perfection:
  fixes supplied addedToComplete :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. supplied p"
    "\<forall> p. addedToComplete p \<longrightarrow> \<not> supplied p"
  shows "\<not> (\<exists> p. addedToComplete p)"
  using assms by blast

lemma distinct_modes_of_origin_would_distinguish_their_subjects_without_a_further_personal_source_under_anselms_premise:
  fixes son spirit :: "'person"
    and birth procession :: "'kind"
    and mode :: "'person \<Rightarrow> 'kind"
  assumes "mode son = birth"
    "mode spirit = procession"
    "birth \<noteq> procession"
  shows "son \<noteq> spirit"
  using assms by metis

lemma the_quicumque_confesses_procession_from_both_while_excluding_creation_and_filiation:
  fixes father son spirit :: "'person"
    and proceeds :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and made created begotten :: "'person \<Rightarrow> bool"
  assumes "proceeds spirit father \<and> proceeds spirit son"
    "\<not> made spirit \<and> \<not> created spirit \<and> \<not> begotten spirit"
  shows "(proceeds spirit father \<and> proceeds spirit son) \<and> (\<not> made spirit \<and> \<not> created spirit) \<and> \<not> (\<forall> p. proceeds p father \<longrightarrow> begotten p)"
  using assms by blast

lemma the_fathers_two_nonopposed_relations_are_a_counterexample_to_counting_persons_by_distinct_relations_alone:
  fixes paternity spiration :: "'kind"
    and father :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
    and opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "paternity \<noteq> spiration"
    "bearer paternity = father \<and> bearer spiration = father"
    "\<not> opposed paternity spiration"
  shows "(bearer paternity = bearer spiration \<and> \<not> opposed paternity spiration) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> x = y)"
  using assms by metis

lemma from_distinct_persons_and_opposition_of_origin_only_the_son_to_spirit_direction_remains:
  fixes son spirit :: "'person"
    and originates opposes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "son \<noteq> spirit"
    "\<forall> p q. p \<noteq> q \<longrightarrow> opposes p q"
    "\<forall> p q. opposes p q \<longrightarrow> originates p q \<or> originates q p"
    "\<not> originates spirit son"
  shows "(opposes son spirit \<and> originates son spirit) \<and> \<not> originates spirit son"
  using the_latin_argument_for_procession_from_the_son[where son=son and spirit=spirit and originates=originates and opposed=opposes, OF assms] assms(1,2,4) by blast

lemma the_love_of_an_object_requires_its_intellectual_presentation_under_the_psychological_argument:
  fixes object :: "'kind"
    and son spirit :: "'person"
    and loves apprehends :: "'kind \<Rightarrow> bool"
    and depends originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loves object"
    "\<forall> x. loves x \<longrightarrow> apprehends x"
    "\<forall> x. loves x \<longrightarrow> apprehends x \<longrightarrow> depends spirit son"
    "\<forall> p q. depends p q \<longrightarrow> originates q p"
  shows "apprehends object \<and> depends spirit son \<and> originates son spirit"
  using assms by blast

lemma the_blacksmiths_many_knives_do_not_meet_the_immateriality_premise_of_the_argument_from_order:
  fixes knives persons :: "'kind"
    and fromOne material ordered byOrigin :: "'kind \<Rightarrow> bool"
  assumes "fromOne knives \<and> material knives \<and> \<not> ordered knives"
    "fromOne persons \<and> \<not> material persons"
    "\<forall> p. fromOne p \<longrightarrow> \<not> ordered p \<longrightarrow> material p"
    "ordered persons \<longrightarrow> byOrigin persons"
  shows "(ordered persons \<and> byOrigin persons) \<and> \<not> (\<forall> p. fromOne p \<longrightarrow> ordered p)"
  using assms by blast

lemma the_broad_latin_rule_from_any_origin_to_procession_does_not_make_every_mode_of_origin_identical:
  fixes ray stream :: "'kind"
    and origin procession :: "'kind \<Rightarrow> bool"
    and mode :: "'kind \<Rightarrow> 'kind"
  assumes "origin ray \<and> origin stream"
    "\<forall> x. origin x \<longrightarrow> procession x"
    "mode ray \<noteq> mode stream"
  shows "(procession ray \<and> procession stream) \<and> \<not> (\<forall> x y. procession x \<longrightarrow> procession y \<longrightarrow> mode x = mode y)"
  using assms by blast

lemma the_sons_receiving_clause_supplies_a_separate_interpretive_premise_beyond_the_fathers_explicit_mention:
  fixes father son :: "'person"
    and source receptionFrom :: "'person \<Rightarrow> bool"
  assumes "source father"
    "receptionFrom son"
    "\<forall> x. receptionFrom x \<longrightarrow> source x"
    "son \<noteq> father"
  shows "(source father \<and> source son) \<and> \<not> (\<forall> p. source p \<longrightarrow> p = father)"
  using affirming_one_source_does_not_encode_its_exclusivity[where father=father and son=son and source=source] assms by blast

lemma the_sons_self_knowledge_blocks_an_unqualified_exclusion_in_the_matthew_parallel:
  fixes father son :: "'kind"
    and knowsSon :: "'kind \<Rightarrow> bool"
  assumes "knowsSon son"
    "son \<noteq> father"
  shows "\<not> (\<forall> p. knowsSon p \<longrightarrow> p = father)"
  using a_subject_exclusion_in_matthew_would_make_the_father_the_only_knower_even_for_a_common_act[where father=father and spirit=son and knowsSon=knowsSon] assms by blast

lemma chalcedons_explanation_of_the_earlier_creed_distinguishes_additional_words_from_a_different_faith:
  fixes clarification :: "'kind"
    and added contrary censured :: "'kind \<Rightarrow> bool"
  assumes "added clarification"
    "\<not> contrary clarification"
    "\<forall> f. censured f \<longrightarrow> contrary f"
  shows "(\<exists> f. added f \<and> \<not> censured f) \<and> \<not> (\<forall> f. added f \<longrightarrow> censured f)"
  using addition_alone_is_insufficient_on_the_contrary_teaching_rule[where addition=clarification and further=added and contrary=contrary and censuredByRule=censured, OF assms] by blast

lemma refusing_a_formula_and_asserting_its_negation_are_two_different_attitudes:
  fixes undecided :: "'kind"
    and affirms denies :: "'kind \<Rightarrow> bool"
  assumes "\<not> affirms undecided \<and> \<not> denies undecided"
  shows "\<not> (\<forall> x. \<not> affirms x \<longrightarrow> denies x)"
  using assms by blast

lemma theodoret_and_john_can_affirm_the_title_spirit_of_the_son_on_different_accounts_of_through_the_son:
  fixes hypostatic economic :: "'kind"
    and throughSon :: "'kind \<Rightarrow> bool"
  assumes "\<not> throughSon hypostatic \<and> throughSon economic"
  shows "hypostatic \<noteq> economic \<and> \<not> (\<forall> s t. throughSon s \<longrightarrow> throughSon t)"
  using assms by metis

lemma the_son_who_remains_in_the_father_defeats_the_general_exclusion_from_remaining_to_no_origin:
  fixes son father spirit :: "'person"
    and remains proceeds :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "remains son father \<and> proceeds son father"
    "remains spirit son"
  shows "remains spirit son \<and> \<not> (\<forall> x y. remains x y \<longrightarrow> \<not> proceeds x y)"
  using assms by blast

lemma the_order_of_breath_and_voice_does_not_explain_the_order_of_love_and_the_mental_word:
  fixes voice mind :: "'kind"
    and fromWord :: "'kind \<Rightarrow> bool"
  assumes "\<not> fromWord voice"
    "fromWord mind"
  shows "mind \<noteq> voice \<and> \<not> (\<forall> x. \<not> fromWord x)"
  using assms by metis

lemma sharing_one_spirative_power_does_not_distribute_the_sons_own_generation_to_himself:
  fixes spiration begettingSon :: "'kind"
    and paternal filial opposed :: "'kind \<Rightarrow> bool"
  assumes "paternal spiration \<and> paternal begettingSon"
    "\<not> opposed spiration \<and> opposed begettingSon"
    "\<forall> x. paternal x \<longrightarrow> \<not> opposed x \<longrightarrow> filial x"
    "\<not> filial begettingSon"
  shows "filial spiration \<and> \<not> (\<forall> x. paternal x \<longrightarrow> filial x)"
  using assms by blast

lemma the_latin_account_of_the_two_origins_distinguishes_them_by_the_presence_of_the_son_among_the_spirits_sources:
  fixes father son spirit :: "'person"
    and sourceOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sourceOf father son \<and> \<not> sourceOf son son"
    "sourceOf father spirit \<and> sourceOf son spirit"
  shows "(sourceOf father son \<and> sourceOf father spirit) \<and> \<not> (\<forall> p. sourceOf p son \<longleftrightarrow> sourceOf p spirit)"
  using assms by blast

end
