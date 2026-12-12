theory Aquinas_OneNativityUnderSeveralNames
  imports Aquinas_TheUtteredSignAndTheInteriorWord
begin

lemma extending_the_accidental_mode_of_a_human_concept_to_every_word_would_exclude_a_subsisting_son:
  fixes son human :: "'kind"
    and verbal subsists :: "'kind \<Rightarrow> bool"
  assumes "verbal human \<and> \<not> subsists human"
    "\<forall> p. verbal p \<longrightarrow> \<not> subsists p"
    "subsists son"
  shows "\<not> verbal son \<and> son \<noteq> human"
  using assms by metis

lemma the_condemnation_of_one_mode_would_reach_every_utterance_only_under_a_universal_identification_with_it:
  fixes utterance condemnedMode admissible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> m. utterance m \<longrightarrow> condemnedMode m"
    "\<forall> m. condemnedMode m \<longrightarrow> \<not> admissible m"
  shows "\<not> (\<exists> m. utterance m \<and> admissible m)"
  using assms by blast

lemma a_new_name_would_increase_the_number_of_properties_under_an_injective_assignment_from_names:
  fixes word son :: "'kind"
    and property :: "'kind \<Rightarrow> 'person"
  assumes "word \<noteq> son"
    "\<forall> x y. property x = property y \<longrightarrow> x = y"
  shows "property word \<noteq> property son"
  using assms by blast

lemma the_universal_rule_that_every_knower_produces_a_distinct_word_would_give_a_second_word_from_the_son:
  fixes son :: "'person"
    and understands word :: "'person \<Rightarrow> bool"
    and produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "understands son \<and> word son"
    "\<forall> p. understands p \<longrightarrow> (\<exists> w. word w \<and> produces p w)"
    "\<forall> p. \<not> produces p p"
  shows "\<exists> x y. word x \<and> word y \<and> x \<noteq> y"
  using assms by metis

lemma using_both_occurrences_as_one_proper_personal_title_would_give_the_title_two_distinct_bearers:
  fixes son spirit :: "'person"
    and word :: "'person \<Rightarrow> bool"
  assumes "word son \<and> word spirit"
    "spirit \<noteq> son"
  shows "\<not> (\<forall> p. word p \<longrightarrow> p = son)"
  using assms by blast

lemma one_latin_word_for_two_greek_terms_does_not_establish_the_transfer_of_a_proper_title:
  fixes logos rhema latinWord :: "'kind"
    and rendering :: "'kind \<Rightarrow> 'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and son spirit :: "'person"
  assumes "rendering logos = latinWord \<and> rendering rhema = latinWord"
    "bearer logos = son \<and> bearer rhema = spirit"
    "son \<noteq> spirit"
  shows "(rendering logos = rendering rhema \<and> logos \<noteq> rhema) \<and> \<not> (\<forall> a c. rendering a = rendering c \<longrightarrow> bearer a = bearer c)"
  using assms by metis

lemma augustines_exclusive_word_titles_the_son_without_distributing_over_the_common_nature:
  fixes father son :: "'person"
    and word :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "word son"
    "\<forall> p. word p \<longrightarrow> p = son"
    "father \<noteq> son"
    "nature son = nature father"
  shows "\<not> word father \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> word p \<longrightarrow> word q)"
  using the_personal_term_word_is_not_distributed_with_the_essence[where father=father and son=son and word=word and nature=nature] assms by metis

lemma the_intellectual_mode_of_generation_identifies_a_unique_word_without_excluding_a_second_personal_procession:
  fixes son spirit :: "'person"
    and verbal intellectual generated :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. verbal p \<longleftrightarrow> intellectual p"
    "\<forall> p. intellectual p \<longrightarrow> generated p"
    "\<forall> p. generated p \<longrightarrow> p = son"
    "intellectual son"
    "spirit \<noteq> son"
  shows "(\<forall> p. verbal p \<longleftrightarrow> p = son) \<and> \<not> verbal spirit"
  using the_word_uniquely_names_the_son[where son=son and verbal=verbal and intellectualOrigin=intellectual and generated=generated, OF assms(1-4)] assms(5) by blast

lemma the_identity_of_understanding_and_being_in_god_blocks_the_transfer_of_accidental_conception_from_the_human_case:
  fixes word human divineAct divineBeing :: "'kind"
    and belongs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and subsists :: "'kind \<Rightarrow> bool"
  assumes "divineAct = divineBeing"
    "belongs word divineAct"
    "\<forall> x. belongs x divineBeing \<longrightarrow> subsists x"
    "\<not> subsists human"
  shows "subsists word \<and> (word \<noteq> human \<and> \<not> (\<forall> x. belongs x divineAct \<longrightarrow> \<not> subsists x))"
  using assms by metis

lemma sharing_a_general_term_for_emanation_does_not_extend_the_condemnation_to_every_mode_of_emanation:
  fixes valentinian filial :: "'kind"
    and utterance aeonic repudiated :: "'kind \<Rightarrow> bool"
  assumes "utterance valentinian \<and> utterance filial"
    "aeonic valentinian \<and> \<not> aeonic filial"
    "\<forall> x. repudiated x \<longleftrightarrow> aeonic x"
  shows "(repudiated valentinian \<and> \<not> repudiated filial) \<and> \<not> (\<forall> x. utterance x \<longrightarrow> repudiated x)"
  using assms by blast

lemma the_four_titles_of_the_son_can_express_four_aspects_of_one_nativity:
  fixes son radiance image word :: "'kind"
    and nativity :: "'person"
    and aspect :: "'kind \<Rightarrow> 'kind"
    and property :: "'kind \<Rightarrow> 'person"
  assumes "aspect son \<noteq> aspect word \<and> aspect radiance \<noteq> aspect image"
    "property son = nativity \<and> property radiance = nativity \<and> property image = nativity \<and> property word = nativity"
  shows "(property son = property word \<and> property radiance = property image) \<and> \<not> (\<forall> a c. property a = property c \<longrightarrow> aspect a = aspect c)"
  using assms by metis

lemma the_son_is_intelligent_by_the_common_nature_without_begetting_a_further_word:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and knows :: "'kind \<Rightarrow> bool"
    and produces :: "'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "knows (nature father)"
    "produces father"
    "\<not> produces son"
  shows "knows (nature son) \<and> father \<noteq> son \<and> \<not> (\<forall> p. knows (nature p) \<longrightarrow> produces p)"
  using the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son[where father=father and son=son and nature=nature and personal=knows and paternal=produces, OF assms] .

lemma creation_and_preservation_are_two_effects_under_the_command_in_the_gloss_on_hebrews:
  fixes birth later :: "'kind"
    and firstProduced kept existsAt :: "'kind \<Rightarrow> bool"
  assumes "firstProduced birth"
    "existsAt later"
    "\<forall> t. existsAt t \<longrightarrow> kept t"
  shows "(firstProduced birth \<and> kept later) \<and> (\<forall> t. \<not> kept t \<longrightarrow> \<not> existsAt t)"
  using assms by blast

lemma manifesting_the_son_can_ground_a_figurative_title_while_leaving_the_personal_word_unique:
  fixes spirit son :: "'person"
    and manifests :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and figurative personalWord :: "'person \<Rightarrow> bool"
  assumes "manifests spirit son"
    "\<forall> p. manifests p son \<longrightarrow> figurative p"
    "\<forall> p. personalWord p \<longleftrightarrow> p = son"
    "spirit \<noteq> son"
  shows "(figurative spirit \<and> \<not> personalWord spirit) \<and> personalWord son"
  using assms by blast

end
