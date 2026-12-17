theory Aquinas_OneInteriorWordAndTheManyThingsItExpresses
  imports Aquinas_OneNativityUnderSeveralNames
begin

lemma a_rule_classifying_every_name_with_a_created_effect_as_essential_would_exclude_that_connotation_from_word:
  fixes word :: "'kind"
    and effect essential personal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. effect n \<longrightarrow> essential n"
    "\<forall> n. personal n \<longrightarrow> \<not> essential n"
    "personal word"
  shows "\<not> effect word"
  using assms by blast

lemma the_word_would_be_temporal_if_every_reference_to_creatures_required_a_created_effect_already_to_exist:
  fixes before :: "'kind"
    and named creatureExists :: "'kind \<Rightarrow> bool"
    and connotes :: "bool"
  assumes "named before"
    "\<not> creatureExists before"
    "\<forall> t. connotes \<longrightarrow> named t \<longrightarrow> creatureExists t"
  shows "\<not> connotes"
  using assms by blast

lemma if_the_object_expressed_were_always_the_source_then_the_word_would_proceed_from_a_creature:
  fixes word creature :: "'kind"
    and expresses comesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. expresses x y \<longrightarrow> comesFrom x y"
    "\<not> comesFrom word creature"
  shows "\<not> expresses word creature"
  using assms by blast

lemma assigning_distinct_words_to_every_pair_of_distinct_objects_would_multiply_words_as_it_multiplies_ideas:
  fixes first second :: "'person"
    and wordFor :: "'person \<Rightarrow> 'kind"
  assumes "first \<noteq> second"
    "\<forall> x y. wordFor x = wordFor y \<longrightarrow> x = y"
  shows "wordFor first \<noteq> wordFor second"
  using assms by blast

lemma a_known_possibility_without_existence_forces_a_choice_about_the_scope_of_expression:
  fixes possible :: "'kind"
    and known expressed actual :: "'kind \<Rightarrow> bool"
  assumes "known possible"
    "\<not> actual possible"
    "\<forall> x. known x \<longrightarrow> expressed x"
  shows "expressed possible \<and> \<not> (\<forall> x. expressed x \<longrightarrow> actual x)"
  using assms by blast

lemma augustines_reason_for_translating_logos_as_word_requires_the_creative_power_in_addition_to_relation_to_the_father:
  fixes merelyConsidered made :: "'kind"
    and reason effective :: "'kind \<Rightarrow> bool"
  assumes "reason merelyConsidered \<and> \<not> effective merelyConsidered"
    "effective made"
  shows "(\<exists> x. effective x) \<and> \<not> (\<forall> x. reason x \<longrightarrow> effective x)"
  using assms by blast

lemma one_intellectual_act_can_represent_the_father_and_two_distinct_creatures_in_the_same_concept:
  fixes father first second :: "'person"
    and divineAct :: "'kind"
    and actFor :: "'person \<Rightarrow> 'kind"
    and conceptOf :: "'kind \<Rightarrow> 'kind"
  assumes "\<forall> p. actFor p = divineAct"
    "first \<noteq> second"
  shows "(conceptOf (actFor father) = conceptOf (actFor first) \<and> conceptOf (actFor first) = conceptOf (actFor second)) \<and> \<not> (\<forall> p q. conceptOf (actFor p) = conceptOf (actFor q) \<longrightarrow> p = q)"
  using assms by metis

lemma the_one_word_expresses_the_unmade_father_and_is_both_expressive_and_productive_of_the_creatures_god_makes:
  fixes word :: "'kind"
    and father :: "'person"
    and creature known :: "'person \<Rightarrow> bool"
    and expresses produces :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. creature p \<longrightarrow> known p"
    "\<forall> p. known p \<longrightarrow> expresses word p"
    "\<forall> p. creature p \<longrightarrow> expresses word p \<longrightarrow> produces word p"
    "expresses word father"
    "\<not> produces word father"
  shows "(\<forall> p. creature p \<longrightarrow> expresses word p \<and> produces word p) \<and> \<not> (\<forall> p. expresses word p \<longrightarrow> produces word p)"
  using the_one_word_expresses_creatures[where word=word and father=father and creature=creature and knownMade=known and expresses=expresses and produces=produces, OF assms(1-4)] assms(5) by blast

lemma a_personal_term_can_select_the_begotten_creator_while_its_creative_predicate_belongs_to_another_person_too:
  fixes father son :: "'person"
    and begotten creator :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. begotten p \<longleftrightarrow> p = son"
    "creator father \<and> creator son"
    "father \<noteq> son"
  shows "(\<forall> p. (begotten p \<and> creator p) \<longleftrightarrow> p = son) \<and> \<not> (\<forall> p. creator p \<longrightarrow> begotten p)"
  using assms by metis

lemma an_immanent_act_can_refer_to_the_creature_before_a_transitive_effect_supports_a_temporal_title:
  fixes prior later :: "'kind"
    and known existsAt external :: "'kind \<Rightarrow> bool"
  assumes "known prior \<and> known later"
    "\<not> existsAt prior \<and> existsAt later"
    "\<forall> t. external t \<longleftrightarrow> existsAt t"
  shows "(known prior \<and> \<not> external prior) \<and> external later \<and> \<not> (\<forall> t. known t \<longrightarrow> external t)"
  using assms by blast

lemma knowing_the_creature_in_its_divine_cause_yields_expression_without_reception_from_the_creature:
  fixes god creature word :: "'kind"
    and selfKnown powerKnown :: "'kind \<Rightarrow> bool"
    and effectOf knownIn expresses fromSource :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "selfKnown god"
    "\<forall> p. selfKnown p \<longrightarrow> powerKnown p"
    "\<forall> a x. powerKnown a \<longrightarrow> effectOf x a \<longrightarrow> knownIn x a"
    "effectOf creature god"
    "\<forall> x. knownIn x god \<longrightarrow> expresses word x"
    "\<not> fromSource word creature"
  shows "(knownIn creature god \<and> expresses word creature) \<and> \<not> (\<forall> x. expresses word x \<longrightarrow> fromSource word x)"
  using knowledge_of_power_includes_its_effects[where god=god and perfectlyKnown=selfKnown and powerKnown=powerKnown and effectOf=effectOf and knownIn=knownIn, OF assms(1-3)] assms(4-6) by blast

lemma two_different_ideal_respects_can_terminate_in_one_word_as_divine_art:
  fixes first second :: "'person"
    and word :: "'kind"
    and through knownIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and exemplar respect :: "'person \<Rightarrow> 'kind"
  assumes "first \<noteq> second"
    "through first word \<and> through second word"
    "\<forall> x. through x word \<longrightarrow> exemplar x = word"
    "\<forall> x. through x word \<longrightarrow> knownIn x (exemplar x)"
    "respect first \<noteq> respect second"
  shows "(respect first \<noteq> respect second \<and> exemplar first = exemplar second) \<and> knownIn first word \<and> knownIn second word"
  using the_unvarying_exemplars_in_the_one_living_word_do_not_multiply_the_divine_art_by_the_number_of_works[where first=first and second=second and word=word and madeThrough=through and knownIn=knownIn and exemplar=exemplar, OF assms(1-4)] assms(5) by blast

lemma equal_reach_of_knowledge_and_expression_includes_unmade_possibles_without_producing_them:
  fixes possible :: "'kind"
    and known expressed made actual :: "'kind \<Rightarrow> bool"
    and perfect :: "bool"
  assumes "perfect"
    "\<forall> x. known x \<longrightarrow> \<not> expressed x \<longrightarrow> \<not> perfect"
    "\<forall> x. expressed x \<longrightarrow> \<not> known x \<longrightarrow> \<not> perfect"
    "known possible \<and> \<not> actual possible"
    "\<forall> x. made x \<longrightarrow> actual x"
  shows "(\<forall> x. known x \<longleftrightarrow> expressed x) \<and> (expressed possible \<and> \<not> made possible) \<and> \<not> (\<forall> x. expressed x \<longrightarrow> made x)"
  using the_words_perfect_expression_excludes_both_omission_and_excess_in_knowledge[where fatherKnows=known and wordKnows=expressed and perfect=perfect, OF assms(1-3)] assms(4,5) by blast

end
