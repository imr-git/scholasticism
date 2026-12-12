theory Aquinas_NamesOfNatureAndParticipation
  imports Aquinas_TheColumnAndTheNewRelation
begin

lemma damascenes_three_explanations_suggest_an_operation_but_do_not_settle_what_the_name_denotes:
  fixes divineName :: "'kind"
    and operationalOrigin denotesOperation :: "'kind \<Rightarrow> bool"
  assumes "operationalOrigin divineName"
    "\<forall> k. operationalOrigin k \<longrightarrow> denotesOperation k"
  shows "denotesOperation divineName"
  using assms by auto

lemma the_ignorance_of_a_definition_excludes_naming_nature_only_under_a_direct_acquaintance_requirement:
  fixes god :: "'kind"
    and signifiable knownInItself :: "'kind \<Rightarrow> bool"
  assumes "\<not> knownInItself god"
    "\<forall> k. signifiable k \<longrightarrow> knownInItself k"
  shows "\<not> signifiable god"
  using assms by auto

lemma a_name_ascribed_to_a_nature_can_apply_to_multiple_persons_under_one_nature:
  fixes father son :: "'person"
    and divineNature :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and titleOf :: "'kind \<Rightarrow> bool"
  assumes "nature father = divineNature \<and> nature son = divineNature"
    "titleOf divineNature"
  shows "titleOf (nature father) \<and> titleOf (nature son) \<and> nature father = nature son"
  using assms by auto

lemma an_operation_can_ground_a_names_imposition_while_the_term_designates_the_agent:
  fixes name operationDescription natureDescription :: "'kind"
    and imposedFrom signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "imposedFrom name operationDescription"
    "signifies name natureDescription"
    "operationDescription \<noteq> natureDescription"
  shows "(\<exists> x y. imposedFrom name x \<and> signifies name y \<and> x \<noteq> y)"
  using assms by auto

lemma attributing_the_three_word_explanations_to_providence_gives_them_a_common_reference:
  fixes running burning seeing providence :: "'kind"
    and pointsTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "pointsTo running providence \<and> pointsTo burning providence \<and> pointsTo seeing providence"
  shows "\<exists> p. pointsTo running p \<and> pointsTo burning p \<and> pointsTo seeing p"
  using assms by auto

lemma an_effect_derived_description_can_refer_to_a_nature_that_it_does_not_define:
  fixes name :: "'kind"
    and signifiesCause signifiesExcellence signifiesRemoval definesNature :: "'kind \<Rightarrow> bool"
  assumes "signifiesCause name \<and> signifiesExcellence name \<and> signifiesRemoval name"
    "\<not> definesNature name"
  shows "\<exists> n. signifiesCause n \<and> signifiesExcellence n \<and> signifiesRemoval n \<and> \<not> definesNature n"
  using assms by auto

lemma peters_promise_would_distribute_the_name_in_its_full_sense_if_participation_meant_possession_by_nature:
  fixes recipient :: "'person"
    and participates possessesStrictly receivesName :: "'person \<Rightarrow> bool"
  assumes "participates recipient"
    "\<forall> p. participates p \<longrightarrow> possessesStrictly p"
    "\<forall> p. possessesStrictly p \<longrightarrow> receivesName p"
  shows "possessesStrictly recipient \<and> receivesName recipient"
  using assms by auto

lemma the_psalms_plural_supports_grammatical_shareability_but_strict_communication_requires_another_premise:
  fixes title :: "'kind"
    and hasPlural appellative shareableStrictly :: "'kind \<Rightarrow> bool"
  assumes "hasPlural title"
    "\<forall> k. hasPlural k \<longrightarrow> appellative k"
    "\<forall> k. appellative k \<longrightarrow> shareableStrictly k"
  shows "shareableStrictly title"
  using assms by auto

lemma an_operational_origin_settles_shareability_only_if_all_names_drawn_from_effects_have_the_same_referential_scope:
  fixes goodness divineName :: "'kind"
    and derived shareable :: "'kind \<Rightarrow> bool"
  assumes "derived goodness \<and> shareable goodness \<and> derived divineName"
    "\<forall> x y. derived x \<longrightarrow> shareable x \<longrightarrow> derived y \<longrightarrow> shareable y"
  shows "shareable divineName"
  using assms by auto

lemma applying_the_title_to_wood_or_stone_is_compatible_with_its_incommunicability_in_truth:
  fixes idol :: "'person"
    and calledDivine divineByNature :: "'person \<Rightarrow> bool"
  assumes "calledDivine idol"
    "\<not> divineByNature idol"
  shows "\<not> (\<forall> p. calledDivine p \<longrightarrow> divineByNature p)"
  using assms by auto

lemma the_achilles_analogy_separates_receiving_a_name_for_courage_from_being_that_individual:
  fixes achilles soldier :: "'person"
    and courageous calledAchilles :: "'person \<Rightarrow> bool"
  assumes "courageous achilles \<and> courageous soldier \<and> soldier \<noteq> achilles"
    "\<forall> p. courageous p \<longrightarrow> calledAchilles p"
  shows "calledAchilles soldier \<and> \<not> (\<forall> p. calledAchilles p \<longrightarrow> p = achilles)"
  using assms by auto

lemma the_one_divine_nature_can_be_predicated_of_distinct_persons_without_becoming_two_divinities:
  fixes father son :: "'person"
    and godhead :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and byNature :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> son \<and> byNature father \<and> byNature son"
    "\<forall> p. byNature p \<longrightarrow> nature p = godhead"
  shows "(\<exists> p q. p \<noteq> q \<and> byNature p \<and> byNature q) \<and> \<not> (\<exists> p q. byNature p \<and> byNature q \<and> nature p \<noteq> nature q)"
  using assms by metis

lemma the_conferred_title_of_moses_and_the_words_natural_title_have_different_grounds:
  fixes moses word :: "'person"
    and titled natural bestowed bornOfDivineNature :: "'person \<Rightarrow> bool"
  assumes "titled moses \<and> titled word"
    "bestowed moses"
    "\<forall> x. bestowed x \<longrightarrow> \<not> natural x"
    "bornOfDivineNature word"
    "\<forall> x. bornOfDivineNature x \<longrightarrow> natural x"
  shows "(titled moses \<and> \<not> natural moses) \<and> (titled word \<and> natural word \<and> \<not> bestowed word) \<and> \<not> (\<forall> x. titled x \<longrightarrow> bestowed x)"
  using a_divine_name_bestowed_on_moses_does_not_reduce_the_words_divinity_by_birth_to_a_bestowed_title[where moses=moses and word=word and calledGod=titled and byNature=natural and byAppellation=bestowed and bornOfDivineNature=bornOfDivineNature, OF assms] .

lemma plural_grammar_and_real_uniqueness_can_coexist_in_a_nature_name:
  fixes name :: "'kind"
    and uniqueBearer :: "'person"
    and grammaticallyCommon :: "'kind \<Rightarrow> bool"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grammaticallyCommon name"
    "\<forall> p. bears p name \<longrightarrow> p = uniqueBearer"
  shows "grammaticallyCommon name \<and> \<not> (\<exists> p q. bears p name \<and> bears q name \<and> p \<noteq> q)"
  using assms by metis

lemma a_shared_origin_in_effects_does_not_make_every_such_word_a_name_of_a_shareable_perfection:
  fixes good divineName :: "'kind"
    and fromEffects strictlyShareable :: "'kind \<Rightarrow> bool"
  assumes "fromEffects good \<and> strictlyShareable good"
    "fromEffects divineName \<and> \<not> strictlyShareable divineName"
  shows "(\<exists> n. fromEffects n \<and> strictlyShareable n) \<and> \<not> (\<forall> n. fromEffects n \<longrightarrow> strictlyShareable n)"
  using assms by auto

end
