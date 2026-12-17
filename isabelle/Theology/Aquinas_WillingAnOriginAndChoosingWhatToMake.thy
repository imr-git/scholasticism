theory Aquinas_WillingAnOriginAndChoosingWhatToMake
  imports Aquinas_NamingAnOrderOfOriginByAnAct
begin

lemma excluding_unwilling_generation_implies_willing_concurrence_but_leaves_its_causality_open:
  fixes generation :: "'kind"
    and unwilling willing constrained :: "'kind \<Rightarrow> bool"
  assumes "unwilling generation \<or> willing generation"
    "\<forall> x. unwilling x \<longrightarrow> constrained x"
    "\<not> constrained generation"
  shows "willing generation \<and> \<not> unwilling generation"
  using assms by blast

lemma reading_the_genitive_in_colossians_as_a_productive_source_would_make_love_a_principle_of_birth:
  fixes love birth :: "'kind"
    and genitive efficient :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and voluntary :: "'kind \<Rightarrow> bool"
  assumes "genitive birth love"
    "\<forall> a b. genitive a b \<longrightarrow> efficient b a"
    "\<forall> x. efficient love x \<longrightarrow> voluntary x"
  shows "efficient love birth \<and> voluntary birth"
  using assms by blast

lemma procession_as_love_would_be_voluntary_in_the_objectors_sense_if_that_sense_extends_to_every_love:
  fixes procession :: "'kind"
    and asLove ofWill canBeOtherwise :: "'kind \<Rightarrow> bool"
  assumes "asLove procession"
    "\<forall> x. asLove x \<longrightarrow> ofWill x"
    "\<forall> x. ofWill x \<longrightarrow> canBeOtherwise x"
  shows "ofWill procession \<and> canBeOtherwise procession"
  using assms by blast

lemma a_universal_rule_for_voluntarily_uttered_words_would_extend_to_the_divine_word_only_under_the_same_reading_of_word:
  fixes divineWord :: "'kind"
    and intellectualWord chosenSpeech natural :: "'kind \<Rightarrow> bool"
  assumes "intellectualWord divineWord"
    "\<forall> x. intellectualWord x \<longrightarrow> chosenSpeech x"
    "\<forall> x. chosenSpeech x \<longrightarrow> \<not> natural x"
  shows "chosenSpeech divineWord \<and> \<not> natural divineWord"
  using assms by blast

lemma the_objection_forces_voluntary_generation_only_by_making_its_two_alternatives_exhaustive:
  fixes birth :: "'kind"
    and voluntary necessary :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. \<not> voluntary x \<longrightarrow> necessary x"
    "\<not> necessary birth"
  shows "voluntary birth \<and> \<not> (\<not> voluntary birth \<and> \<not> necessary birth)"
  using assms by blast

lemma the_questions_of_orosius_exclude_both_compulsion_and_a_choice_temporally_prior_to_wisdom:
  fixes birth :: "'kind"
    and chosen constrained :: "'kind \<Rightarrow> bool"
    and existsWisdom wills :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsWisdom t"
    "chosen birth \<longrightarrow> (\<exists> t. wills t \<and> \<not> existsWisdom t)"
    "\<not> constrained birth"
  shows "\<not> chosen birth \<and> \<not> constrained birth"
  using assms by blast

lemma the_counterexample_of_willing_ones_underived_deity_separates_concurrence_from_productive_choice:
  fixes deity generation :: "'kind"
    and willinglyHeld producedByChoice :: "'kind \<Rightarrow> bool"
  assumes "willinglyHeld deity \<and> willinglyHeld generation"
    "\<not> producedByChoice deity"
  shows "(willinglyHeld generation \<and> willinglyHeld deity) \<and> \<not> (\<forall> x. willinglyHeld x \<longrightarrow> producedByChoice x)"
  using the_counterquestion_rejects_voluntary_constitution_of_deity[where deity=deity and willinglyHeld=willinglyHeld and producedByChoice=producedByChoice] assms by blast

lemma one_natural_form_and_several_conceived_designs_give_different_scopes_to_likeness_of_effect_and_agent:
  fixes workA workB naturalForm :: "'kind"
    and design realized :: "'kind \<Rightarrow> 'kind"
  assumes "design workA \<noteq> design workB"
    "\<forall> w. realized w = design w"
  shows "realized workA \<noteq> realized workB \<and> \<not> (\<forall> w. realized w = naturalForm)"
  using assms by metis

lemma a_creature_formed_as_willed_and_a_son_born_with_the_fathers_nature_block_the_arian_classification_of_the_two_in_one_way:
  fixes father son creature :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and birthFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and created accordingToWill :: "'person \<Rightarrow> bool"
  assumes "birthFrom son father"
    "\<forall> x y. birthFrom x y \<longrightarrow> nature x = nature y"
    "created creature"
    "\<forall> x. created x \<longrightarrow> accordingToWill x"
    "nature creature \<noteq> nature father"
  shows "(nature son = nature father \<and> accordingToWill creature) \<and> son \<noteq> creature \<and> \<not> (\<forall> x. accordingToWill x \<longrightarrow> nature x = nature father)"
  using genesis_by_natural_birth_and_creation_by_will_do_not_give_all_willed_things_the_nature_of_the_father[where father=father and son=son and creature=creature and nature=nature and birthFrom=birthFrom and created=created and accordingToWill=accordingToWill] assms by blast

lemma the_context_of_hilarys_unwilling_father_excludes_constraint_and_an_antecedent_choice_without_removing_concurrence:
  fixes generation :: "'kind"
    and wills existsSon generates :: "'kind \<Rightarrow> bool"
    and priorChoice :: "bool"
  assumes "generates generation"
    "\<forall> t. existsSon t"
    "\<forall> t. generates t \<longrightarrow> wills t"
    "priorChoice \<longrightarrow> (\<exists> t. wills t \<and> \<not> existsSon t)"
  shows "(wills generation \<and> existsSon generation) \<and> \<not> priorChoice \<and> \<not> (\<forall> t. generates t \<longrightarrow> \<not> wills t)"
  using hilarys_willing_generation_does_not_make_the_son_the_product_of_an_antecedent_creative_choice[where generation=generation and wills=wills and existsSon=existsSon and generates=generates and priorChoice=priorChoice] assms by blast

lemma the_beloved_son_reading_of_colossians_requires_no_parenthood_of_the_holy_spirit:
  fixes father son spirit :: "'person"
    and loves begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loves father son"
    "begets father son"
    "\<forall> p. begets p son \<longrightarrow> p = father"
    "spirit \<noteq> father"
  shows "(loves father son \<and> begets father son) \<and> \<not> begets spirit son \<and> \<not> (loves father son \<longrightarrow> begets spirit son)"
  using assms by blast

lemma an_essential_reading_of_colossians_can_identify_love_with_substance_without_turning_substance_into_an_efficient_begetter:
  fixes father son :: "'person"
    and love nature :: "'person \<Rightarrow> 'kind"
    and fromReality :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "love father = nature father"
    "fromReality son (love father)"
    "\<not> produces (nature father) son"
  shows "fromReality son (nature father) \<and> \<not> (\<forall> k. fromReality son k \<longrightarrow> produces k son)"
  using simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians[where father=father and son=son and love=love and nature=nature and fromReality=fromReality] assms by blast

lemma love_proceeding_through_the_will_can_be_natural_when_its_object_is_divine_self_love:
  fixes selfLove creatureChoice spiritProcession :: "'kind"
    and ofWill natural differentPossible :: "'kind \<Rightarrow> bool"
    and followsLove :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "ofWill selfLove \<and> natural selfLove \<and> ofWill creatureChoice \<and> differentPossible creatureChoice"
    "followsLove spiritProcession selfLove"
    "\<forall> x y. followsLove x y \<longrightarrow> natural y \<longrightarrow> natural x"
    "\<forall> x. natural x \<longrightarrow> \<not> differentPossible x"
  shows "natural spiritProcession \<and> \<not> (\<forall> x. ofWill x \<longrightarrow> differentPossible x) \<and> creatureChoice \<noteq> selfLove"
  using assms by metis

lemma a_word_conceived_in_natural_self_understanding_is_not_a_counterexample_to_the_naturality_of_first_principles:
  fixes selfUnderstanding divineWord :: "'kind"
    and naturalKnowledge naturalWord :: "'kind \<Rightarrow> bool"
    and conceivedIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "naturalKnowledge selfUnderstanding"
    "conceivedIn divineWord selfUnderstanding"
    "\<forall> w k. conceivedIn w k \<longrightarrow> naturalKnowledge k \<longrightarrow> naturalWord w"
  shows "naturalWord divineWord \<and> \<not> (\<forall> w k. conceivedIn w k \<longrightarrow> \<not> naturalWord w)"
  using assms by blast

lemma absolute_necessity_of_begetting_can_hold_without_compulsion_or_dependence_on_an_ulterior_end:
  fixes birth :: "'kind"
    and occurs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and forced forAnEnd :: "'kind \<Rightarrow> bool"
  assumes "\<forall> state. occurs birth state"
    "\<not> forced birth"
    "\<not> forAnEnd birth"
  shows "(\<not> (\<exists> state. \<not> occurs birth state) \<and> \<not> (forced birth \<or> forAnEnd birth)) \<and> \<not> (\<forall> x. (\<forall> state. occurs x state) \<longrightarrow> forced x \<or> forAnEnd x)"
  using assms by blast

end
