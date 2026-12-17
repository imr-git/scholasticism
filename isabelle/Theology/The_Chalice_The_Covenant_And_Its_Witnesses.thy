theory The_Chalice_The_Covenant_And_Its_Witnesses
  imports The_Speaker_The_Thanksgiving_And_The_Present_Indicative
begin

lemma requiring_parallel_nominatives_for_bread_and_wine_would_exclude_naming_the_chalice_as_the_container:
  fixes bread wine :: "'w"
    and nominativeGift fit :: "'w \<Rightarrow> bool"
  assumes "nominativeGift bread"
    "\<not> nominativeGift wine"
    "\<forall> w. fit w \<longrightarrow> (nominativeGift bread \<longrightarrow> nominativeGift w)"
  shows "\<not> fit wine"
  using assms by blast

lemma the_chalice_can_refer_through_its_contents_to_drink_and_through_christs_own_metaphor_to_the_passion:
  fixes cup :: "'v"
    and blood passion :: "'r"
    and contains figures :: "'v \<Rightarrow> 'r \<Rightarrow> bool"
    and drink :: "'r \<Rightarrow> bool"
  assumes "contains cup blood"
    "drink blood"
    "figures cup passion"
    "blood \<noteq> passion"
  shows "(\<exists> r. contains cup r \<and> drink r) \<and> (\<exists> s. figures cup s \<and> s \<noteq> blood)"
  using assms by metis

lemma equal_power_in_the_two_consecrations_would_end_both_forms_after_the_shortest_clause_only_if_equal_power_fixed_their_verbal_extent:
  fixes bread chalice :: "'f"
    and samePower :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and completeAtFirstClause :: "'f \<Rightarrow> bool"
  assumes "samePower bread chalice"
    "completeAtFirstClause bread"
    "\<forall> x y. samePower x y \<longrightarrow> completeAtFirstClause x \<longrightarrow> completeAtFirstClause y"
  shows "completeAtFirstClause chalice"
  using assms by blast

lemma the_separate_sign_of_shed_blood_has_a_reason_to_express_the_effects_of_the_passion_that_the_bodys_role_as_subject_does_not_supply:
  fixes blood bone :: "'p"
    and member separated separateMemorial :: "'p \<Rightarrow> bool"
  assumes "member blood \<and> member bone"
    "separated blood \<and> \<not> separated bone"
    "\<forall> p. separateMemorial p \<longleftrightarrow> separated p"
  shows "(member blood \<and> member bone) \<and> separateMemorial blood \<and> \<not> separateMemorial bone"
  by (rule the_report_of_the_shed_blood_and_the_unbroken_bones_distinguishes_members_that_are_both_parts_of_the_body[where blood=blood and bone=bone and bodilyPart=member and separated=separated and separateMemorial=separateMemorial, OF assms(1-3)])

lemma the_inward_law_of_jeremiah_would_exclude_a_visible_covenant_sign_if_interior_efficacy_excluded_every_exterior_presentation:
  fixes sign :: "'r"
    and outward refersToInwardCovenant :: "'r \<Rightarrow> bool"
  assumes "outward sign"
    "\<forall> r. refersToInwardCovenant r \<longrightarrow> \<not> outward r"
  shows "\<not> refersToInwardCovenant sign"
  using assms by blast

lemma the_same_inheritance_can_be_figured_in_an_earlier_dedication_and_exhibited_through_the_mediators_death_in_the_new_covenant:
  fixes old newCovenant :: "'e"
    and inheritance :: "'g"
    and figures exhibits :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and deathOfMediator inwardGift :: "'e \<Rightarrow> bool"
  assumes "figures old inheritance"
    "deathOfMediator newCovenant"
    "\<forall> e. deathOfMediator e \<longrightarrow> exhibits e inheritance"
    "\<forall> e. exhibits e inheritance \<longrightarrow> inwardGift e"
  shows "figures old inheritance \<and> exhibits newCovenant inheritance \<and> inwardGift newCovenant"
  using assms by blast

lemma new_and_eternal_contradict_one_another_if_both_are_predicated_of_the_same_temporal_beginning:
  fixes covenant :: "'e"
    and newKind eternal begins :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. newKind e \<longrightarrow> begins e"
    "\<forall> e. eternal e \<longrightarrow> \<not> begins e"
  shows "\<not> (newKind covenant \<and> eternal covenant)"
  using assms by blast

lemma a_new_exhibition_and_an_eternal_inheritance_can_belong_to_the_same_covenant_in_different_respects:
  fixes covenant :: "'c"
    and exhibition inheritance :: "'r"
    and begins :: "'c \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "begins covenant exhibition"
    "\<not> begins covenant inheritance"
  shows "exhibition \<noteq> inheritance \<and> (\<exists> r. begins covenant r) \<and> (\<exists> r. \<not> begins covenant r)"
  using assms by metis

lemma a_label_that_necessarily_implied_unreality_would_be_excluded_by_the_rule_against_stumbling_blocks:
  fixes mystery :: "'w"
    and impliesUnreality fitting :: "'w \<Rightarrow> bool"
  assumes "impliesUnreality mystery"
    "\<forall> w. impliesUnreality w \<longrightarrow> \<not> fitting w"
  shows "\<not> fitting mystery"
  using assms by blast

lemma concealment_of_a_real_object_supplies_a_counterexample_to_the_inference_from_mystery_to_unreality:
  fixes gift :: "'e"
    and hidden real :: "'e \<Rightarrow> bool"
  assumes "hidden gift"
    "real gift"
  shows "(hidden gift \<and> real gift) \<and> \<not> (\<forall> e. hidden e \<longrightarrow> \<not> real e)"
  using assms by blast

lemma reserving_faith_language_to_baptism_requires_exclusive_sacramental_naming:
  fixes baptism eucharist :: "'r"
    and calledOfFaith :: "'r \<Rightarrow> bool"
  assumes "calledOfFaith baptism"
    "baptism \<noteq> eucharist"
    "\<forall> x y. calledOfFaith x \<longrightarrow> calledOfFaith y \<longrightarrow> x = y"
  shows "\<not> calledOfFaith eucharist"
  using assms by blast

lemma faith_as_profession_and_faith_as_the_way_an_object_is_believed_have_distinct_relations_to_the_rites:
  fixes baptism eucharist :: "'r"
    and professesFaith objectOfFaith signifiesCharity effectsCharity :: "'r \<Rightarrow> bool"
  assumes "professesFaith baptism"
    "objectOfFaith eucharist"
    "signifiesCharity eucharist \<and> effectsCharity eucharist"
  shows "(\<exists> r. professesFaith r) \<and> (\<exists> r. objectOfFaith r \<and> signifiesCharity r \<and> effectsCharity r)"
  using assms by blast

lemma equal_memorial_reference_would_require_equal_wording_if_the_common_referent_fixed_all_significant_features:
  fixes bread blood :: "'s"
    and referent :: "'s \<Rightarrow> 'e"
    and namesEffects :: "'s \<Rightarrow> bool"
  assumes "referent bread = referent blood"
    "\<forall> x y. referent x = referent y \<longrightarrow> (namesEffects x \<longleftrightarrow> namesEffects y)"
  shows "namesEffects bread \<longleftrightarrow> namesEffects blood"
  using assms by blast

lemma sharing_a_memorial_referent_need_not_give_the_two_signs_the_same_expressiveness_of_the_separation_at_death:
  fixes bread chalice :: "'s"
    and referent :: "'s \<Rightarrow> 'e"
    and explicitlyFiguresSeparation :: "'s \<Rightarrow> bool"
  assumes "referent bread = referent chalice"
    "\<not> explicitlyFiguresSeparation bread \<and> explicitlyFiguresSeparation chalice"
  shows "referent bread = referent chalice \<and> \<not> (\<forall> x y. referent x = referent y \<longrightarrow> (explicitlyFiguresSeparation x \<longleftrightarrow> explicitlyFiguresSeparation y))"
  using assms by blast

lemma the_sufficiency_and_actual_efficacy_division_would_make_for_you_redundant_only_if_the_words_merely_enumerated_the_total_number_benefited:
  fixes addressed many :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. addressed p \<longrightarrow> many p"
  shows "\<forall> p. (addressed p \<or> many p) \<longleftrightarrow> many p"
  using assms by blast

lemma persons_for_whom_the_rite_is_offered_can_include_a_person_other_than_those_now_receiving:
  fixes recipient absent :: "'p"
    and receives offeredFor :: "'p \<Rightarrow> bool"
  assumes "receives recipient"
    "offeredFor recipient"
    "offeredFor absent \<and> \<not> receives absent"
  shows "(\<exists> p. receives p \<and> offeredFor p) \<and> \<not> (\<forall> p. offeredFor p \<longrightarrow> receives p)"
  using assms by blast

lemma failure_to_find_a_single_complete_evangelical_transcript_would_exclude_institution_only_on_a_single_witness_requirement:
  fixes completeWitness :: "'w \<Rightarrow> bool"
    and instituted :: "bool"
  assumes "\<not> (\<exists> w. completeWitness w)"
    "instituted \<longrightarrow> (\<exists> w. completeWitness w)"
  shows "\<not> instituted"
  using assms by blast

lemma coverage_of_the_formula_by_scripture_and_tradition_does_not_require_one_gospel_containing_all_its_words:
  fixes first second :: "'w"
    and a b :: "'c"
    and supports :: "'w \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> c. supports first c \<or> supports second c"
    "\<not> supports first a"
    "\<not> supports second b"
  shows "(\<forall> c. \<exists> w. supports w c) \<and> \<not> (\<forall> c. supports first c) \<and> \<not> (\<forall> c. supports second c)"
  using assms by blast

lemma the_churchs_received_liturgical_use_supports_the_formula_given_the_articles_premise_of_apostolic_instruction:
  fixes formula :: "'f"
    and used taughtByApostles fitting :: "'f \<Rightarrow> bool"
  assumes "used formula"
    "taughtByApostles formula"
    "\<forall> f. used f \<longrightarrow> taughtByApostles f \<longrightarrow> fitting f"
  shows "fitting formula"
  using assms by blast

lemma the_clauses_in_the_chalice_formula_specify_the_poured_blood_by_its_benefits_while_the_repetition_instruction_concerns_subsequent_use:
  fixes covenant remission repetition :: "'c"
    and qualifiesBlood ordersUse integral :: "'c \<Rightarrow> bool"
  assumes "qualifiesBlood covenant \<and> qualifiesBlood remission"
    "ordersUse repetition"
    "\<forall> c. qualifiesBlood c \<longrightarrow> integral c"
    "\<forall> c. ordersUse c \<longrightarrow> \<not> integral c"
  shows "(integral covenant \<and> integral remission) \<and> \<not> integral repetition \<and> covenant \<noteq> repetition"
  using assms by metis

end
