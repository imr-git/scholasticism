theory Suffering_Compassion_And_Mercy_Disputed
  imports Concord_Tranquility_And_Common_Ends_Disputed Charity_And_Mercy
begin

lemma the_case_of_fault_challenges_evil_as_an_undifferentiated_sufficient_ground_for_compassion:
  fixes evil evokesCompassion :: "'e \<Rightarrow> bool"
    and fault :: "'e"
  assumes "evil fault"
    "\<not> evokesCompassion fault"
  shows "\<not> (\<forall> e. evil e \<longrightarrow> evokesCompassion e)"
  using assms by blast

lemma aristotles_overwhelming_or_dreadful_case_blocks_a_uniform_law_from_amount_of_evil_to_pity:
  fixes worse :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and pitiable dreadful :: "'e \<Rightarrow> bool"
    and ordinary extreme :: "'e"
  assumes "worse extreme ordinary"
    "pitiable ordinary"
    "dreadful extreme"
    "\<forall> e. dreadful e \<longrightarrow> \<not> pitiable e"
  shows "\<not> (\<forall> x y. worse x y \<longrightarrow> pitiable y \<longrightarrow> pitiable x)"
  using assms by blast

lemma a_sign_that_moves_pity_can_be_distinct_from_the_affliction_it_represents:
  fixes signOfHarm itselfHarm evokesPity :: "'o \<Rightarrow> bool"
    and sign :: "'o"
  assumes "signOfHarm sign"
    "\<not> itselfHarm sign"
    "\<forall> s. signOfHarm s \<longrightarrow> evokesPity s"
  shows "\<exists> s. evokesPity s \<and> \<not> itselfHarm s"
  using assms by blast

lemma damascenes_classification_of_compassion_as_sorrow_assigns_it_an_evil_as_object:
  fixes compassion sorrow :: "'a \<Rightarrow> bool"
    and respondsTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and evil :: "'e \<Rightarrow> bool"
  assumes "\<forall> a. compassion a \<longrightarrow> sorrow a"
    "\<forall> a. sorrow a \<longrightarrow> (\<exists> e. evil e \<and> respondsTo a e)"
  shows "\<forall> a. compassion a \<longrightarrow> (\<exists> e. evil e \<and> respondsTo a e)"
  using assms by blast

lemma a_voluntary_fault_can_have_an_unwanted_consequence_that_is_an_object_of_compassion:
  fixes voluntary unwanted pitiable :: "'e \<Rightarrow> bool"
    and attached :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and fault loss :: "'e"
  assumes "voluntary fault"
    "attached loss fault"
    "unwanted loss"
    "\<forall> e. unwanted e \<longrightarrow> pitiable e"
  shows "voluntary fault \<and> (\<exists> e. attached e fault \<and> pitiable e)"
  using assms by blast

lemma when_a_close_relatives_wound_is_experienced_as_ones_own_the_grief_has_the_description_of_personal_pain:
  fixes asOwn personalPain :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and suffers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and parent child :: "'p"
    and loss :: "'e"
  assumes "suffers child loss"
    "\<forall> e. suffers child e \<longrightarrow> asOwn parent e"
    "\<forall> p e. asOwn p e \<longrightarrow> personalPain p e"
  shows "suffers child loss \<and> personalPain parent loss"
  using assms by blast

lemma a_sign_may_present_another_persons_affliction_to_the_mind_and_thus_occasion_pity:
  fixes represents :: "'s \<Rightarrow> 'e \<Rightarrow> bool"
    and pitiable :: "'e \<Rightarrow> bool"
    and evokesPity :: "'s \<Rightarrow> bool"
    and sign :: "'s"
    and loss :: "'e"
  assumes "represents sign loss"
    "pitiable loss"
    "\<forall> s e. represents s e \<longrightarrow> pitiable e \<longrightarrow> evokesPity s"
  shows "\<exists> e. represents sign e \<and> pitiable e \<and> evokesPity sign"
  using assms by blast

lemma the_psalms_attribution_of_mercy_to_god_challenges_defect_as_an_unqualified_necessary_condition:
  fixes merciful hasDefect :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "merciful god"
    "\<not> hasDefect god"
  shows "\<not> (\<forall> p. merciful p \<longrightarrow> hasDefect p)"
  using assms by blast

lemma aristotles_case_of_a_person_overwhelmed_by_loss_disproves_an_unrestricted_rule_from_greater_need_to_greater_pity:
  fixes worseOff :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and pities :: "'p \<Rightarrow> bool"
    and distressed other :: "'p"
  assumes "worseOff distressed other"
    "\<not> pities distressed"
    "pities other"
  shows "\<not> (\<forall> x y. worseOff x y \<longrightarrow> pities y \<longrightarrow> pities x)"
  using assms by blast

lemma the_disposition_following_an_insult_can_coexist_with_a_defect_and_absence_of_compassion:
  fixes sufferedInsult suffersDefect merciful :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "sufferedInsult person"
    "\<forall> p. sufferedInsult p \<longrightarrow> suffersDefect p"
    "\<not> merciful person"
  shows "\<exists> p. suffersDefect p \<and> \<not> merciful p"
  using assms by blast

lemma the_defect_relevant_to_sorrow_applies_to_compassion_through_its_classification_as_a_sorrow:
  fixes compassion sorrow perceivedLack :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. compassion a \<longrightarrow> sorrow a"
    "\<forall> a. sorrow a \<longrightarrow> perceivedLack a"
  shows "\<forall> a. compassion a \<longrightarrow> perceivedLack a"
  using assms by blast

lemma divine_mercy_in_the_reply_is_explained_by_love_for_creatures_without_predicating_a_defect_in_god:
  fixes lovesAsOwn showsMercyTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hasDefect :: "'p \<Rightarrow> bool"
    and god creature :: "'p"
  assumes "lovesAsOwn god creature"
    "\<forall> p q. lovesAsOwn p q \<longrightarrow> showsMercyTo p q"
    "\<not> hasDefect god"
  shows "showsMercyTo god creature \<and> \<not> hasDefect god"
  using assms by blast

lemma absorption_in_ones_own_fear_can_interrupt_attention_to_anothers_distress:
  fixes absorbedByFear attendsToOther feelsPity :: "'p \<Rightarrow> bool"
    and sufferer :: "'p"
  assumes "absorbedByFear sufferer"
    "\<forall> p. absorbedByFear p \<longrightarrow> \<not> attendsToOther p"
    "\<forall> p. feelsPity p \<longrightarrow> attendsToOther p"
  shows "\<not> feelsPity sufferer"
  using assms by blast

lemma a_proud_estimate_of_the_afflicted_as_deserving_can_block_compassion_under_the_desert_appraisal:
  fixes deemsDeserved pitiesAsUndeserved :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and proud :: "'p"
    and suffering :: "'e"
  assumes "deemsDeserved proud suffering"
    "\<forall> p e. pitiesAsUndeserved p e \<longrightarrow> \<not> deemsDeserved p e"
  shows "\<not> pitiesAsUndeserved proud suffering"
  using assms by blast

lemma sallusts_account_of_compassion_disrupting_deliberation_excludes_it_only_under_that_description:
  fixes disruptsCounsel allowsRightChoice virtuous :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "disruptsCounsel response"
    "\<forall> a. disruptsCounsel a \<longrightarrow> \<not> allowsRightChoice a"
    "\<forall> a. virtuous a \<longrightarrow> allowsRightChoice a"
  shows "\<not> virtuous response"
  using assms by blast

lemma the_nemesis_objection_depends_on_an_incompatibility_between_praiseworthy_passions_and_opposition_to_virtue:
  fixes praised virtue :: "'a \<Rightarrow> bool"
    and opposite :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and indignation mercy :: "'a"
  assumes "praised indignation"
    "opposite indignation mercy"
    "\<forall> x y. praised x \<longrightarrow> opposite x y \<longrightarrow> \<not> virtue y"
  shows "\<not> virtue mercy"
  using assms by blast

lemma the_analogy_with_joy_and_peace_needs_every_effect_of_charity_to_lack_a_distinct_formal_object:
  fixes followsCharity hasSpecialObject distinctVirtue :: "'a \<Rightarrow> bool"
    and mercy :: "'a"
  assumes "followsCharity mercy"
    "\<forall> a. followsCharity a \<longrightarrow> \<not> hasSpecialObject a"
    "\<forall> a. distinctVirtue a \<longrightarrow> hasSpecialObject a"
  shows "\<not> distinctVirtue mercy"
  using assms by blast

lemma eliminating_every_division_of_virtue_excludes_mercy_only_if_its_placement_among_moral_virtues_is_also_excluded:
  fixes virtue theological moral intellectual :: "'h \<Rightarrow> bool"
    and mercy :: "'h"
  assumes "\<forall> h. virtue h \<longrightarrow> theological h \<or> moral h \<or> intellectual h"
    "\<not> theological mercy \<and> \<not> moral mercy \<and> \<not> intellectual mercy"
  shows "\<not> virtue mercy"
  using assms by (rule exclusion_from_each_kind_excludes_a_separate_virtue_under_the_received_classification)

lemma augustines_approval_of_ciceros_praise_treats_mercy_as_among_caesars_virtues:
  fixes praisedAmongVirtues virtue :: "'h \<Rightarrow> bool"
    and mercy :: "'h"
  assumes "praisedAmongVirtues mercy"
    "\<forall> h. praisedAmongVirtues h \<longrightarrow> virtue h"
  shows "virtue mercy"
  using assms by blast

lemma the_rebuke_of_unregulated_pity_leaves_open_reason_governed_relief_preserving_justice:
  fixes relievesNeed preservesJustice regulated virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "relievesNeed act"
    "preservesJustice act"
    "\<forall> a. relievesNeed a \<longrightarrow> preservesJustice a \<longrightarrow> regulated a"
    "\<forall> a. regulated a \<longrightarrow> virtuous a"
  shows "\<exists> a. relievesNeed a \<and> virtuous a"
proof -
  have "virtuous act" using assms by (rule merciful_relief_can_be_governed_by_reason_and_preserve_justice)
  with assms(1) show ?thesis by blast
qed

lemma indignation_and_pity_can_be_explained_by_different_judgments_about_what_a_sufferer_deserves:
  fixes undeservedHarm unmeritedAdvantage pities resentsInjustice :: "'e \<Rightarrow> bool"
    and loss gain :: "'e"
  assumes "undeservedHarm loss"
    "unmeritedAdvantage gain"
    "\<forall> e. undeservedHarm e \<longrightarrow> pities e"
    "\<forall> e. unmeritedAdvantage e \<longrightarrow> resentsInjustice e"
  shows "pities loss \<and> resentsInjustice gain"
  using assms by blast

lemma another_persons_misery_supplies_a_further_object_description_absent_in_the_cases_of_joy_and_peace:
  fixes followsCharity addsMiseryAsObject :: "'a \<Rightarrow> bool"
    and mercy joy :: "'a"
  assumes "followsCharity mercy"
    "addsMiseryAsObject mercy"
    "followsCharity joy \<and> \<not> addsMiseryAsObject joy"
  shows "(\<exists> a. followsCharity a \<and> addsMiseryAsObject a) \<and> (\<exists> a. followsCharity a \<and> \<not> addsMiseryAsObject a)"
  using assms by blast

lemma a_praiseworthy_passion_can_issue_from_a_habit_of_choice_and_then_qualify_as_a_virtues_act:
  fixes passion fromElectiveHabit virtuousExercise :: "'a \<Rightarrow> bool"
    and mercy :: "'a"
  assumes "passion mercy"
    "fromElectiveHabit mercy"
    "\<forall> a. passion a \<longrightarrow> fromElectiveHabit a \<longrightarrow> virtuousExercise a"
  shows "passion mercy \<and> virtuousExercise mercy"
  using assms by blast

lemma preference_to_sacrifice_does_not_alone_rank_mercy_above_every_virtue:
  fixes prior atLeast :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and mercy cult :: "'v"
  assumes "prior mercy cult"
    "\<forall> v. v \<noteq> mercy \<longrightarrow> atLeast cult v"
    "\<forall> x y z. prior x y \<longrightarrow> atLeast y z \<longrightarrow> prior x z"
  shows "\<forall> v. v \<noteq> mercy \<longrightarrow> prior mercy v"
  using assms by blast

lemma the_gloss_on_first_timothy_yields_a_universal_ranking_under_an_unrestricted_scope_for_christian_discipline:
  fixes virtue withinDiscipline :: "'v \<Rightarrow> bool"
    and rankedUnderMercy :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. virtue v \<longrightarrow> withinDiscipline v"
    "\<forall> v. withinDiscipline v \<longrightarrow> rankedUnderMercy v"
  shows "\<forall> v. virtue v \<longrightarrow> rankedUnderMercy v"
  using assms by blast

lemma the_objection_from_imitating_divine_mercy_needs_likeness_in_act_to_determine_the_entire_ranking:
  fixes mostLikeDivineAction greatest :: "'v \<Rightarrow> bool"
    and mercy :: "'v"
  assumes "mostLikeDivineAction mercy"
    "\<forall> v. mostLikeDivineAction v \<longrightarrow> greatest v"
  shows "greatest mercy"
  using assms by blast

lemma pauls_order_in_colossians_places_charity_above_the_mercy_he_has_already_named:
  fixes named :: "'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity mercy :: "'v"
  assumes "named mercy"
    "mercy \<noteq> charity"
    "\<forall> v. named v \<longrightarrow> v \<noteq> charity \<longrightarrow> prior charity v"
  shows "prior charity mercy"
  using assms by blast

lemma a_form_of_service_more_directly_helping_the_neighbor_can_be_preferred_as_a_sacrifice:
  fixes moreDirectlyHelps preferredAsOffering :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and mercy sacrifice :: "'a"
  assumes "moreDirectlyHelps mercy sacrifice"
    "\<forall> a b. moreDirectlyHelps a b \<longrightarrow> preferredAsOffering a b"
  shows "preferredAsOffering mercy sacrifice"
  using assms by blast

lemma the_priority_of_mercy_among_outward_works_is_consistent_with_a_higher_interior_union:
  fixes suppliesDefect lesserService :: "'v \<Rightarrow> bool"
    and priorInRelief higherForHuman :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and mercy charity service :: "'v"
  assumes "suppliesDefect mercy"
    "lesserService service"
    "\<forall> x y. suppliesDefect x \<longrightarrow> lesserService y \<longrightarrow> priorInRelief x y"
    "higherForHuman charity mercy"
  shows "priorInRelief mercy service \<and> higherForHuman charity mercy"
  using assms by (rule the_relation_to_god_and_relief_of_a_neighbor_have_different_priority_scales)

lemma affective_union_and_resemblance_of_action_supply_two_distinct_accounts_of_likeness_to_god:
  fixes unites resemblesInWork :: "'v \<Rightarrow> bool"
    and higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity mercy :: "'v"
  assumes "unites charity"
    "resemblesInWork mercy"
    "\<forall> x y. unites x \<longrightarrow> resemblesInWork y \<longrightarrow> higher x y"
  shows "higher charity mercy"
  using assms by blast

end
