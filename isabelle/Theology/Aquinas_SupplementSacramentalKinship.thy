theory Aquinas_SupplementSacramentalKinship
  imports Aquinas_SupplementAffinityAndJudgment Lombard_Mixed_Worship_Affinity_And_Sponsorship_Arguments
begin

lemma the_first_objection_excludes_a_bar_only_if_no_good_of_marriage_conflicts_with_the_existing_spiritual_friendship:
  fixes tie :: "'e"
    and conflictsWithAnEnd barsMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> conflictsWithAnEnd tie"
      "(\<forall> x. barsMarriage x \<longrightarrow> conflictsWithAnEnd x)"
  shows "\<not> barsMarriage tie"
  using assms by blast

lemma a_subsequent_emergency_baptism_refutes_the_rule_that_every_spiritual_tie_is_incompatible_with_an_existing_marriage:
  fixes emergency :: "'e"
    and spiritualKinship marriagePersists :: "'e \<Rightarrow> bool"
  assumes "spiritualKinship emergency \<and> marriagePersists emergency"
  shows "\<not> ((\<forall> x. spiritualKinship x \<longrightarrow> \<not> marriagePersists x))"
  using assms by blast

lemma the_absence_of_a_bodily_relationship_excludes_an_impediment_only_if_marriage_has_exclusively_bodily_grounds:
  fixes spiritualTie :: "'e"
    and bodily impedes :: "'e \<Rightarrow> bool"
  assumes "\<not> bodily spiritualTie"
      "(\<forall> x. impedes x \<longrightarrow> bodily x)"
  shows "\<not> impedes spiritualTie"
  using assms by blast

lemma opposition_between_two_grounds_does_not_prevent_both_from_excluding_the_same_middle_point:
  fixes disparity proximity :: "'e"
    and opposed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and hinders :: "'e \<Rightarrow> bool"
  assumes "opposed disparity proximity"
      "hinders disparity"
      "(\<forall> x y. opposed x y \<longrightarrow> hinders x \<longrightarrow> \<not> hinders y)"
  shows "\<not> hinders proximity"
  using assms by blast

lemma an_argument_from_the_sanctity_of_a_spiritual_bond_needs_the_link_between_reverence_and_the_marital_bar:
  fixes bodily spiritual :: "'e"
    and sanctity :: "'e \<Rightarrow> nat"
    and barsUnion :: "'e \<Rightarrow> bool"
  assumes "sanctity bodily < sanctity spiritual"
      "barsUnion bodily"
      "(\<forall> x y. sanctity x < sanctity y \<longrightarrow> barsUnion x \<longrightarrow> barsUnion y)"
  shows "barsUnion spiritual"
  using assms by blast

lemma ranking_the_union_of_minds_before_the_union_of_bodies_supports_the_contrarys_inference_only_on_a_priority_rule:
  fixes spiritual bodily :: "'e"
    and priorTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and relevantBar :: "'e \<Rightarrow> bool"
  assumes "priorTo spiritual bodily"
      "relevantBar bodily"
      "(\<forall> x y. priorTo x y \<longrightarrow> relevantBar y \<longrightarrow> relevantBar x)"
  shows "relevantBar spiritual"
  using assms by blast

datatype origin_of_spiritual_kinship = EarlierThanMarriage | LaterNecessity | LaterDiligentIgnorance | LaterDeliberate
datatype historical_spousal_consequences = SpousalConsequences bool bool bool
fun consequences_of_spiritual_kinship :: "origin_of_spiritual_kinship \<Rightarrow> historical_spousal_consequences" where
 "consequences_of_spiritual_kinship EarlierThanMarriage = SpousalConsequences False False False" |
 "consequences_of_spiritual_kinship LaterNecessity = SpousalConsequences True True True" |
 "consequences_of_spiritual_kinship LaterDiligentIgnorance = SpousalConsequences True True True" |
 "consequences_of_spiritual_kinship LaterDeliberate = SpousalConsequences True False True"
lemma timing_necessity_diligent_ignorance_and_deliberate_action_determine_different_consequences_of_spiritual_kinship :
 "consequences_of_spiritual_kinship EarlierThanMarriage = SpousalConsequences False False False \<and>
  consequences_of_spiritual_kinship LaterNecessity = SpousalConsequences True True True \<and>
  consequences_of_spiritual_kinship LaterDiligentIgnorance = SpousalConsequences True True True \<and>
  consequences_of_spiritual_kinship LaterDeliberate = SpousalConsequences True False True"
 by simp

lemma an_existing_friendship_can_preclude_the_opportunity_to_extend_a_network_to_someone_new:
  fixes spiritualRelative stranger :: "'e"
    and alreadyFriend :: "'e \<Rightarrow> bool"
  assumes "alreadyFriend spiritualRelative"
      "\<not> alreadyFriend stranger"
  shows "((\<exists> x. \<not> alreadyFriend x)) \<and> \<not> (\<not> alreadyFriend spiritualRelative)"
  using assms by blast

lemma a_spiritual_ground_can_bear_on_the_spiritual_dimension_of_marriage_without_becoming_a_bodily_relationship:
  fixes tie :: "'e"
    and spiritualGround bodilyGround relevantToMarriage :: "'e \<Rightarrow> bool"
  assumes "spiritualGround tie \<and> \<not> bodilyGround tie"
      "(\<forall> x. spiritualGround x \<longrightarrow> relevantToMarriage x)"
  shows "relevantToMarriage tie \<and> \<not> bodilyGround tie"
  using assms by blast

lemma a_distance_on_either_side_of_a_required_mean_misses_the_same_target:
  fixes near required far :: "nat"
  assumes "near < required"
      "required < far"
  shows "near \<noteq> required \<and> far \<noteq> required"
  using assms by arith

lemma limiting_spiritual_generation_to_baptism_would_make_baptism_the_only_ground_under_a_generation_only_rule:
  fixes baptism :: "'e"
    and calledGeneration engendersKinship :: "'e \<Rightarrow> bool"
  assumes "(\<forall> r. calledGeneration r \<longrightarrow> r = baptism)"
      "(\<forall> r. engendersKinship r \<longrightarrow> calledGeneration r)"
  shows "(\<forall> r. engendersKinship r \<longrightarrow> r = baptism)"
  using assms by blast

lemma a_character_shared_with_orders_excludes_confirmation_only_if_character_completely_determines_spiritual_kinship:
  fixes confirmation orders :: "'e"
    and hasCharacter givesKinship :: "'e \<Rightarrow> bool"
  assumes "hasCharacter confirmation \<and> hasCharacter orders"
      "\<not> givesKinship orders"
      "(\<forall> x y. hasCharacter x \<longrightarrow> hasCharacter y \<longrightarrow> givesKinship x \<longrightarrow> givesKinship y)"
  shows "\<not> givesKinship confirmation"
  using assms by blast

lemma lower_dignity_of_a_preparatory_rite_excludes_its_effect_only_under_a_uniform_ranking_of_all_rites:
  fixes catechesis anointing :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and associatedTie :: "'e \<Rightarrow> bool"
  assumes "rank catechesis < rank anointing"
      "\<not> associatedTie anointing"
      "(\<forall> x y. rank x < rank y \<longrightarrow> associatedTie x \<longrightarrow> associatedTie y)"
  shows "\<not> associatedTie catechesis"
  using assms by blast

lemma shared_status_among_preparatory_rites_excludes_a_distinctive_effect_only_if_all_such_rites_are_equivalent:
  fixes catechesis other :: "'e"
    and preparesForBaptism givesTie :: "'e \<Rightarrow> bool"
  assumes "preparesForBaptism catechesis \<and> preparesForBaptism other"
      "\<not> givesTie other"
      "(\<forall> x y. preparesForBaptism x \<longrightarrow> preparesForBaptism y \<longrightarrow> givesTie x \<longrightarrow> givesTie y)"
  shows "\<not> givesTie catechesis"
  using assms by blast

lemma ordinary_prayers_efficacy_for_good_does_not_determine_the_effect_of_catechesis_without_a_transfer_rule:
  fixes prayer catechesis :: "'e"
    and promotesGood :: "'e \<Rightarrow> nat"
    and givesKinship :: "'e \<Rightarrow> bool"
  assumes "promotesGood catechesis \<le> promotesGood prayer"
      "\<not> givesKinship prayer"
      "(\<forall> x y. promotesGood x \<le> promotesGood y \<longrightarrow> givesKinship x \<longrightarrow> givesKinship y)"
  shows "\<not> givesKinship catechesis"
  using assms by blast

lemma valuable_preaching_after_baptism_would_control_the_case_of_earlier_instruction_only_if_value_exhausted_the_causal_respect:
  fixes preaching catechesis :: "'e"
    and instructiveValue :: "'e \<Rightarrow> nat"
    and givesKinship :: "'e \<Rightarrow> bool"
  assumes "instructiveValue catechesis \<le> instructiveValue preaching"
      "\<not> givesKinship preaching"
      "(\<forall> x y. instructiveValue x \<le> instructiveValue y \<longrightarrow> givesKinship x \<longrightarrow> givesKinship y)"
  shows "\<not> givesKinship catechesis"
  using assms by blast

lemma pauls_language_of_begetting_by_the_gospel_relates_instruction_to_generation_if_its_role_is_catechetical:
  fixes instruction :: "'e"
    and apostolicBegetting orderedToRegeneration :: "'e \<Rightarrow> bool"
  assumes "apostolicBegetting instruction"
      "(\<forall> x. apostolicBegetting x \<longrightarrow> orderedToRegeneration x)"
  shows "orderedToRegeneration instruction"
  using assms by blast

lemma penance_and_baptism_share_the_removal_of_sin_without_that_feature_alone_specifying_a_regenerative_relationship:
  fixes penance baptism :: "'e"
    and removesSin engendersKinship :: "'e \<Rightarrow> bool"
  assumes "removesSin penance \<and> removesSin baptism"
      "engendersKinship baptism"
      "(\<forall> x y. removesSin x \<longrightarrow> removesSin y \<longrightarrow> engendersKinship x \<longrightarrow> engendersKinship y)"
  shows "engendersKinship penance"
  using assms by blast

lemma the_title_spiritual_father_extends_to_many_offices_while_strict_kinship_requires_a_further_causal_criterion:
  fixes pastor :: "'e"
    and calledFather strictKinship :: "'e \<Rightarrow> bool"
  assumes "calledFather pastor"
      "(\<forall> x. calledFather x \<longrightarrow> strictKinship x)"
  shows "strictKinship pastor"
  using assms by blast

lemma baptism_and_confirmation_can_both_belong_to_the_birth_analogy_by_corresponding_to_different_phases:
  fixes baptism confirmation :: "'e"
    and shelteredBirth strengthenedForPublicProfession relevantToGeneration :: "'e \<Rightarrow> bool"
  assumes "shelteredBirth baptism"
      "strengthenedForPublicProfession confirmation"
      "(\<forall> x. shelteredBirth x \<longrightarrow> relevantToGeneration x)"
      "(\<forall> x. strengthenedForPublicProfession x \<longrightarrow> relevantToGeneration x)"
  shows "relevantToGeneration baptism \<and> relevantToGeneration confirmation"
  using assms by blast

lemma a_promotion_of_power_that_does_not_regenerate_fails_the_strict_criterion_even_when_it_confers_a_character:
  fixes orders :: "'e"
    and promotion regeneration strictKinship :: "'e \<Rightarrow> bool"
  assumes "promotion orders \<and> \<not> regeneration orders"
      "(\<forall> r. strictKinship r \<longrightarrow> regeneration r)"
  shows "promotion orders \<and> \<not> strictKinship orders"
  using assms by blast

lemma a_preparatory_promise_can_have_a_weaker_prohibitory_effect_without_power_to_nullify_a_subsequent_contract:
  fixes catechesis :: "'e"
    and professesFutureBaptism barsProspectively nullifiesAfterward :: "'e \<Rightarrow> bool"
  assumes "professesFutureBaptism catechesis"
      "(\<forall> x. professesFutureBaptism x \<longrightarrow> barsProspectively x \<and> \<not> nullifiesAfterward x)"
  shows "barsProspectively catechesis \<and> \<not> nullifiesAfterward catechesis"
  using assms by blast

lemma one_preparation_can_distinctively_include_a_profession_of_faith_that_other_preparations_lack:
  fixes catechesis other :: "'e"
    and preparatory profession :: "'e \<Rightarrow> bool"
  assumes "preparatory catechesis \<and> profession catechesis"
      "preparatory other \<and> \<not> profession other"
  shows "((\<exists> r. preparatory r \<and> profession r)) \<and> ((\<exists> r. preparatory r \<and> \<not> profession r))"
  using assms by blast

lemma a_profession_of_future_baptism_distinguishes_the_disputed_catechetical_case_from_ordinary_prayer_and_preaching:
  fixes catechesis prayer preaching :: "'e"
    and professesFutureBaptism :: "'e \<Rightarrow> bool"
  assumes "professesFutureBaptism catechesis"
      "\<not> professesFutureBaptism prayer \<and> \<not> professesFutureBaptism preaching"
  shows "catechesis \<noteq> prayer \<and> catechesis \<noteq> preaching"
  using assms by auto

lemma catechesis_orders_apostolic_instruction_toward_baptism_even_when_instruction_alone_is_not_the_completed_sacrament:
  fixes paulsInstruction :: "'e"
    and catechetical orderedToBaptism :: "'e \<Rightarrow> bool"
  assumes "catechetical paulsInstruction"
      "(\<forall> x. catechetical x \<longrightarrow> orderedToBaptism x)"
  shows "orderedToBaptism paulsInstruction"
  using assms by blast

lemma a_pastoral_safeguard_for_the_penitent_does_not_create_the_heritable_spiritual_kinship_attributed_to_baptism:
  fixes confessor son :: "'e"
    and safeguard appliesHeritableBar :: "'e \<Rightarrow> bool"
  assumes "safeguard confessor"
      "\<not> appliesHeritableBar son"
  shows "\<not> (safeguard confessor \<longrightarrow> appliesHeritableBar son)"
  using assms by blast

lemma giving_nourishment_or_instruction_can_ground_the_broader_title_of_father_without_supplying_generation:
  fixes teacher generator :: "'e"
    and givesInstruction givesBeing calledFather :: "'e \<Rightarrow> bool"
  assumes "givesInstruction teacher \<and> \<not> givesBeing teacher"
      "givesBeing generator"
      "(\<forall> x. givesInstruction x \<longrightarrow> calledFather x)"
  shows "calledFather teacher \<and> \<not> givesBeing teacher \<and> givesBeing generator"
  using assms by blast

lemma penance_can_remove_an_actual_fault_by_healing_without_the_generation_that_would_transmit_a_marriage_bar_to_the_confessors_son:
  fixes priest sponsor penitent child son :: "'person" and penance :: "'rite"
    and receivesPenance sponsors filial directBar :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and heals generates removesFault properKin :: "'rite \<Rightarrow> bool"
    and inheritedBar :: "'person \<Rightarrow> bool"
  assumes confession: "receivesPenance priest penitent" and washing: "sponsors sponsor child"
    and penitential: "\<forall>x y. receivesPenance x y \<longrightarrow> filial x y"
    and baptismal: "\<forall>x y. sponsors x y \<longrightarrow> filial x y"
    and prohibition: "\<forall>x y. filial x y \<longrightarrow> directBar x y"
    and different: "son \<noteq> priest" and remedy: "heals penance"
    and remits: "\<forall>r. heals r \<longrightarrow> removesFault r" and mode: "\<not> generates penance"
    and generation: "\<forall>r. properKin r \<longrightarrow> generates r"
    and transmission: "inheritedBar son \<longrightarrow> properKin penance"
  shows "(filial priest penitent \<and> directBar priest penitent) \<and>
    (removesFault penance \<and> \<not> properKin penance) \<and>
    (\<not> inheritedBar son \<and> \<not> (directBar priest penitent \<longrightarrow> inheritedBar son)) \<and>
    \<not> (\<forall>r. removesFault r \<longrightarrow> properKin r)"
proof -
  have episode: "\<forall>x y. (x = priest \<and> y = penitent) \<longleftrightarrow> x = priest \<and> y = penitent" by simp
  note personal = the_prohibition_concerning_the_confessor_and_his_penitent_addresses_the_minister_who_received_her
    [where priest=priest and sponsor=sponsor and penitent=penitent and child=child and son=son
     and receivesPenance=receivesPenance and sponsors=sponsors and parent=filial
     and directBar=directBar and directCase="\<lambda>x y. x = priest \<and> y = penitent",
     OF confession washing penitential baptismal prohibition different episode]
  have direct: "directBar priest penitent" using personal by blast
  have remission: "removesFault penance" using remits remedy by blast
  have noKin: "\<not> properKin penance" using generation mode by blast
  have noInheritance: "\<not> inheritedBar son" using transmission noKin by blast
  note cannotTransfer = a_pastoral_safeguard_for_the_penitent_does_not_create_the_heritable_spiritual_kinship_attributed_to_baptism[where confessor=priest and son=son and safeguard="\<lambda>x. directBar x penitent" and appliesHeritableBar=inheritedBar, OF direct noInheritance]
  show ?thesis using personal remission noKin noInheritance cannotTransfer by blast
qed

end
