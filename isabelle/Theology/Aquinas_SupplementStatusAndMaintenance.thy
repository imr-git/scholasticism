theory Aquinas_SupplementStatusAndMaintenance
  imports Aquinas_SupplementProcedureAndPublicRecord
begin

lemma a_birth_according_to_biological_nature_does_not_entail_inclusion_in_a_specific_medieval_legal_class:
  fixes child :: "'e"
    and biologicalBirth historicalLegalClass :: "'e \<Rightarrow> bool"
  assumes "biologicalBirth child \<and> \<not> historicalLegalClass child"
  shows "\<not> ((\<forall> p. biologicalBirth p \<longrightarrow> historicalLegalClass p))"
  using assms by blast

lemma ignorance_by_a_public_tribunal_does_not_entail_ignorance_by_the_people_entering_the_union:
  fixes impediment :: "'e"
    and knownToSpouses knownToChurch :: "'e \<Rightarrow> bool"
  assumes "knownToSpouses impediment \<and> \<not> knownToChurch impediment"
  shows "\<not> ((\<forall> p. \<not> knownToChurch p \<longrightarrow> \<not> knownToSpouses p))"
  using assms by blast

lemma the_contrary_extracts_an_instance_of_the_medieval_legal_category_from_its_rule_and_a_birth_the_rule_covers:
  fixes child :: "'e"
    and outsideTheLegalRule classified :: "'e \<Rightarrow> bool"
  assumes "outsideTheLegalRule child"
      "(\<forall> p. outsideTheLegalRule p \<longrightarrow> classified p)"
  shows "(\<exists> p. classified p)"
  using assms by blast

datatype medieval_filiation = LawfulBirth | SimpleFornication | Adoption | ExcludedUnion
fun filiation_predicates :: "medieval_filiation \<Rightarrow> bool \<times> bool" where
 "filiation_predicates LawfulBirth = (True, True)" |
 "filiation_predicates SimpleFornication = (True, False)" |
 "filiation_predicates Adoption = (False, True)" |
 "filiation_predicates ExcludedUnion = (False, False)"
lemma the_four_historical_classes_realize_every_pair_of_the_sources_natural_and_legal_predicates:
 "\<exists>c. filiation_predicates c = (n, l)"
 by (cases n; cases l; metis filiation_predicates.simps)

lemma the_sources_moral_assessment_of_the_parents_act_does_not_deny_that_the_act_exercises_a_generative_power:
  fixes act :: "'e"
    and generative normativelyOrdered :: "'e \<Rightarrow> bool"
  assumes "generative act \<and> \<not> normativelyOrdered act"
  shows "\<not> ((\<forall> x. generative x \<longrightarrow> normativelyOrdered x))"
  using assms by blast

lemma the_putative_union_exception_distinguishes_good_faith_public_celebration_from_known_or_affected_ignorance:
  fixes publicGoodFaith publicWithKnowledge secretAffected :: "'e"
    and excuses :: "'e \<Rightarrow> bool"
  assumes "excuses publicGoodFaith"
      "\<not> excuses publicWithKnowledge \<and> \<not> excuses secretAffected"
  shows "publicGoodFaith \<noteq> publicWithKnowledge \<and> publicGoodFaith \<noteq> secretAffected"
  using assms by auto

lemma the_childs_lack_of_personal_fault_excludes_a_penalty_if_personal_fault_is_necessary_for_punishment:
  fixes child :: "'e"
    and personallyAtFault punished :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. punished p \<longrightarrow> personallyAtFault p)"
      "\<not> personallyAtFault child"
  shows "\<not> punished child"
  using assms by blast

lemma transferring_equal_natural_gifts_to_equal_legal_incidents_requires_an_additional_rule_between_the_two_orders:
  fixes one other :: "'e"
    and naturalGifts legalIncidents :: "'e \<Rightarrow> nat"
  assumes "naturalGifts one = naturalGifts other"
      "legalIncidents one \<noteq> legalIncidents other"
  shows "\<not> ((\<forall> x y. naturalGifts x = naturalGifts y \<longrightarrow> legalIncidents x = legalIncidents y))"
  using assms by blast

lemma the_genesis_example_distinguishes_receiving_a_gift_from_succeeding_to_the_fathers_estate:
  fixes son :: "'e"
    and receivedGift succeeded :: "'e \<Rightarrow> bool"
  assumes "receivedGift son \<and> \<not> succeeded son"
  shows "\<not> ((\<forall> p. receivedGift p \<longrightarrow> succeeded p))"
  using assms by blast

fun restricted_sixths :: "medieval_filiation \<Rightarrow> nat option" where
 "restricted_sixths SimpleFornication = Some 1" |
 "restricted_sixths ExcludedUnion = Some 0" |
 "restricted_sixths LawfulBirth = None" |
 "restricted_sixths Adoption = None"
lemma a_zero_statutory_inheritance_and_a_one_sixth_cap_can_both_coexist_with_a_duty_to_supply_necessities:
  assumes "\<forall>c. parents_owe_necessities c"
  shows "(restricted_sixths SimpleFornication = Some 1 \<and> parents_owe_necessities SimpleFornication) \<and> (restricted_sixths ExcludedUnion = Some 0 \<and> parents_owe_necessities ExcludedUnion)"
  using assms by simp

lemma a_possible_claim_to_a_crown_in_another_circumstance_does_not_establish_the_deprivation_of_an_existing_right:
  fixes crown :: "'e"
    and potentiallyOwed presentlyOwed :: "'e \<Rightarrow> bool"
  assumes "potentiallyOwed crown \<and> \<not> presentlyOwed crown"
  shows "\<not> ((\<forall> x. potentiallyOwed x \<longrightarrow> presentlyOwed x))"
  using assms by blast

lemma different_civil_entitlements_do_not_force_a_difference_in_the_natural_goods_of_generation:
  fixes one other :: "'e"
    and naturalGoods civilPosition :: "'e \<Rightarrow> nat"
  assumes "naturalGoods one = naturalGoods other"
      "civilPosition one \<noteq> civilPosition other"
  shows "\<not> ((\<forall> x y. civilPosition x \<noteq> civilPosition y \<longrightarrow> naturalGoods x \<noteq> naturalGoods y))"
  using assms by blast

lemma symmetry_of_inequality_between_classes_does_not_make_an_authorized_change_of_status_reversible:
  fixes earlier later :: "'e"
    and authorized :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "authorized earlier later"
      "\<not> authorized later earlier"
  shows "earlier \<noteq> later \<and> \<not> ((\<forall> x y. authorized x y \<longrightarrow> authorized y x))"
  using assms by auto

lemma a_past_event_can_remain_fixed_while_the_civil_consequences_for_a_child_change:
  fixes before after :: "'e"
    and historicalOrigin civilIncident :: "'e \<Rightarrow> nat"
  assumes "historicalOrigin before = historicalOrigin after"
      "civilIncident before \<noteq> civilIncident after"
  shows "\<not> ((\<forall> x y. historicalOrigin x = historicalOrigin y \<longrightarrow> civilIncident x = civilIncident y))"
  using assms by blast

lemma a_legislative_power_to_revoke_a_legal_incident_applies_to_the_incident_imposed_by_positive_law:
  fixes disability :: "'e"
    and imposedByStatute mayRescind :: "'e \<Rightarrow> bool"
  assumes "imposedByStatute disability"
      "(\<forall> rule. imposedByStatute rule \<longrightarrow> mayRescind rule)"
  shows "mayRescind disability"
  using assms by blast

datatype route_to_legitimation = LaterMarriage | PapalDispensation | ImperialCourtService | ImperialPresentationOfWill | PetitionWhenNoOtherHeir | PublicAcknowledgment
record recognition_evidence =
 later_marriage :: bool
 no_adultery :: bool
 papal_grant :: bool
 offered_to_court :: bool
 named_in_will :: bool
 presented_will :: bool
 no_other_lawful_child :: bool
 petitioned_prince :: bool
 public_or_three_signatures :: bool
 named_without_qualification :: bool
fun recognition_enabled :: "recognition_evidence \<Rightarrow> route_to_legitimation \<Rightarrow> bool" where
 "recognition_enabled e LaterMarriage = (later_marriage e \<and> no_adultery e)" |
 "recognition_enabled e PapalDispensation = papal_grant e" |
 "recognition_enabled e ImperialCourtService = offered_to_court e" |
 "recognition_enabled e ImperialPresentationOfWill = (named_in_will e \<and> presented_will e)" |
 "recognition_enabled e PetitionWhenNoOtherHeir = (no_other_lawful_child e \<and> petitioned_prince e)" |
 "recognition_enabled e PublicAcknowledgment = (public_or_three_signatures e \<and> named_without_qualification e)"
lemma the_testamentary_route_requires_both_nomination_and_presentation_while_later_marriage_has_its_own_exception:
 assumes "\<not> presented_will e" "\<not> no_adultery e" "papal_grant e"
 shows "\<not> recognition_enabled e ImperialPresentationOfWill \<and> \<not> recognition_enabled e LaterMarriage \<and> recognition_enabled e PapalDispensation"
 using assms by simp

lemma loss_of_an_inheritance_for_later_fault_does_not_reclassify_the_original_birth:
  fixes heir :: "'e"
    and lostInheritance lawfulBirth :: "'e \<Rightarrow> bool"
  assumes "lostInheritance heir \<and> lawfulBirth heir"
  shows "\<not> ((\<forall> p. lostInheritance p \<longrightarrow> \<not> lawfulBirth p))"
  using assms by blast

lemma a_moral_defect_of_the_parents_act_cannot_be_inferred_to_be_an_intrinsic_defect_of_the_child:
  fixes act child :: "'e"
    and bearsDefect :: "'e \<Rightarrow> bool"
  assumes "bearsDefect act \<and> \<not> bearsDefect child"
  shows "act \<noteq> child"
  using assms by auto

end
