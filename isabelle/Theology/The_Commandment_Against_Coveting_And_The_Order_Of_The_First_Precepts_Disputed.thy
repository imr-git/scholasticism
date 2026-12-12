theory The_Commandment_Against_Coveting_And_The_Order_Of_The_First_Precepts_Disputed
  imports Precepts_Of_Temperance Kinds_And_Objects_Of_Sexual_Wrong Lombard_Oath_Obligation_And_Grace_Arguments The_Roman_Tunic_The_Liturgical_Vestment_And_The_Work_Of_The_Artisan_Disputed
begin

lemma the_order_of_virtues_does_not_by_itself_order_the_wrong_directly_named_in_each_commandment:
  fixes outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and directlyNamed :: "'v \<Rightarrow> bool"
    and fortitude temperance :: "'v"
  assumes "outranks fortitude temperance"
    "directlyNamed temperance"
    "\<not> directlyNamed fortitude"
  shows "\<not> (\<forall> x y. outranks x y \<longrightarrow> directlyNamed y \<longrightarrow> directlyNamed x)"
  using assms by blast

lemma membership_in_the_same_field_of_temperance_does_not_supply_adulterys_additional_marital_wrong:
  fixes adulterous intrudes hasMaritalWrong relatedToTemperance :: "'a \<Rightarrow> bool"
    and act meal :: "'a"
  assumes "adulterous act"
    "\<forall> a. adulterous a \<longrightarrow> intrudes a"
    "\<forall> a. intrudes a \<longrightarrow> hasMaritalWrong a"
    "relatedToTemperance meal \<and> \<not> hasMaritalWrong meal"
  shows "hasMaritalWrong act \<and> \<not> (\<forall> a. relatedToTemperance a \<longrightarrow> hasMaritalWrong a)"
proof
 show "hasMaritalWrong act" by (rule adultery_includes_the_violation_of_an_existing_marital_bond[where adulterous=adulterous and intrudesOnMarriage=intrudes and additionalRelationalWrong=hasMaritalWrong and act=act, OF assms(1-3)])
 from assms(4) show "\<not>(\<forall>a. relatedToTemperance a \<longrightarrow> hasMaritalWrong a)" by blast
qed

lemma a_legislators_positive_end_gives_a_positive_form_to_each_first_precept_only_under_a_transfer_rule:
  fixes firstPrecept aimsAtVirtue positiveForm :: "'c \<Rightarrow> bool"
    and command :: "'c"
  assumes "firstPrecept command"
    "\<forall> c. firstPrecept c \<longrightarrow> aimsAtVirtue c"
    "\<forall> c. aimsAtVirtue c \<longrightarrow> positiveForm c"
  shows "positiveForm command"
  by (rule the_universal_scope_of_the_laws_educational_end_need_not_be_the_immediate_scope_of_every_first_precept[where firstPrecept=firstPrecept and aimsAtAllVirtues=aimsAtVirtue and immediatelyConcernsAll=positiveForm and command=command, OF assms])

lemma the_command_against_coveting_reaches_a_desire_before_it_issues_in_an_external_violation_of_a_marital_bond:
  fixes covets acts forbiddenDesire forbiddenDeed :: "'c \<Rightarrow> bool"
    and desire deed :: "'c"
  assumes "covets desire"
    "\<not> acts desire"
    "\<forall> x. covets x \<longrightarrow> forbiddenDesire x"
    "acts deed"
    "\<forall> x. acts x \<longrightarrow> forbiddenDeed x"
  shows "forbiddenDesire desire \<and> \<not> (\<forall> x. forbiddenDesire x \<longrightarrow> acts x) \<and> forbiddenDeed deed \<and> desire \<noteq> deed"
proof -
 have inner: "forbiddenDesire desire \<and> \<not>(\<forall>x. forbiddenDesire x \<longrightarrow> acts x)"
  by (rule prohibiting_an_internal_desire_reaches_a_case_without_the_corresponding_external_act[where desire=desire and covets=covets and takes=acts and forbiddenByLast=forbiddenDesire, OF assms(1-3)])
 from inner assms(2,4,5) show ?thesis by metis
qed

lemma a_reckless_disposition_can_fall_under_the_decalogue_indirectly_through_a_prohibited_effect:
  fixes leadsTo :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and prohibited :: "'e \<Rightarrow> bool"
    and indirectlyCovered :: "'v \<Rightarrow> bool"
    and daring :: "'v"
    and offense :: "'e"
  assumes "leadsTo daring offense"
    "prohibited offense"
    "\<forall> v e. leadsTo v e \<longrightarrow> prohibited e \<longrightarrow> indirectlyCovered v"
  shows "indirectlyCovered daring"
  by (rule a_precept_about_an_effect_can_indirectly_concern_an_inner_vice[where leadsTo=leadsTo and prohibited=prohibited and indirectlyCovered=indirectlyCovered and vice=daring and dishonor=offense, OF assms])

lemma the_relational_wrong_to_the_spouse_of_an_existing_marriage_enters_the_argument_about_charity:
  fixes violatesMarriage injuresNeighbor concernsCharity :: "'a \<Rightarrow> bool"
    and offense :: "'a"
  assumes "violatesMarriage offense"
    "\<forall> a. violatesMarriage a \<longrightarrow> injuresNeighbor a"
    "\<forall> a. injuresNeighbor a \<longrightarrow> concernsCharity a"
  shows "concernsCharity offense"
  by (rule an_offense_against_a_marital_bond_has_a_direct_relation_to_neighbor_love[where violatesMaritalBond=violatesMarriage and injuresNeighbor=injuresNeighbor and directlyConcernsCharity=concernsCharity and adultery=offense, OF assms])

lemma common_principles_can_direct_temperance_without_prescribing_one_identical_positive_observance_for_all_customs:
 "(\<forall>t. \<exists>c. fits_reported_custom t c) \<and> (\<forall>c. \<not>(\<forall>t. fits_reported_custom t c))"
 by (rule a_common_rational_capacity_to_select_fitting_dress_does_not_require_one_garment_to_fit_all_times)

lemma a_hidden_principle_of_sins_and_a_self_evident_principle_of_law_have_different_criteria_of_priority:
  fixes causesSins evident firstLaw :: "'p \<Rightarrow> bool"
    and pride :: "'p"
  assumes "causesSins pride"
    "\<not> evident pride"
    "\<forall> p. firstLaw p \<longrightarrow> evident p"
  shows "causesSins pride \<and> \<not> firstLaw pride"
  using assms by blast

lemma the_disposition_by_which_humility_prepares_for_obedience_does_not_establish_its_own_priority_as_a_first_precept:
  fixes disposes reachesObject ranksFirst :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "disposes humility"
    "\<not> reachesObject humility"
    "\<forall> v. ranksFirst v \<longrightarrow> reachesObject v"
  shows "\<exists> v. disposes v \<and> \<not> ranksFirst v"
  by (rule disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ[where disposesToOrder=disposes and reachesLastEnd=reachesObject and ranksFirst=ranksFirst and humility=humility, OF assms])

lemma the_relevance_of_a_gesture_to_affability_is_insufficient_to_establish_that_its_kind_directly_injures_a_neighbor:
  fixes manifests affects truthConcern sociableConcern directInjury :: "'a \<Rightarrow> bool"
    and bearing :: "'a"
  assumes "manifests bearing"
    "affects bearing"
    "\<forall> a. manifests a \<longrightarrow> truthConcern a"
    "\<forall> a. affects a \<longrightarrow> sociableConcern a"
    "\<not> directInjury bearing"
  shows "(\<exists> a. truthConcern a \<and> sociableConcern a) \<and> \<not> (\<forall> a. affects a \<longrightarrow> directInjury a)"
proof
 show "\<exists>a. truthConcern a \<and> sociableConcern a"
  by (rule one_gesture_can_come_under_truthfulness_as_a_sign_and_affability_in_its_effect_on_neighbors[where manifests=manifests and affects=affects and truthConcern=truthConcern and sociableConcern=sociableConcern and bearing=bearing, OF assms(1-4)])
 from assms(2,5) show "\<not>(\<forall>a. affects a \<longrightarrow> directInjury a)" by blast
qed

lemma the_authority_of_the_command_to_honor_parents_reaches_a_possible_effect_of_pride_or_anger:
  fixes leadsTo :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and prohibited :: "'e \<Rightarrow> bool"
    and indirectlyCovered :: "'v \<Rightarrow> bool"
    and pride :: "'v"
    and dishonor :: "'e"
  assumes "leadsTo pride dishonor"
    "prohibited dishonor"
    "\<forall> v e. leadsTo v e \<longrightarrow> prohibited e \<longrightarrow> indirectlyCovered v"
  shows "indirectlyCovered pride"
  by (rule a_precept_about_an_effect_can_indirectly_concern_an_inner_vice[where leadsTo=leadsTo and prohibited=prohibited and indirectlyCovered=indirectlyCovered and vice=pride and dishonor=dishonor, OF assms])

lemma a_fault_can_have_causal_priority_without_being_an_obvious_principle_for_every_hearer:
  fixes causesSins evident firstLaw :: "'p \<Rightarrow> bool"
    and pride :: "'p"
  assumes "causesSins pride"
    "\<not> evident pride"
    "\<forall> p. firstLaw p \<longrightarrow> evident p"
  shows "causesSins pride \<and> \<not> firstLaw pride"
  by (rule a_hidden_principle_of_sins_and_a_self_evident_principle_of_law_have_different_criteria_of_priority[where causesSins=causesSins and evident=evident and firstLaw=firstLaw and pride=pride, OF assms])

lemma an_instruction_to_observe_a_law_presupposes_an_identifiable_law_to_observe:
  fixes presupposes :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and foundational :: "'c \<Rightarrow> bool"
    and observance law :: "'c"
  assumes "presupposes observance law"
    "\<forall> c. foundational c \<longrightarrow> (\<forall> l. \<not> presupposes c l)"
  shows "\<not> foundational observance \<and> \<not> (\<forall> c. foundational c)"
  using assms by blast

lemma the_same_neighbor_can_be_affected_by_a_sign_or_be_injured_by_the_kind_of_action_itself:
  fixes neighbor :: "'a \<Rightarrow> 'p"
    and byItsKind :: "'a \<Rightarrow> bool"
    and gesture offense :: "'a"
    and person :: "'p"
  assumes "neighbor gesture = person \<and> neighbor offense = person"
    "\<not> byItsKind gesture"
    "byItsKind offense"
  shows "neighbor gesture = neighbor offense \<and> gesture \<noteq> offense"
  using assms by metis

end
