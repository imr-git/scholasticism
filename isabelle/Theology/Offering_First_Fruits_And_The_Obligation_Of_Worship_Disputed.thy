theory Offering_First_Fruits_And_The_Obligation_Of_Worship_Disputed
  imports Natural_Acknowledgment_And_Determinate_Offerings_Disputed
begin

lemma augustines_broad_sacrifice_includes_good_works_from_more_than_one_immediate_virtue:
  fixes broadSacrifice :: "'a \<Rightarrow> bool"
    and immediateVirtue :: "'a \<Rightarrow> 'v"
    and alms worship :: "'a"
  assumes "broadSacrifice alms"
    "broadSacrifice worship"
    "immediateVirtue alms \<noteq> immediateVirtue worship"
  shows "\<not> (\<forall> a b. broadSacrifice a \<longrightarrow> broadSacrifice b \<longrightarrow> immediateVirtue a = immediateVirtue b)"
  using assms by blast

lemma the_body_in_romans_and_shared_goods_in_hebrews_supply_distinct_material_instances_called_sacrifice:
  fixes calledSacrifice :: "'a \<Rightarrow> bool"
    and materialKind :: "'a \<Rightarrow> 'k"
    and abstinence almsgiving :: "'a"
  assumes "calledSacrifice abstinence"
    "calledSacrifice almsgiving"
    "materialKind abstinence \<noteq> materialKind almsgiving"
  shows "\<exists> a b. calledSacrifice a \<and> calledSacrifice b \<and> materialKind a \<noteq> materialKind b"
  using assms by blast

lemma a_list_of_things_offered_does_not_identify_every_member_as_a_sacrifice_in_the_strict_sense:
  fixes broadlyOffered strictSacrifice :: "'a \<Rightarrow> bool"
    and firstFruits :: "'a"
  assumes "broadlyOffered firstFruits"
    "\<not> strictSacrifice firstFruits"
  shows "\<not> (\<forall> a. broadlyOffered a \<longrightarrow> strictSacrifice a)"
  using assms by blast

lemma the_separate_precepts_in_leviticus_specify_sacrificial_acts_under_a_particular_description:
  fixes prescribedInLeviticus specifiedWorship :: "'a \<Rightarrow> bool"
    and sacrificialAct :: "'a"
  assumes "prescribedInLeviticus sacrificialAct"
    "\<forall> a. prescribedInLeviticus a \<longrightarrow> specifiedWorship a"
  shows "\<exists> a. prescribedInLeviticus a \<and> specifiedWorship a"
  using assms by blast

lemma a_work_of_another_virtue_can_receive_the_broad_description_sacrifice_through_its_intended_end:
  fixes benefitsPoor referredToWorship broadlySacrificial :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "benefitsPoor gift"
    "referredToWorship gift"
    "\<forall> a. referredToWorship a \<longrightarrow> broadlySacrificial a"
  shows "\<exists> a. benefitsPoor a \<and> broadlySacrificial a"
  using assms by (rule an_almsdeed_can_fall_under_the_extended_use_of_sacrifice)

lemma an_external_good_can_be_shared_with_a_neighbor_and_offered_to_god_under_different_relations:
  fixes givesTo dedicatedTo :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and alms :: "'a"
    and neighbor god :: "'p"
  assumes "givesTo alms neighbor"
    "dedicatedTo alms god"
    "neighbor \<noteq> god"
  shows "\<exists> a. givesTo a neighbor \<and> dedicatedTo a god \<and> neighbor \<noteq> god"
  using assms by blast

datatype kind_of_gift = Bread_In_Sacrificial_Rite | Offered_First_Fruits | Ministerial_Tithe

fun is_oblation :: "kind_of_gift \<Rightarrow> bool" where
  "is_oblation Ministerial_Tithe = False"
| "is_oblation _ = True"

fun is_strict_sacrifice :: "kind_of_gift \<Rightarrow> bool" where
  "is_strict_sacrifice Bread_In_Sacrificial_Rite = True"
| "is_strict_sacrifice _ = False"

lemma first_fruits_witness_that_strict_sacrifice_is_a_proper_subclass_of_oblation:
  "(\<forall>k. is_strict_sacrifice k \<longrightarrow> is_oblation k) \<and>
    (is_oblation Offered_First_Fruits \<and> \<not> is_strict_sacrifice Offered_First_Fruits) \<and>
    (\<not> is_oblation Ministerial_Tithe \<and> \<not> is_strict_sacrifice Ministerial_Tithe)"
proof -
  have inclusion: "is_strict_sacrifice k \<Longrightarrow> is_oblation k" for k
    by (cases k) simp_all
  show ?thesis using inclusion by auto
qed

lemma romans_limits_a_particular_legal_precept_to_those_to_whom_that_law_speaks:
  fixes underMosaicLaw boundToSpecifiedRite :: "'p \<Rightarrow> bool"
    and outsider :: "'p"
  assumes "\<forall> p. boundToSpecifiedRite p \<longrightarrow> underMosaicLaw p"
    "\<not> underMosaicLaw outsider"
  shows "\<not> boundToSpecifiedRite outsider"
  using assms by blast

lemma the_objection_from_limited_understanding_requires_explicit_comprehension_for_every_obligation:
  fixes explicitlyUnderstands boundToOffer :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> explicitlyUnderstands person"
    "\<forall> p. boundToOffer p \<longrightarrow> explicitlyUnderstands p"
  shows "\<not> boundToOffer person"
  using assms by blast

lemma the_priestly_office_objection_depends_on_making_every_sacrificial_obligation_a_priestly_one:
  fixes priest owesAnySacrifice :: "'p \<Rightarrow> bool"
    and layperson :: "'p"
  assumes "\<not> priest layperson"
    "\<forall> p. owesAnySacrifice p \<longrightarrow> priest p"
  shows "\<not> owesAnySacrifice layperson"
  using assms by blast

lemma the_contrary_applies_the_earlier_natural_law_argument_to_an_unspecified_person:
  fixes dependsOnHigher owesSign :: "'p \<Rightarrow> bool"
    and canOffer :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and person :: "'p"
  assumes "dependsOnHigher person"
    "\<forall> p. dependsOnHigher p \<longrightarrow> owesSign p"
    "\<forall> p. owesSign p \<longrightarrow> (\<exists> s. canOffer p s)"
  shows "\<exists> s. canOffer person s"
  using assms by (rule sensible_offering_expresses_the_subjection_natural_reason_recognizes)

lemma a_general_inward_duty_can_bind_a_person_outside_the_scope_of_one_ceremonial_law:
  fixes owesInward underMosaicLaw owesMosaicRite :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. owesInward p"
    "\<not> underMosaicLaw person"
    "\<forall> p. owesMosaicRite p \<longrightarrow> underMosaicLaw p"
  shows "owesInward person \<and> \<not> owesMosaicRite person"
  using assms by blast

lemma implicit_assent_to_the_meaning_of_a_rite_need_not_include_an_explicit_account_of_its_significance:
  fixes implicitAcknowledgment explicitAccount :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
  assumes "implicitAcknowledgment worshipper"
    "\<not> explicitAccount worshipper"
  shows "\<not> (\<forall> p. implicitAcknowledgment p \<longrightarrow> explicitAccount p)"
  using assms by blast

lemma a_priests_offering_for_the_community_and_a_laypersons_own_offering_have_different_scopes:
  fixes priest makesOwnOffering :: "'p \<Rightarrow> bool"
    and layperson :: "'p"
  assumes "makesOwnOffering layperson"
    "\<not> priest layperson"
  shows "\<not> (\<forall> p. makesOwnOffering p \<longrightarrow> priest p)"
  using assms by blast

end
