theory Prudence_And_Its_Parts
  imports Prudence_In_Action
begin

datatype prudential_part_kind = Integral_Part | Subjective_Part | Potential_Part

datatype prudential_part = Memory | Understanding | Teachableness | Quick_Discovery
  | Reasoning | Foresight | Circumspection | Caution | Personal | Household
  | Political | Royal | Military | Sound_Counsel | Ordinary_Judgment | Exceptional_Judgment

fun prudential_kind :: "prudential_part \<Rightarrow> prudential_part_kind" where
  "prudential_kind Personal = Subjective_Part"
| "prudential_kind Household = Subjective_Part"
| "prudential_kind Political = Subjective_Part"
| "prudential_kind Royal = Subjective_Part"
| "prudential_kind Military = Subjective_Part"
| "prudential_kind Sound_Counsel = Potential_Part"
| "prudential_kind Ordinary_Judgment = Potential_Part"
| "prudential_kind Exceptional_Judgment = Potential_Part"
| "prudential_kind _ = Integral_Part"

lemma each_sense_of_a_part_has_a_different_kind_of_witness:
  "\<forall>k :: prudential_part_kind. \<exists>p. prudential_kind p = k"
proof
  fix k :: prudential_part_kind
  show "\<exists>p. prudential_kind p = k"
  proof (cases k)
    case Integral_Part
    then show ?thesis by (intro exI[where x=Memory]) simp
  next
    case Subjective_Part
    then show ?thesis by (intro exI[where x=Household]) simp
  next
    case Potential_Part
    then show ?thesis by (intro exI[where x=Sound_Counsel]) simp
  qed
qed

lemma different_catalogues_raise_a_problem_if_both_claim_the_same_granularity:
  fixes inShort inLong :: "'p \<Rightarrow> bool"
    and feature :: "'p"
  assumes "inLong feature"
    "\<not> inShort feature"
  shows "\<not> (\<forall> p. inLong p \<longleftrightarrow> inShort p)"
  using assms by blast

lemma the_sciences_objection_requires_an_exclusion_rule:
  fixes science part :: "'d \<Rightarrow> bool"
    and politics :: "'d"
  assumes "science politics"
    "\<forall> d. part d \<longrightarrow> \<not> science d"
  shows "\<not> part politics"
  using assms by blast

lemma an_unrestricted_capacity_can_reach_beyond_prudential_matters:
  fixes inCapacity prudentMatter :: "'t \<Rightarrow> bool"
    and speculativeCase :: "'t"
  assumes "inCapacity speculativeCase"
    "\<not> prudentMatter speculativeCase"
  shows "\<not> (\<forall> t. inCapacity t \<longrightarrow> prudentMatter t)"
  using assms by blast

lemma the_objection_about_use_needs_separate_parts_for_separate_acts:
  fixes practical :: "'a \<Rightarrow> bool"
    and serves :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and execution :: "'a"
  assumes "practical execution"
    "\<forall> a. practical a \<longrightarrow> (\<exists> h. serves h a)"
  shows "\<exists> h. serves h execution"
  using assms by blast

lemma the_objection_about_solicitude_assumes_explicit_membership:
  fixes pertinent listed :: "'f \<Rightarrow> bool"
    and solicitude :: "'f"
  assumes "pertinent solicitude"
    "\<not> listed solicitude"
  shows "\<not> (\<forall> f. pertinent f \<longrightarrow> listed f)"
  using assms by blast

lemma one_broad_heading_can_include_two_distinct_conditions:
  fixes heading :: "'f \<Rightarrow> 'h"
    and caution circumspection :: "'f"
    and foresight :: "'h"
  assumes "caution \<noteq> circumspection"
    "heading caution = foresight"
    "heading circumspection = foresight"
  shows "\<not> (\<forall> x y. heading x = heading y \<longrightarrow> x = y)"
  using assms by metis

lemma an_art_of_governing_and_a_science_can_share_a_name:
  fixes nameOf :: "'d \<Rightarrow> 'n"
    and directsAction :: "'d \<Rightarrow> bool"
    and practice speculativeStudy :: "'d"
  assumes "nameOf practice = nameOf speculativeStudy"
    "directsAction practice"
    "\<not> directsAction speculativeStudy"
  shows "practice \<noteq> speculativeStudy \<and> nameOf practice = nameOf speculativeStudy"
  using assms by metis

lemma restriction_of_a_general_capacity_restores_the_prudential_scope:
  fixes cognitive practical :: "'t \<Rightarrow> bool"
    and speculation :: "'t"
  assumes "cognitive speculation"
    "\<not> practical speculation"
  shows "(\<forall> t. cognitive t \<and> practical t \<longrightarrow> practical t) \<and> \<not> (\<forall> t. cognitive t \<longrightarrow> practical t)"
  using assms by blast

lemma execution_can_follow_command_through_the_obedience_of_subordinate_powers:
  fixes rightlyCommanded obeyed rightlyUsed :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "rightlyCommanded act"
    "\<forall> a. rightlyCommanded a \<longrightarrow> obeyed a"
    "\<forall> a. rightlyCommanded a \<longrightarrow> obeyed a \<longrightarrow> rightlyUsed a"
  shows "rightlyUsed act"
  using assms by blast

lemma an_included_feature_needs_no_second_heading_to_be_covered:
  fixes includedInForesight namedIndependently covered :: "'f \<Rightarrow> bool"
    and solicitude :: "'f"
  assumes "includedInForesight solicitude"
    "\<not> namedIndependently solicitude"
    "\<forall> f. includedInForesight f \<longrightarrow> covered f"
  shows "covered solicitude \<and> \<not> namedIndependently solicitude"
  using assms by blast

end
