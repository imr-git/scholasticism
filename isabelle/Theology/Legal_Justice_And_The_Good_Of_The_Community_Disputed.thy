theory Legal_Justice_And_The_Good_Of_The_Community_Disputed
  imports Repayment_Voluntariness_And_Rational_Appetite_Disputed
begin

lemma a_member_listed_alongside_its_peers_in_wisdom_eight_cannot_be_their_genus_on_the_objectors_division:
  fixes coordinate genusOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice temperance :: "'v"
  assumes "coordinate justice temperance"
    "\<forall> x y. coordinate x y \<longrightarrow> \<not> genusOf x y"
  shows "\<not> genusOf justice temperance"
  using assms by blast

lemma the_objection_from_the_other_cardinal_virtues_requires_generality_to_be_uniform_across_all_four:
  fixes cardinal general :: "'v \<Rightarrow> bool"
    and justice temperance :: "'v"
  assumes "cardinal justice \<and> cardinal temperance"
    "\<forall> x y. cardinal x \<longrightarrow> cardinal y \<longrightarrow> general x \<longrightarrow> general y"
    "\<not> general temperance"
  shows "\<not> general justice"
  using assms by blast

lemma excluding_self_regarding_deeds_from_all_order_to_others_would_leave_a_domain_outside_justice:
  fixes selfRegarding concernsOthers reachedByJustice :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "selfRegarding deed"
    "\<forall> a. selfRegarding a \<longrightarrow> \<not> concernsOthers a"
    "\<forall> a. reachedByJustice a \<longrightarrow> concernsOthers a"
  shows "\<not> reachedByJustice deed"
  using assms by blast

lemma aristotles_every_virtue_formula_extends_to_acts_of_distinct_virtues_under_their_legal_ordering:
  fixes actOf :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and referableToCommonGood :: "'a \<Rightarrow> bool"
    and first second :: "'v"
    and firstAct secondAct :: "'a"
  assumes "first \<noteq> second"
    "actOf firstAct first \<and> actOf secondAct second"
    "\<forall> a v. actOf a v \<longrightarrow> referableToCommonGood a"
  shows "first \<noteq> second \<and> referableToCommonGood firstAct \<and> referableToCommonGood secondAct"
  using assms by blast

lemma special_justice_can_take_its_place_among_cardinal_virtues_while_general_justice_directs_their_acts:
  fixes listed :: "'v \<Rightarrow> bool"
    and actOf :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and legalDirection :: "'a \<Rightarrow> bool"
    and particularJustice :: "'v"
    and payment :: "'a"
  assumes "listed particularJustice"
    "actOf payment particularJustice"
    "\<forall> a v. actOf a v \<longrightarrow> legalDirection a"
  shows "listed particularJustice \<and> legalDirection payment"
  using assms by blast

lemma a_good_requiring_rational_comparison_exceeds_the_range_of_appetite_confined_to_the_sensible:
  fixes reaches :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and sensible :: "'o \<Rightarrow> bool"
    and senseAppetite :: "'p"
    and commonGood :: "'o"
  assumes "\<forall> x. reaches senseAppetite x \<longrightarrow> sensible x"
    "\<not> sensible commonGood"
  shows "\<not> reaches senseAppetite commonGood"
  using assms by (rule a_relational_object_requires_the_appetite_informed_by_reason)

lemma a_self_regarding_action_can_fall_under_legal_justice_through_its_further_order_to_the_common_good:
  fixes properTo :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and servesCommonGood legalJustice :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and virtue :: "'v"
  assumes "properTo act virtue"
    "servesCommonGood act"
    "\<forall> a. servesCommonGood a \<longrightarrow> legalJustice a"
  shows "properTo act virtue \<and> legalJustice act"
  using assms by (rule legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good)

lemma identity_in_essence_follows_if_aristotles_different_account_of_being_names_two_descriptions_of_one_habit:
  fixes denotes :: "'n \<Rightarrow> 'h"
    and virtueName legalName :: "'n"
    and habit :: "'h"
  assumes "denotes virtueName = habit"
    "denotes legalName = habit"
  shows "denotes virtueName = denotes legalName"
  using assms by metis

lemma aristotles_whole_virtue_claim_entails_essential_identity_only_on_the_objectors_exhaustion_of_whole_and_part:
  fixes isPart identicalInEssence :: "'v \<Rightarrow> bool"
    and legalJustice :: "'v"
  assumes "\<not> isPart legalJustice"
    "\<forall> v. \<not> identicalInEssence v \<longrightarrow> isPart v"
  shows "identicalInEssence legalJustice"
  using assms by blast

lemma adding_a_further_end_to_a_temperate_deed_can_leave_its_eliciting_habit_the_same:
  fixes elicitedBy :: "'a \<Rightarrow> 'h"
    and furtherEnd :: "'a \<Rightarrow> 'e"
    and temperance :: "'h"
    and divineGood :: "'e"
    and deed :: "'a"
  assumes "elicitedBy deed = temperance"
    "furtherEnd deed = divineGood"
  shows "\<exists> a. elicitedBy a = temperance \<and> furtherEnd a = divineGood"
  using assms by blast

lemma excluding_purposeless_virtuous_acts_would_entail_their_common_ordering_given_the_objectors_rule_about_goods_of_parts:
  fixes virtuous commonOrder purposeless :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. \<not> commonOrder a \<longrightarrow> purposeless a"
    "\<forall> a. virtuous a \<longrightarrow> \<not> purposeless a"
  shows "\<forall> a. virtuous a \<longrightarrow> commonOrder a"
  using assms by blast

lemma private_virtue_without_competence_in_civic_affairs_refutes_simple_coextension_of_the_two_dispositions:
  fixes privateVirtue civicVirtue :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "privateVirtue person \<and> \<not> civicVirtue person"
  shows "\<not> (\<forall> p. privateVirtue p \<longleftrightarrow> civicVirtue p)"
  using assms by blast

lemma the_habit_performing_an_act_remains_identifiable_when_the_act_is_named_from_legal_justices_direction:
  fixes elicitingHabit :: "'a \<Rightarrow> 'h"
    and commanded calledLegal :: "'a \<Rightarrow> bool"
    and deed :: "'a"
    and temperance :: "'h"
  assumes "elicitingHabit deed = temperance"
    "commanded deed"
    "\<forall> a. commanded a \<longrightarrow> calledLegal a"
  shows "elicitingHabit deed = temperance \<and> calledLegal deed"
  using assms by blast

lemma one_can_predicate_legal_justice_of_the_commanded_deed_while_distinguishing_its_two_ends:
  fixes immediateEnd furtherEnd :: "'a \<Rightarrow> 'e"
    and calledLegal :: "'a \<Rightarrow> bool"
    and action :: "'a"
  assumes "calledLegal action"
    "immediateEnd action \<noteq> furtherEnd action"
  shows "\<exists> a. calledLegal a \<and> immediateEnd a \<noteq> furtherEnd a"
  using assms by blast

lemma legal_justices_common_formal_end_distinguishes_it_from_the_virtue_commanded_toward_that_end:
  fixes formalEnd :: "'v \<Rightarrow> 'e"
    and legalJustice particularVirtue :: "'v"
  assumes "formalEnd legalJustice \<noteq> formalEnd particularVirtue"
  shows "legalJustice \<noteq> particularVirtue"
  using assms by (rule generality_of_direction_need_not_be_identity_of_every_habit)

end
