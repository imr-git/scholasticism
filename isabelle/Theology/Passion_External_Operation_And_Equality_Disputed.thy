theory Passion_External_Operation_And_Equality_Disputed
  imports Immediate_Claims_And_The_Reach_Of_Justice_Disputed
begin

lemma reading_pleasure_and_sorrow_as_the_proper_matter_of_every_moral_virtue_would_apply_that_reading_to_justice:
  fixes moral hasPassionAsMatter :: "'v \<Rightarrow> bool"
    and justice :: "'v"
  assumes "moral justice"
    "\<forall> v. moral v \<longrightarrow> hasPassionAsMatter v"
  shows "hasPassionAsMatter justice"
  using assms by blast

lemma the_claim_that_any_disordered_passion_makes_an_outward_deed_unjust_would_make_passional_rectitude_necessary_for_just_dealing:
  fixes disorderedPassion justDealing :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<forall> a. disorderedPassion a \<longrightarrow> \<not> justDealing a"
    "justDealing deed"
  shows "\<not> disorderedPassion deed"
  using assms by blast

lemma giving_particular_justice_the_full_range_of_legal_justice_would_include_the_acts_of_virtues_concerned_with_passions:
  fixes concernsPassion reachedByLegal reachedByParticular :: "'a \<Rightarrow> bool"
    and regulation :: "'a"
  assumes "concernsPassion regulation"
    "reachedByLegal regulation"
    "\<forall> a. reachedByLegal a \<longrightarrow> reachedByParticular a"
  shows "\<exists> a. concernsPassion a \<and> reachedByParticular a"
  using assms by blast

lemma aristotles_description_of_justice_by_operations_can_hold_while_two_different_feelings_accompany_the_same_due:
  fixes due :: "'s \<Rightarrow> 'g"
    and feeling :: "'s \<Rightarrow> 'd"
    and first second :: "'s"
  assumes "due first = due second"
    "feeling first \<noteq> feeling second"
  shows "\<not> (\<forall> x y. due x = due y \<longrightarrow> feeling x = feeling y)"
  using assms by (rule an_inward_passion_need_not_alter_an_external_due)

lemma rejoicing_in_a_just_deed_as_its_consequence_leaves_open_which_object_specifies_the_deed:
  fixes properMatter consequence :: "'a \<Rightarrow> 'o"
    and justDeed :: "'a"
    and payment joy :: "'o"
  assumes "properMatter justDeed = payment"
    "consequence justDeed = joy"
    "payment \<noteq> joy"
  shows "properMatter justDeed \<noteq> consequence justDeed"
  using assms by metis

datatype conduct_case = MaliciousTaking | UnactedDesire
fun acquisitive_desire :: "conduct_case \<Rightarrow> bool" where
  "acquisitive_desire MaliciousTaking = False" | "acquisitive_desire UnactedDesire = True"
fun wrongful_taking :: "conduct_case \<Rightarrow> bool" where
  "wrongful_taking MaliciousTaking = True" | "wrongful_taking UnactedDesire = False"

lemma acquisitive_desire_and_wrongful_taking_can_each_occur_without_the_other:
  "(\<not> (\<forall>a. acquisitive_desire a \<longrightarrow> wrongful_taking a)) \<and>
   (\<not> (\<forall>a. wrongful_taking a \<longrightarrow> acquisitive_desire a))"
  by (metis acquisitive_desire.simps wrongful_taking.simps)

lemma the_common_good_can_be_a_further_end_of_an_interior_disposition_without_making_it_a_due_to_a_particular_neighbor:
  fixes servesCommonGood settlesPersonalClaim :: "'a \<Rightarrow> bool"
    and selfDiscipline :: "'a"
  assumes "servesCommonGood selfDiscipline"
    "\<not> settlesPersonalClaim selfDiscipline"
  shows "\<not> (\<forall> a. servesCommonGood a \<longrightarrow> settlesPersonalClaim a)"
  using assms by blast

lemma excluding_a_mean_of_the_thing_from_the_mean_of_reason_would_exclude_it_from_justice_as_a_moral_virtue:
  fixes moral rationalMean realMean :: "'v \<Rightarrow> bool"
    and justice :: "'v"
  assumes "moral justice"
    "\<forall> v. moral v \<longrightarrow> rationalMean v"
    "\<forall> v. rationalMean v \<longrightarrow> \<not> realMean v"
  shows "\<not> realMean justice"
  using assms by blast

lemma if_every_good_called_simply_good_admitted_no_excess_then_a_mean_between_excess_and_defect_would_be_unavailable:
  fixes simplyGood admitsExcess hasExternalMean :: "'g \<Rightarrow> bool"
    and matter :: "'g"
  assumes "simplyGood matter"
    "\<forall> g. simplyGood g \<longrightarrow> \<not> admitsExcess g"
    "\<forall> g. hasExternalMean g \<longrightarrow> admitsExcess g"
  shows "\<not> hasExternalMean matter"
  using assms by blast

lemma one_outward_description_can_receive_different_measures_under_different_relations:
  fixes appropriateMeasure :: "'p \<Rightarrow> 'd"
    and first second :: "'p"
  assumes "appropriateMeasure first \<noteq> appropriateMeasure second"
  shows "\<not> (\<forall> x y. appropriateMeasure x = appropriateMeasure y)"
  using assms by blast

lemma equal_and_opposite_deviations_from_an_external_due_preserve_twice_that_due:
  fixes owed step :: nat
  assumes "step \<le> owed"
  shows "(owed + step) + (owed - step) = owed + owed"
  using assms by arith

lemma reason_can_identify_exact_repayment_by_ruling_out_both_defect_and_excess:
  fixes owed award :: nat
  assumes "\<not> award < owed" "\<not> owed < award"
  shows "meets_due owed award"
proof (rule the_external_mean_is_neither_excess_nor_defect[THEN iffD2])
  show "\<not> award < owed \<and> \<not> owed < award" using assms by blast
qed

lemma a_good_in_its_nature_can_be_used_badly_and_so_does_not_meet_the_condition_of_goodness_in_every_respect:
  fixes naturallyGood :: "'g \<Rightarrow> bool"
    and appropriate :: "'g \<Rightarrow> 'u \<Rightarrow> bool"
    and wealth :: "'g"
    and abuse :: "'u"
  assumes "naturallyGood wealth"
    "\<not> appropriate wealth abuse"
  shows "naturallyGood wealth \<and> \<not> (\<forall> u. appropriate wealth u)"
  using assms by blast

lemma applying_one_rule_to_different_objective_relations_can_yield_different_measures_of_redress:
  fixes relation :: "'i \<Rightarrow> 'r"
    and redress :: "'r \<Rightarrow> 'd"
    and first second :: "'i"
  assumes "relation first \<noteq> relation second"
    "\<forall> r s. redress r = redress s \<longrightarrow> r = s"
  shows "redress (relation first) \<noteq> redress (relation second)"
  using assms by blast

end
