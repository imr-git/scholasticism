theory The_Four_Causes_And_The_Middle_Fault_In_Gregory
  imports Lombard_Fault_Punishment_And_Authorship_Arguments Internal_Powers_External_Inducements_And_Consent
begin

lemma excluding_goodness_from_every_sense_of_fault_and_matter_and_form_from_moral_acts_would_eliminate_the_four_possible_modes_of_causation:
  fixes efficient final material formal :: "'k"
    and qualifies :: "'k \<Rightarrow> bool"
  assumes "\<forall> k. k = efficient \<or> k = final \<or> k = material \<or> k = formal"
    "\<not> qualifies efficient \<and> \<not> qualifies final"
    "\<not> qualifies material \<and> \<not> qualifies formal"
  shows "\<not> (\<exists> k. qualifies k)"
  using assms by metis

lemma an_apparent_good_can_provide_the_end_of_a_fault_and_the_object_it_concerns_can_provide_matter_without_being_a_bodily_constituent:
  fixes act :: "'a"
    and good wealth :: "'o"
    and aims concerns madeFrom givesForm :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "aims act good"
    "concerns act wealth \<and> \<not> madeFrom act wealth"
    "\<forall> a obj. aims a obj \<longrightarrow> givesForm a obj"
  shows "(aims act good \<and> givesForm act good) \<and> (concerns act wealth \<and> \<not> madeFrom act wealth) \<and> \<not> (\<forall> a x. concerns a x \<longrightarrow> madeFrom a x)"
  using assms by blast

lemma requiring_perfection_in_the_very_respect_in_which_a_fault_is_imperfect_would_exclude_its_producing_a_like_act:
  fixes fault :: "'a"
    and perfect producesLike :: "'a \<Rightarrow> bool"
  assumes "\<not> perfect fault"
    "\<forall> a. producesLike a \<longrightarrow> perfect a"
  shows "\<not> producesLike fault"
  using assms by blast

lemma a_morally_imperfect_act_can_retain_the_natural_actuality_required_to_dispose_someone_to_another_act:
  fixes first later :: "'a"
    and actual morallyPerfect :: "'a \<Rightarrow> bool"
    and disposes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "actual first \<and> \<not> morallyPerfect first"
    "\<forall> a. actual a \<longrightarrow> disposes a later"
  shows "(disposes first later \<and> \<not> morallyPerfect first) \<and> \<not> (\<forall> a. disposes a later \<longrightarrow> morallyPerfect a)"
  using assms by blast

lemma the_regress_objection_needs_every_fault_to_have_an_earlier_fault_as_its_cause:
  fixes first :: "'a"
    and fault :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "fault first \<and> \<not> (\<exists> e. fault e \<and> causes e first)"
  shows "\<not> (\<forall> a. fault a \<longrightarrow> (\<exists> e. fault e \<and> causes e a))"
  using assms by blast

lemma a_first_fault_with_a_cause_other_than_fault_and_a_subsequent_fault_with_a_faulty_cause_can_both_occur:
  fixes source first later :: "'a"
    and fault :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "causes source first \<and> causes first later"
    "\<not> fault source \<and> fault first \<and> fault later"
    "\<forall> a. fault a \<longrightarrow> \<not> causes a first"
  shows "(\<exists> x y. fault x \<and> fault y \<and> causes x y) \<and> (\<exists> x. \<not> fault x \<and> causes x first) \<and> \<not> (\<forall> y. fault y \<longrightarrow> (\<exists> x. fault x \<and> causes x y))"
  using assms by blast

lemma gregorys_intermediate_theft_arises_from_covetousness_and_gives_rise_to_perjury_supplying_an_instance_of_one_sin_causing_another:
  fixes cupidity theft perjury :: "'a"
    and time :: "'a \<Rightarrow> nat"
    and leads penalFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and sin :: "'a \<Rightarrow> bool"
  assumes "leads cupidity theft \<and> leads theft perjury"
    "\<forall> x y. leads x y \<longrightarrow> time x < time y"
    "\<forall> x y. leads x y \<longrightarrow> penalFor y x"
    "sin theft \<and> sin perjury"
  shows "((penalFor theft cupidity \<and> leads theft perjury) \<and> cupidity \<noteq> perjury) \<and> (\<exists> x y. sin x \<and> sin y \<and> leads x y)"
proof -
  note h = a_middle_fault_can_be_penal_for_one_fault_and_causal_for_another[where first=cupidity and middle=theft and last=perjury and time=time and leads=leads and penaltyOf=penalFor, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma an_acquired_disposition_a_removed_restraint_accumulated_wealth_and_the_ambitious_end_explain_distinct_causal_roles_among_faults:
  fixes first later avarice quarrel simony ambition :: "'a"
    and honor :: "'g"
    and producesHabit removesRestraint preparesMatter inclined unrestrained hasMatter chosenFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and seeks takesEnd moralForm :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "producesHabit first later \<and> removesRestraint first later \<and> preparesMatter avarice quarrel"
    "\<forall> a b. producesHabit a b \<longrightarrow> inclined a b"
    "\<forall> a b. removesRestraint a b \<longrightarrow> unrestrained a b"
    "\<forall> a b. preparesMatter a b \<longrightarrow> hasMatter b a"
    "seeks ambition honor"
    "chosenFor simony ambition"
    "\<forall> x y g. chosenFor x y \<longrightarrow> seeks y g \<longrightarrow> takesEnd x g"
    "\<forall> a g. takesEnd a g \<longrightarrow> moralForm a g"
  shows "((inclined first later \<and> unrestrained first later) \<and> hasMatter quarrel avarice) \<and> (takesEnd simony honor \<and> moralForm simony honor)"
proof -
  note e = one_fault_can_give_another_its_end[where seeks=seeks and chosenFor=chosenFor and takesEnd=takesEnd and simony=simony and ambition=ambition and distinction=honor, OF assms(5-7)]
  from e assms(1-4,8) show ?thesis by blast
qed

end
