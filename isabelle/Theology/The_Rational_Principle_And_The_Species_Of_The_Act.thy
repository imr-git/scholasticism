theory The_Rational_Principle_And_The_Species_Of_The_Act
  imports Moral_Goodness Moral_Last_End
begin

lemma a_difference_can_specify_one_power_and_be_incidental_to_another:
  fixes color sound :: "'object"
    and intellectual sensory :: "'object \<Rightarrow> 'kind"
  assumes oneAsIntelligible: "intellectual color = intellectual sound"
    and distinctForSense: "sensory color \<noteq> sensory sound"
  shows "intellectual color = intellectual sound \<and> \<not> ((\<forall> x y. intellectual x = intellectual y \<longrightarrow> sensory x = sensory y))"
using assms by metis

lemma one_generative_effect_can_follow_performances_that_differ_as_rational_actions:
  fixes marital adulterous :: "'act"
    and naturalEffect :: "'act \<Rightarrow> 'effect"
    and moralKind :: "'act \<Rightarrow> 'kind"
    and fits :: "'kind \<Rightarrow> bool"
    and praised blamed :: "'act \<Rightarrow> bool"
  assumes generation: "naturalEffect marital = naturalEffect adulterous"
    and marriage: "fits (moralKind marital)"
    and adultery: "\<not> fits (moralKind adulterous)"
    and praise: "(\<forall> a. fits (moralKind a) \<longrightarrow> praised a)"
    and blame: "(\<forall> a. \<not> fits (moralKind a) \<longrightarrow> blamed a)"
  shows "naturalEffect marital = naturalEffect adulterous \<and> moralKind marital \<noteq> moralKind adulterous \<and> praised marital \<and> blamed adulterous"
proof -
  have d: "moralKind marital \<noteq> moralKind adulterous" by (rule rational_difference_distinguishes_moral_species[where species=moralKind and fitsReason=fits and good=marital and evil=adulterous, OF marriage adultery])
  show ?thesis using d generation praise blame marriage adultery by blast
qed

lemma privation_of_due_order_can_belong_to_a_choice_with_a_positive_object:
  fixes taking :: "'act"
    and property :: "'object"
    and chooses dueOrder :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes positive: "chooses taking property"
    and disordered: "\<not> dueOrder taking property"
  shows "((\<exists> obj. chooses taking obj)) \<and> \<not> ((\<forall> a obj. chooses a obj \<longrightarrow> dueOrder a obj))"
using assms by metis

lemma a_different_essential_principle_changes_what_counts_as_a_specific_difference:
  fixes living dead :: "'body"
    and humanA humanB :: "'person"
    and formOf :: "'body \<Rightarrow> 'form"
    and humanKind :: "'person \<Rightarrow> 'species"
    and aliveForm :: "'form \<Rightarrow> bool"
    and goodPerson :: "'person \<Rightarrow> bool"
  assumes humanity: "humanKind humanA = humanKind humanB"
    and moralContrast: "goodPerson humanA \<and> \<not> goodPerson humanB"
    and life: "aliveForm (formOf living)"
    and death: "\<not> aliveForm (formOf dead)"
  shows "(humanKind humanA = humanKind humanB \<and> goodPerson humanA \<and> \<not> goodPerson humanB) \<and> formOf living \<noteq> formOf dead"
using assms by metis

lemma liberality_and_prodigality_can_elicit_distinct_kinds_of_deed:
  fixes liberality prodigality :: "'habitkind"
    and generous excessive :: "'act"
    and species :: "'act \<Rightarrow> 'kind"
    and correspondingHabit :: "'kind \<Rightarrow> 'habitkind"
  assumes properGift: "correspondingHabit (species generous) = liberality"
    and improperGift: "correspondingHabit (species excessive) = prodigality"
    and distinct: "liberality \<noteq> prodigality"
  shows "species generous \<noteq> species excessive"
using assms by metis

lemma a_circumstance_that_changes_rational_conformity_cannot_leave_the_moral_kind_fixed:
  fixes ordinary qualifiedAct :: "'act"
    and outward :: "'act \<Rightarrow> 'performance"
    and moral :: "'act \<Rightarrow> 'kind"
    and fits :: "'kind \<Rightarrow> bool"
  assumes samePerformance: "outward ordinary = outward qualifiedAct"
    and good: "fits (moral ordinary)"
    and bad: "\<not> fits (moral qualifiedAct)"
  shows "outward ordinary = outward qualifiedAct \<and> moral ordinary \<noteq> moral qualifiedAct"
using assms by metis

lemma the_intended_end_specifies_the_act_of_will_under_both_accounts_of_motion:
  fixes choiceAct :: "'act"
    and intended principle terminus :: "'act \<Rightarrow> 'goal"
    and classify :: "'goal \<Rightarrow> 'kind"
    and active passiveKind inner :: "'act \<Rightarrow> 'kind"
  assumes source: "principle choiceAct = intended choiceAct"
    and goal: "terminus choiceAct = intended choiceAct"
    and fromSource: "active choiceAct = classify (principle choiceAct)"
    and fromTerm: "passiveKind choiceAct = classify (terminus choiceAct)"
    and interior: "inner choiceAct = active choiceAct"
  shows "inner choiceAct = classify (intended choiceAct) \<and> passiveKind choiceAct = classify (intended choiceAct)"
proof -
  have h: "active choiceAct = classify (intended choiceAct) \<and> passiveKind choiceAct = classify (intended choiceAct)"
    by (rule specification_by_end[where a=choiceAct and intended=intended and principle=principle and terminus=terminus and formal_species=classify and active=active]) (fact source, fact goal, fact fromSource, fact fromTerm)
  show ?thesis using h interior by simp
qed

lemma one_exterior_kind_can_serve_different_interior_choices_as_in_alms_and_vainglory:
  fixes almsForRelief almsForGlory :: "'act"
    and matter goal :: "'act \<Rightarrow> 'object"
    and classMatter classGoal :: "'object \<Rightarrow> 'kind"
  assumes outward: "matter almsForRelief = matter almsForGlory"
    and intention: "classGoal (goal almsForRelief) \<noteq> classGoal (goal almsForGlory)"
  shows "classMatter (matter almsForRelief) = classMatter (matter almsForGlory) \<and> \<not> ((\<forall> a b. classMatter (matter a) = classMatter (matter b) \<longrightarrow> classGoal (goal a) = classGoal (goal b)))"
proof -
  have prior: "classMatter (matter almsForRelief) = classMatter (matter almsForGlory) \<and> classGoal (goal almsForRelief) \<noteq> classGoal (goal almsForGlory)"
    by (rule inner_and_outer_specification[where object=matter and endOf=goal and material=classMatter and formal=classGoal and x=almsForRelief and y=almsForGlory, OF outward intention])
  then show ?thesis by blast
qed

lemma several_exterior_kinds_can_be_ordered_to_one_end_of_vainglory:
  fixes a b :: "'act"
    and exterior interior :: "'act \<Rightarrow> 'kind"
    and intended :: "'act \<Rightarrow> 'goal"
    and byEnd :: "'goal \<Rightarrow> 'kind"
  assumes actsDiffer: "exterior a \<noteq> exterior b"
    and glory: "intended a = intended b"
    and formal: "(\<forall> x. interior x = byEnd (intended x))"
  shows "interior a = interior b \<and> exterior a \<noteq> exterior b"
using assms by metis

lemma the_outward_fault_remains_when_the_agent_is_named_principally_from_another_aim:
  fixes deed :: "'act"
    and outwardFault intendedFault :: "'fault"
    and byObject byPurpose principal :: "'act \<Rightarrow> 'fault"
  assumes means: "byObject deed = outwardFault"
    and aim: "byPurpose deed = intendedFault"
    and voluntary: "(\<forall> a. principal a = byPurpose a)"
    and different: "outwardFault \<noteq> intendedFault"
  shows "principal deed = intendedFault \<and> byObject deed \<noteq> principal deed"
using assms by metis

end
