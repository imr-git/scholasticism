theory The_Good_Of_The_Object_As_Willed
  imports Moral_Good_Will Apprehension_And_Fruition
begin

lemma a_choice_can_pursue_a_good_as_it_appears_and_fail_the_measure_of_right_appetite:
  fixes agent :: "'person"
    and endChosen :: "'good"
    and wills suitable appears :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and trulyFit :: "'good \<Rightarrow> bool"
    and rightChoice :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes appetite: "(\<forall> p g. wills p g \<longrightarrow> suitable p g)"
    and presentation: "(\<forall> p g. suitable p g \<longrightarrow> appears p g)"
    and choice: "wills agent endChosen"
    and deception: "\<not> trulyFit endChosen"
    and standard: "(\<forall> p g. rightChoice p g \<longrightarrow> trulyFit g)"
  shows "appears agent endChosen \<and> \<not> rightChoice agent endChosen \<and> \<not> ((\<forall> p g. wills p g \<longrightarrow> rightChoice p g))"
proof -
  have h: "appears agent endChosen \<and> \<not> trulyFit endChosen" by (rule apparent_good_as_object[where wills=wills and appearsSuitable=suitable and appearsGood=appears and reallyGood=trulyFit and p=agent and g=endChosen, OF appetite presentation choice deception])
  show ?thesis using h standard choice by blast
qed

lemma an_operation_can_be_an_end_while_desire_of_that_end_falls_short_of_attainment:
  fixes seeking possessing :: "'stage"
    and desires attained rejoices :: "'stage \<Rightarrow> bool"
  assumes desire: "desires seeking"
    and absence: "\<not> attained seeking"
    and obtained: "attained possessing"
    and joy: "rejoices possessing"
    and afterAttainment: "(\<forall> s. rejoices s \<longrightarrow> attained s)"
  shows "(\<not> ((\<forall> s. desires s \<longrightarrow> attained s)) \<and> \<not> rejoices seeking) \<and> seeking \<noteq> possessing"
proof -
  have prior: "\<And>s. rejoices s \<Longrightarrow> attained s" using afterAttainment by blast
  have order: "\<not> (\<forall>s. desires s \<longrightarrow> attained s) \<and> \<not> rejoices seeking \<and> attained possessing \<and> rejoices possessing" by (rule the_example_of_money_supplies_a_counterexample_to_acquisition_by_desire_alone[where start=seeking and finish=possessing and desires=desires and holds=attained and rejoices=rejoices, OF desire absence obtained joy prior])
  show ?thesis using order absence by metis
qed

lemma natural_goodness_of_a_thing_leaves_open_the_willing_of_it_under_different_descriptions:
  fixes right wrong :: "'volition"
    and thing :: "'volition \<Rightarrow> 'thing"
    and aspect :: "'volition \<Rightarrow> 'aspect"
    and kind :: "'volition \<Rightarrow> 'kind"
    and fromObject :: "'aspect \<Rightarrow> 'kind"
    and naturalGood :: "'thing \<Rightarrow> bool"
  assumes sameThing: "thing right = thing wrong"
    and positive: "naturalGood (thing right)"
    and criterion: "(\<forall> a. kind a = fromObject (aspect a))"
    and difference: "kind right \<noteq> kind wrong"
  shows "naturalGood (thing wrong) \<and> aspect right \<noteq> aspect wrong \<and> \<not> ((\<forall> x y. thing x = thing y \<longrightarrow> kind x = kind y))"
proof -
  have aspects: "aspect right \<noteq> aspect wrong" by (rule object_specifies_good_or_bad_willing[where object=aspect and fromObject=fromObject and species=kind and x=right and y=wrong, OF criterion difference])
  show ?thesis using aspects sameThing difference positive by metis
qed

lemma justice_directs_its_characteristic_willing_to_what_is_just:
  fixes agent :: "'person"
    and share :: "'object"
    and justice :: "'person \<Rightarrow> bool"
    and chooses :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
    and isJust goodForChoice :: "'object \<Rightarrow> bool"
  assumes habit: "justice agent"
    and decision: "chooses agent share"
    and characteristic: "(\<forall> p x. justice p \<longrightarrow> chooses p x \<longrightarrow> isJust x)"
    and fitting: "(\<forall> x. isJust x \<longrightarrow> goodForChoice x)"
  shows "isJust share \<and> goodForChoice share"
using assms by blast

lemma the_end_of_willing_and_its_object_supply_one_formal_measure:
  fixes w :: "'volition"
    and intended formalObject :: "'volition \<Rightarrow> 'good"
    and fit :: "'good \<Rightarrow> bool"
    and good :: "'volition \<Rightarrow> bool"
  assumes endIsObject: "formalObject w = intended w"
    and criterion: "good w \<longleftrightarrow> fit (formalObject w)"
  shows "(good w \<longleftrightarrow> fit (intended w)) \<and> (fit (formalObject w) \<longleftrightarrow> fit (intended w))"
using assms by simp

lemma an_incidental_change_preserving_the_formal_object_preserves_the_verdict_on_willing:
  fixes first second :: "'volition"
    and circumstance :: "'volition \<Rightarrow> 'setting"
    and object :: "'volition \<Rightarrow> 'object"
    and fit :: "'object \<Rightarrow> bool"
    and right :: "'volition \<Rightarrow> bool"
  assumes changed: "circumstance first \<noteq> circumstance second"
    and same: "object first = object second"
    and criterion: "(\<forall> a. right a \<longleftrightarrow> fit (object a))"
  shows "(right first \<longleftrightarrow> right second) \<and> \<not> ((\<forall> a b. object a = object b \<longrightarrow> circumstance a = circumstance b))"
proof -
  have initial: "right first \<longleftrightarrow> right second" by (rule constant_formal_object_constant_will_goodness[where object=object and goodObject=fit and goodWill=right and x=first and y=second, OF criterion same])
  show ?thesis using initial changed same by blast
qed

lemma a_due_good_can_be_omitted_while_another_good_is_willed:
  fixes first due :: "'aim"
    and rightToWant nowRequired chosen :: "'aim \<Rightarrow> bool"
    and omitted :: "'aim \<Rightarrow> bool"
  assumes fit: "rightToWant first"
    and chosenGood: "chosen first"
    and obligation: "nowRequired due"
    and neglected: "\<not> chosen due"
    and omission: "(\<forall> g. nowRequired g \<longrightarrow> \<not> chosen g \<longrightarrow> omitted g)"
  shows "(rightToWant first \<and> chosen first) \<and> omitted due \<and> first \<noteq> due"
using assms by blast

lemma an_ignorance_of_circumstance_can_exclude_choosing_the_act_under_its_wrongful_aspect:
  fixes agent :: "'person"
    and knowsCondition choosesQualified choosesBare :: "'person \<Rightarrow> bool"
  assumes ignorance: "\<not> knowsCondition agent"
    and unqualified: "choosesBare agent"
    and specific: "(\<forall> p. choosesQualified p \<longrightarrow> knowsCondition p)"
  shows "choosesBare agent \<and> \<not> choosesQualified agent \<and> \<not> ((\<forall> p. choosesBare p \<longrightarrow> choosesQualified p))"
using assms by blast

lemma choosing_to_do_a_deed_at_a_forbidden_time_changes_what_the_agent_wants:
  fixes deed :: "'deed"
    and occasion :: "'time"
    and goodKind :: "'deed \<Rightarrow> bool"
    and permitted chosenPair rightChoice :: "'deed \<Rightarrow> 'time \<Rightarrow> bool"
  assumes generic: "goodKind deed"
    and intention: "chosenPair deed occasion"
    and undue: "\<not> permitted deed occasion"
    and standard: "(\<forall> d t. chosenPair d t \<longrightarrow> rightChoice d t \<longrightarrow> permitted d t)"
  shows "goodKind deed \<and> \<not> rightChoice deed occasion \<and> \<not> ((\<forall> d t. goodKind d \<longrightarrow> chosenPair d t \<longrightarrow> rightChoice d t))"
using assms by blast

end
