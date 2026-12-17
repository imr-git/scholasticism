theory Aquinas_SupplementBetrothalAndConditions
  imports Aquinas_SupplementMarriageGraceAndPerfection
begin

lemma the_etymology_from_sureties_excludes_a_simple_promise_only_if_the_name_denotes_a_required_part:
  fixes barePromise :: "'e"
    and involvesSurety betrothal :: "'e \<Rightarrow> bool"
  assumes "\<not> involvesSurety barePromise"
      "(\<forall> x. betrothal x \<longrightarrow> involvesSurety x)"
  shows "\<not> betrothal barePromise"
  using assms by blast

lemma the_absence_of_judicial_compulsion_defeats_promissory_character_only_if_every_promise_is_enforced_that_way:
  fixes betrothal :: "'e"
    and promise enforcedByCourt :: "'e \<Rightarrow> bool"
  assumes "\<not> enforcedByCourt betrothal"
      "(\<forall> x. promise x \<longrightarrow> enforcedByCourt x)"
  shows "\<not> promise betrothal"
  using assms by blast

lemma additional_security_excludes_definition_as_promise_only_if_the_definition_forbids_every_confirmation:
  fixes swornBetrothal :: "'e"
    and hasConfirmation simplyPromise :: "'e \<Rightarrow> bool"
  assumes "hasConfirmation swornBetrothal"
      "(\<forall> x. simplyPromise x \<longrightarrow> \<not> hasConfirmation x)"
  shows "\<not> simplyPromise swornBetrothal"
  using assms by blast

lemma a_condition_on_a_betrothal_rules_out_a_free_future_marriage_only_if_every_condition_impairs_free_consent:
  fixes undertaking :: "'e"
    and conditional freePromiseOfMarriage :: "'e \<Rightarrow> bool"
  assumes "conditional undertaking"
      "(\<forall> x. freePromiseOfMarriage x \<longrightarrow> \<not> conditional x)"
  shows "\<not> freePromiseOfMarriage undertaking"
  using assms by blast

lemma jamess_critique_would_exclude_betrothal_if_every_statement_about_a_future_act_were_blameworthy:
  fixes promise :: "'e"
    and concernsFuture blameworthy fittingToSacrament :: "'e \<Rightarrow> bool"
  assumes "concernsFuture promise"
      "(\<forall> x. concernsFuture x \<longrightarrow> blameworthy x)"
      "(\<forall> x. fittingToSacrament x \<longrightarrow> \<not> blameworthy x)"
  shows "\<not> fittingToSacrament promise"
  using assms by blast

lemma use_of_one_title_after_a_present_marriage_challenges_a_future_only_definition_if_the_title_has_one_sense:
  fixes alreadyMarried :: "'e"
    and calledBetrothed stillPromisesUnion :: "'e \<Rightarrow> bool"
  assumes "calledBetrothed alreadyMarried"
      "\<not> stillPromisesUnion alreadyMarried"
  shows "\<not> ((\<forall> x. calledBetrothed x \<longrightarrow> stillPromisesUnion x))"
  using assms by blast

datatype betrothal_condition = SimpleBetrothal | LawfulCondition | AgainstMarriageGoods | UnrelatedWrong
datatype betrothal_disposition = PromiseStands | ConditionUnfulfilled | VoidPromise | StandsAfterRemoval
fun assess_betrothal_condition :: "betrothal_condition \<Rightarrow> bool \<Rightarrow> betrothal_disposition" where
  "assess_betrothal_condition SimpleBetrothal f = PromiseStands" |
  "assess_betrothal_condition LawfulCondition f = (if f then PromiseStands else ConditionUnfulfilled)" |
  "assess_betrothal_condition AgainstMarriageGoods f = VoidPromise" |
  "assess_betrothal_condition UnrelatedWrong f = StandsAfterRemoval"

lemma the_condition_model_distinguishes_lawful_dependence_void_betrothal_and_a_promise_purged_of_an_unrelated_wrong:
  "(assess_betrothal_condition c f = VoidPromise \<longleftrightarrow> c = AgainstMarriageGoods) \<and>
   (assess_betrothal_condition c f = StandsAfterRemoval \<longleftrightarrow> c = UnrelatedWrong) \<and>
   (assess_betrothal_condition c True \<noteq> assess_betrothal_condition c False \<longleftrightarrow> c = LawfulCondition)"
  by (cases c; cases f) simp_all

lemma confirmation_by_sureties_presupposes_a_promise_without_being_identical_with_the_promise:
  fixes guaranty promise :: "'e"
    and confirms :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and underlyingPromise :: "'e \<Rightarrow> bool"
  assumes "confirms guaranty promise"
      "(\<forall> x y. confirms x y \<longrightarrow> underlyingPromise y)"
      "guaranty \<noteq> promise"
  shows "underlyingPromise promise \<and> guaranty \<noteq> promise"
  using assms by blast

lemma penitential_accountability_for_breaking_a_promise_does_not_entail_contentious_compulsion_to_perform_a_marriage:
  fixes caseAtIssue :: "'e"
    and brokenWithoutImpediment accountable compelledInCourt :: "'e \<Rightarrow> bool"
  assumes "brokenWithoutImpediment caseAtIssue"
      "(\<forall> x. brokenWithoutImpediment x \<longrightarrow> accountable x)"
      "\<not> compelledInCourt caseAtIssue"
  shows "accountable caseAtIssue \<and> \<not> compelledInCourt caseAtIssue"
  using assms by blast

lemma earnest_and_an_oath_may_strengthen_the_same_promise_while_leaving_its_promissory_object_fixed:
  fixes oath earnest :: "'e"
    and futureMarriage :: "'f"
    and confirms :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and promised :: "'f \<Rightarrow> bool"
  assumes "confirms oath futureMarriage \<and> confirms earnest futureMarriage"
      "(\<forall> x y. confirms x y \<longrightarrow> promised y)"
  shows "promised futureMarriage \<and> ((\<exists> y. confirms oath y \<and> confirms earnest y))"
  using assms by blast

lemma promising_a_dowry_and_exacting_a_penalty_for_refusal_have_distinct_consequences_for_free_consent:
  fixes dowry penalty :: "'e"
    and transfersProperty burdensRefusal compatibleWithFreedom :: "'e \<Rightarrow> bool"
  assumes "transfersProperty dowry \<and> \<not> burdensRefusal dowry"
      "burdensRefusal penalty"
      "(\<forall> x. transfersProperty x \<longrightarrow> \<not> burdensRefusal x \<longrightarrow> compatibleWithFreedom x)"
      "(\<forall> x. burdensRefusal x \<longrightarrow> \<not> compatibleWithFreedom x)"
  shows "compatibleWithFreedom dowry \<and> \<not> compatibleWithFreedom penalty"
  using assms by blast

lemma a_future_promise_which_defers_to_divine_will_can_escape_the_charge_of_presumption:
  fixes promise :: "'e"
    and concernsFuture presumesLife defersToDivineWill :: "'e \<Rightarrow> bool"
  assumes "concernsFuture promise"
      "defersToDivineWill promise"
      "(\<forall> p. defersToDivineWill p \<longrightarrow> \<not> presumesLife p)"
  shows "\<not> ((\<forall> p. concernsFuture p \<longrightarrow> presumesLife p))"
  using assms by blast

lemma a_present_union_may_leave_a_future_operation_to_be_promised_without_leaving_the_union_itself_future:
  fixes couple :: "'e"
    and presentUnion futureOperation stillPromisesUnion :: "'e \<Rightarrow> bool"
  assumes "presentUnion couple"
      "futureOperation couple"
      "(\<forall> x. presentUnion x \<longrightarrow> \<not> stillPromisesUnion x)"
  shows "futureOperation couple \<and> \<not> stillPromisesUnion couple"
  using assms by blast

end
