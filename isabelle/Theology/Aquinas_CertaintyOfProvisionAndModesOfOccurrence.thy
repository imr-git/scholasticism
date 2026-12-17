theory Aquinas_CertaintyOfProvisionAndModesOfOccurrence
  imports Aquinas_ImmediateDesignAndTheWorkOfMinisters
begin

lemma a_fixed_prior_cause_entails_unqualified_necessity_only_if_the_same_prior_condition_holds_in_every_case:
  fixes provided happens :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. provided w \<longrightarrow> happens w"
    "\<forall> w. provided w"
  shows "\<forall> w. happens w"
  using necessity_in_augustines_conditional_would_reach_each_salvation_absolutely_only_if_its_antecedent_were_also_necessary[where wills=provided and saved=happens, OF assms] .

lemma highest_power_would_impose_necessity_if_success_of_every_plan_required_that_its_object_could_not_be_otherwise:
  fixes planned secure necessary :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. planned x \<longrightarrow> secure x"
    "\<forall> x. secure x \<longrightarrow> necessary x"
  shows "\<forall> x. planned x \<longrightarrow> necessary x"
  using assms by auto

lemma boethiuss_indissoluble_connection_of_causes_excludes_contingency_only_if_stability_of_order_transfers_to_each_effect:
  fixes event chain :: "'kind"
    and belongs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and stable necessary :: "'kind \<Rightarrow> bool"
  assumes "belongs event chain"
    "stable chain"
    "\<forall> e c. belongs e c \<longrightarrow> stable c \<longrightarrow> necessary e"
  shows "necessary event"
  using assms by auto

lemma preserving_a_naturally_contingent_mode_supplies_a_counterexample_to_necessitating_everything:
  fixes event :: "'kind"
    and naturallyContingent provided remainsContingent necessary :: "'kind \<Rightarrow> bool"
  assumes "naturallyContingent event"
    "provided event"
    "\<forall> x. provided x \<longrightarrow> naturallyContingent x \<longrightarrow> remainsContingent x"
    "\<forall> x. remainsContingent x \<longrightarrow> \<not> necessary x"
  shows "\<not> (\<forall> x. provided x \<longrightarrow> necessary x)"
  using assms by auto

lemma different_assigned_causes_realize_both_modes_in_an_order_intended_to_include_both:
  fixes firmEvent openEvent :: "'person"
    and intendedFirm intendedOpen happensFirm happensOpen :: "'person \<Rightarrow> bool"
    and assigned :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and firm openCause :: "'kind \<Rightarrow> bool"
  assumes "intendedFirm firmEvent \<and> intendedOpen openEvent"
    "\<forall> x. intendedFirm x \<longrightarrow> (\<exists> c. assigned c x \<and> firm c)"
    "\<forall> x. intendedOpen x \<longrightarrow> (\<exists> c. assigned c x \<and> openCause c)"
    "\<forall> c x. assigned c x \<longrightarrow> (firm c \<longrightarrow> happensFirm x) \<and> (openCause c \<longrightarrow> happensOpen x)"
  shows "(\<exists> x. happensFirm x) \<and> (\<exists> x. happensOpen x)"
  using providence_orders_different_modes_of_event[where plannedNec=intendedFirm and plannedCont=intendedOpen and occursNec=happensFirm and occursCont=happensOpen and assigned=assigned and necessary=firm and contingent=openCause, OF assms(2-4)] assms(1) by blast

lemma an_infallibly_realized_order_can_include_an_event_willed_to_happen_contingently:
  fixes event :: "'kind"
    and providedContingently occurs contingent necessary :: "'kind \<Rightarrow> bool"
  assumes "providedContingently event"
    "\<forall> x. providedContingently x \<longrightarrow> occurs x \<and> contingent x"
    "\<forall> x. contingent x \<longrightarrow> \<not> necessary x"
  shows "occurs event \<and> \<not> (\<forall> x. providedContingently x \<longrightarrow> necessary x)"
  using efficacy_concerning_both_event_and_mode_delivers_the_intended_contingent_mode[where effect=event and intendedContingently=providedContingently and occurs=occurs and contingent=contingent and absolutelyNecessary=necessary, OF assms] assms(1) by blast

lemma stability_of_the_correspondence_between_planned_and_actual_modes_is_compatible_with_two_different_actual_modes:
  fixes one other :: "'person"
    and assigned actual :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> e. actual e = assigned e"
    "assigned one \<noteq> assigned other"
  shows "actual one \<noteq> actual other \<and> \<not> (\<forall> e. actual e = actual one)"
  proof -
  have d: "actual one \<noteq> actual other" using assms(1)[rule_format,of one] assms(1)[rule_format,of other] assms(2) by simp
  have n: "\<not> (\<forall> e. actual e = actual one)"
  proof
    assume h: "\<forall> e. actual e = actual one"
    show False using h[THEN spec, of other] d by simp
  qed
  show ?thesis using d n by blast
qed

lemma a_universal_provider_can_order_the_mode_of_an_effect_when_a_particular_provider_controls_only_the_effect_in_a_limited_domain:
  fixes proximateMode :: "'kind"
    and belongsToBeing inUniversalPlan inLocalPlan controlsConditions :: "'kind \<Rightarrow> bool"
  assumes "belongsToBeing proximateMode"
    "\<forall> m. belongsToBeing m \<longrightarrow> inUniversalPlan m"
    "\<forall> m. inLocalPlan m \<longrightarrow> controlsConditions m"
    "\<not> controlsConditions proximateMode"
  shows "inUniversalPlan proximateMode \<and> \<not> inLocalPlan proximateMode"
  using assms by auto

end
