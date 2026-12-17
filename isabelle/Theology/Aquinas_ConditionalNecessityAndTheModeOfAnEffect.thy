theory Aquinas_ConditionalNecessityAndTheModeOfAnEffect
  imports Aquinas_ChangingEffectsAndAnUnchangingIntention
begin

lemma necessity_in_augustines_conditional_would_reach_each_salvation_absolutely_only_if_its_antecedent_were_also_necessary:
  fixes wills saved :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. wills w \<longrightarrow> saved w"
    "\<forall> w. wills w"
  shows "\<forall> w. saved w"
  using assms by auto

lemma taking_unopposed_willing_to_be_a_natural_cause_of_only_one_kind_would_force_uniform_necessity:
  fixes effect :: "'kind"
    and unopposed naturallyFixed absolutelyNecessary :: "'kind \<Rightarrow> bool"
  assumes "unopposed effect"
    "\<forall> x. unopposed x \<longrightarrow> naturallyFixed x"
    "\<forall> x. naturallyFixed x \<longrightarrow> absolutelyNecessary x"
  shows "absolutelyNecessary effect"
  using assms by auto

lemma necessity_from_an_antecedent_does_not_escape_the_antecedent_without_a_transfer_principle:
  fixes actual :: "'kind"
    and willed occurs :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. willed w \<longrightarrow> occurs w"
    "willed actual"
    "willed actual \<longrightarrow> (\<forall> w. willed w)"
  shows "occurs actual \<and> (\<forall> w. occurs w)"
  using assms by auto

lemma one_good_open_to_deliberative_choice_refutes_universal_necessity_of_all_willed_goods:
  fixes actual alternative :: "'kind"
    and goodOccurs willed :: "'kind \<Rightarrow> bool"
  assumes "goodOccurs actual \<and> \<not> goodOccurs alternative"
    "\<forall> w. goodOccurs w \<longrightarrow> willed w"
  shows "willed actual \<and> \<not> (\<forall> w. goodOccurs w)"
  using assms by auto

lemma the_instrumental_failure_of_a_plant_explains_a_particular_disappointment_but_cannot_frustrate_an_universal_cause:
  fixes withering :: "'kind"
    and frustratesSun withinOrder frustratesUniversal :: "'kind \<Rightarrow> bool"
  assumes "frustratesSun withering"
    "withinOrder withering"
    "\<forall> x. withinOrder x \<longrightarrow> \<not> frustratesUniversal x"
  shows "frustratesSun withering \<and> \<not> (\<forall> x. frustratesSun x \<longrightarrow> frustratesUniversal x)"
  using assms by auto

lemma if_the_mode_were_fixed_only_outside_the_divine_intention_it_would_not_belong_to_the_willed_order_of_the_universe:
  fixes modeOrder :: "'kind"
    and includedInIntention whollyIncidental :: "'kind \<Rightarrow> bool"
  assumes "includedInIntention modeOrder"
    "\<forall> x. whollyIncidental x \<longrightarrow> \<not> includedInIntention x"
  shows "\<not> whollyIncidental modeOrder"
  using assms by auto

lemma intending_a_contingent_effect_includes_the_appointment_of_a_cause_which_can_fail:
  fixes effect :: "'person"
    and intendedContingently occursContingently :: "'person \<Rightarrow> bool"
    and appoints :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and contingentCause :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. intendedContingently x \<longrightarrow> (\<exists> c. appoints c x \<and> contingentCause c)"
    "\<forall> c x. appoints c x \<longrightarrow> contingentCause c \<longrightarrow> occursContingently x"
    "intendedContingently effect"
  shows "\<exists> c. appoints c effect \<and> occursContingently effect"
  using contingency_of_the_mode_willed[where intendedContingently=intendedContingently and appoints=appoints and contingentCause=contingentCause and occursContingently=occursContingently, OF assms(1,2)] assms(3) by blast

lemma a_valid_conditional_and_an_actual_instance_do_not_make_its_consequent_unconditional:
  fixes actual alternative :: "nat"
  assumes "actual = 0"
    "alternative = 1"
  shows "(\<forall> w :: nat. w = actual \<longrightarrow> w = 0) \<and> actual = 0 \<and> \<not> (\<forall> w :: nat. w = 0) \<and> alternative \<noteq> 0"
  using assms by auto

lemma efficacy_concerning_both_event_and_mode_delivers_the_intended_contingent_mode:
  fixes effect :: "'kind"
    and intendedContingently occurs contingent absolutelyNecessary :: "'kind \<Rightarrow> bool"
  assumes "intendedContingently effect"
    "\<forall> x. intendedContingently x \<longrightarrow> occurs x \<and> contingent x"
    "\<forall> x. contingent x \<longrightarrow> \<not> absolutelyNecessary x"
  shows "occurs effect \<and> \<not> absolutelyNecessary effect"
  using assms by auto

lemma dependence_of_later_on_prior_does_not_make_the_effect_necessary_in_every_order:
  fixes alternative :: "'kind"
    and willed occurs :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. willed w \<longrightarrow> occurs w"
    "\<not> occurs alternative"
  shows "\<not> (\<forall> w. occurs w) \<and> \<not> willed alternative"
  using assms by auto

end
