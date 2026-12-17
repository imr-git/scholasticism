theory Undivided_Pardon_And_Partial_Amendment
  imports Moral_Sin_Gravity Moral_Justification Lombard_Repentance_And_Undivided_Conversion_Arguments The_Power_To_Pardon_And_The_Change_Of_Will
begin

lemma the_partly_watered_city_would_exemplify_partial_pardon_if_abandoning_an_act_were_its_pardon:
  fixes abandoned retained :: "'f"
    and stopped stillPractises pardoned :: "'f \<Rightarrow> bool"
  assumes "stopped abandoned"
    "stillPractises retained"
    "\<forall> f. stopped f \<longrightarrow> pardoned f"
    "\<forall> f. stillPractises f \<longrightarrow> \<not> pardoned f"
  shows "(pardoned abandoned \<and> \<not> pardoned retained) \<and> abandoned \<noteq> retained"
  using assms by blast

lemma cessation_under_divine_help_can_be_real_while_pardon_is_absent_in_the_case_of_the_partly_watered_city:
  fixes abandoned retained :: "'f"
    and formerlyPractised stillPractises pardoned aided :: "'f \<Rightarrow> bool"
    and wholeConversion :: "bool"
  assumes "formerlyPractised abandoned"
    "\<not> stillPractises abandoned"
    "stillPractises retained"
    "wholeConversion \<longrightarrow> \<not> stillPractises retained"
    "\<forall> f. pardoned f \<longrightarrow> wholeConversion"
    "\<forall> f. formerlyPractised f \<longrightarrow> \<not> stillPractises f \<longrightarrow> aided f"
  shows "(aided abandoned \<and> \<not> pardoned abandoned) \<and> abandoned \<noteq> retained"
proof -
  have h: "(formerlyPractised abandoned \<and> \<not> stillPractises abandoned \<and> \<not> pardoned abandoned) \<and> abandoned \<noteq> retained" by (rule the_partly_watered_city_can_represent_abandonment_of_one_act_without_pardon_of_every_offense[where abandoned=abandoned and retained=retained and formerlyPractised=formerlyPractised and stillPractises=stillPractises and pardoned=pardoned and wholeConversion=wholeConversion, OF assms(1-5)])
  from h assms(6) show ?thesis by blast
qed

lemma ambroses_statement_about_relief_would_supply_a_counterexample_if_absent_faith_meant_unbelief_and_relief_signified_pardon:
  fixes person :: "'p"
    and lacksFides relieved unbelieving pardoned :: "'p \<Rightarrow> bool"
  assumes "lacksFides person \<and> relieved person"
    "\<forall> p. lacksFides p \<longrightarrow> unbelieving p"
    "\<forall> p. relieved p \<longrightarrow> pardoned p"
  shows "\<exists> p. unbelieving p \<and> pardoned p"
  using assms by blast

lemma the_sufferer_who_lacks_awareness_of_a_fault_can_retain_faith_in_christ_and_receive_relief:
  fixes sufferer :: "'p"
    and faith aware bearsPatiently acceptsAsPossible relieving :: "'p \<Rightarrow> bool"
  assumes "faith sufferer"
    "\<not> aware sufferer"
    "bearsPatiently sufferer"
    "acceptsAsPossible sufferer"
    "\<forall> p. bearsPatiently p \<longrightarrow> acceptsAsPossible p \<longrightarrow> relieving p"
  shows "(faith sufferer \<and> \<not> aware sufferer \<and> relieving sufferer) \<and> \<not> (\<forall> p. relieving p \<longrightarrow> aware p)"
  by (rule humble_acceptance_of_a_penalty_for_an_unrecognized_fault_does_not_require_unbelief_or_conscious_knowledge_of_that_fault[where sufferer=sufferer and faith=faith and aware=aware and bearsPatiently=bearsPatiently and acceptsAsPossible=acceptsAsPossible and relieving=relieving, OF assms(1-5)])

lemma incompatible_temporal_objects_show_how_one_vice_can_be_present_without_exercising_its_opposite:
  fixes a :: "'a"
    and pursues hoards squanders :: "'a \<Rightarrow> bool"
  assumes "pursues a \<and> hoards a"
    "\<forall> x. hoards x \<longrightarrow> \<not> squanders x"
  shows "\<not> (\<forall> x. pursues x \<longrightarrow> squanders x) \<and> \<not> squanders a"
proof -
  have h: "\<not> (\<forall>x. pursues x \<longrightarrow> squanders x)" by (rule two_vices_can_tend_to_incompatible_objects[where a=a and pursues=pursues and hoards=hoards and squanders=squanders, OF assms(1,2)])
  from h assms show ?thesis by blast
qed

lemma distinct_created_objects_can_share_the_same_aversion_which_must_be_removed_in_reconciliation:
  fixes first second :: "'f"
    and objectOf :: "'f \<Rightarrow> 'g"
    and mortal averted offensive :: "'f \<Rightarrow> bool"
  assumes "objectOf first \<noteq> objectOf second"
    "mortal first \<and> mortal second"
    "\<forall> f. mortal f \<longrightarrow> averted f"
    "\<forall> f. averted f \<longrightarrow> offensive f"
  shows "first \<noteq> second \<and> (offensive first \<and> offensive second)"
  using assms by blast

lemma separately_forgivable_money_debts_would_be_a_counterexample_under_a_transfer_of_all_debt_relations:
  fixes one other :: "'d"
    and cancelled pardoned :: "'d \<Rightarrow> bool"
  assumes "cancelled one \<and> \<not> cancelled other"
    "\<forall> d. pardoned d \<longleftrightarrow> cancelled d"
  shows "(pardoned one \<and> \<not> pardoned other) \<and> one \<noteq> other"
  using assms by blast

lemma an_unpaid_monetary_debt_can_coexist_with_the_friendship_which_a_deliberately_retained_offense_opposes:
  fixes coin fault :: "'d"
    and outstanding :: "'d \<Rightarrow> bool"
    and friends :: "bool"
  assumes "outstanding coin"
    "friends"
    "outstanding fault \<longrightarrow> \<not> friends"
  shows "(friends \<and> outstanding coin \<and> \<not> outstanding fault) \<and> coin \<noteq> fault"
  using assms by blast

lemma the_same_person_can_be_loved_as_a_nature_and_disapproved_for_a_fault_without_a_contradiction_in_respect:
  fixes nature fault :: "'r"
    and approved :: "'r \<Rightarrow> bool"
  assumes "approved nature"
    "\<not> approved fault"
  shows "nature \<noteq> fault \<and> (\<exists> r. approved r) \<and> (\<exists> r. \<not> approved r)"
  using assms by blast

lemma the_love_preserving_nature_has_a_wider_scope_than_the_grace_ordering_its_recipient_to_eternal_life:
  fixes person :: "'p"
    and lovedByNature inGrace orderedToLife graveImpediment :: "'p \<Rightarrow> bool"
  assumes "lovedByNature person"
    "graveImpediment person"
    "\<forall> p. inGrace p \<longrightarrow> orderedToLife p"
    "\<forall> p. graveImpediment p \<longrightarrow> \<not> orderedToLife p"
  shows "(lovedByNature person \<and> \<not> inGrace person) \<and> \<not> (\<forall> p. lovedByNature p \<longrightarrow> inGrace p)"
  using assms by blast

lemma the_joint_healing_of_the_deaf_and_mute_precludes_claiming_the_figured_integral_repentance_while_reserving_an_offense:
  fixes reserved :: "'f"
    and renounced :: "'f \<Rightarrow> bool"
    and wholeHealing integralPenance :: "bool"
  assumes "integralPenance \<longrightarrow> wholeHealing"
    "wholeHealing \<longrightarrow> (\<forall> f. renounced f)"
    "\<not> renounced reserved"
  shows "\<not> wholeHealing \<and> \<not> integralPenance"
  by (rule complete_deliverance_in_the_healing_examples_supplies_the_figure_for_integral_repentance[where reserved=reserved and renounced=renounced and wholeHealing=wholeHealing and integralPenance=integralPenance, OF assms(1-3)])

lemma pardon_for_one_offense_restores_a_gift_incompatible_with_any_remaining_grave_aversion_in_the_same_person:
  fixes person :: "'p"
    and forgiven reconciled restoredGift inGrace :: "'p \<Rightarrow> bool"
    and remainsGrave :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "forgiven person"
    "\<forall> p. forgiven p \<longrightarrow> reconciled p"
    "\<forall> p. reconciled p \<longrightarrow> restoredGift p"
    "\<forall> p. restoredGift p \<longrightarrow> inGrace p"
    "\<forall> p f. remainsGrave p f \<longrightarrow> \<not> inGrace p"
  shows "inGrace person \<and> (\<forall> f. \<not> remainsGrave person f)"
proof -
  have g: "inGrace person" by (rule remission_of_guilt_requires_the_effect_of_renewed_favor[where a=person and forgiven=forgiven and reconciled=reconciled and restoredGift=restoredGift and infusion=inGrace, OF assms(1-4)])
  from g assms(5) show ?thesis by blast
qed

end
