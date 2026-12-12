theory Aquinas_BoundsOfFormAndBeing
  imports Aquinas_SecondaryAgents
begin

lemma under_the_material_reading_the_infinite_lacks_a_perfection_that_god_possesses:
  fixes god :: "'kind"
    and infinite material incomplete perfect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. infinite k \<longrightarrow> material k"
    "\<forall> k. material k \<longrightarrow> incomplete k"
    "perfect god"
    "\<forall> k. perfect k \<longrightarrow> \<not> incomplete k"
  shows "\<not> infinite god"
  using assms by auto

lemma an_exclusively_quantitative_sense_of_infinity_excludes_an_incorporeal_subject:
  fixes god :: "'kind"
    and infinite quantity body :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. infinite k \<longrightarrow> quantity k"
    "\<forall> k. quantity k \<longrightarrow> body k"
    "\<not> body god"
  shows "\<not> infinite god"
  using assms by auto

lemma the_transfer_from_exclusion_in_place_to_exclusion_in_substance_needs_an_analogy:
  fixes god stone wood :: "'kind"
    and substanceBounded :: "'kind \<Rightarrow> bool"
  assumes "god \<noteq> stone"
    "god \<noteq> wood"
    "\<forall> x y. x \<noteq> y \<longrightarrow> substanceBounded x"
  shows "substanceBounded god \<and> (\<exists> y. god \<noteq> y)"
  using assms by auto

lemma the_damascene_testimony_unites_eternity_and_uncircumscribed_being_in_one_subject:
  fixes god :: "'kind"
    and infinite eternal circumscribed :: "'kind \<Rightarrow> bool"
  assumes "infinite god \<and> eternal god \<and> \<not> circumscribed god"
  shows "\<exists> k. eternal k \<and> \<not> circumscribed k \<and> infinite k"
  using assms by auto

lemma matter_and_form_can_be_limited_by_reception_in_opposite_respects:
  fixes matter form :: "'kind"
    and indefinite lacksAct :: "'kind \<Rightarrow> bool"
  assumes "indefinite matter \<and> lacksAct matter"
    "indefinite form \<and> \<not> lacksAct form"
  shows "(\<exists> k. indefinite k \<and> lacksAct k) \<and> \<not> (\<forall> k. indefinite k \<longrightarrow> lacksAct k)"
  using assms by auto

lemma a_quantitative_termination_by_figure_does_not_supply_a_limit_to_unreceived_existence:
  fixes god :: "'kind"
    and quantitativeIndefinite susceptibleToFigure quantity :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. quantitativeIndefinite k \<longrightarrow> susceptibleToFigure k"
    "\<forall> k. susceptibleToFigure k \<longrightarrow> quantity k"
    "\<not> quantity god"
  shows "\<not> quantitativeIndefinite god"
  using assms by auto

lemma unreceived_being_is_distinguishable_from_every_received_instance_without_a_further_recipient:
  fixes god other recipient :: "'kind"
    and receives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and limited :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. \<not> receives k god"
    "receives recipient other"
    "\<forall> k. limited k \<longrightarrow> (\<exists> r. receives r k)"
  shows "god \<noteq> other \<and> \<not> limited god"
  using subsisting_act_is_unbounded[where god=god and receives=receives and limited=limited] assms by blast

lemma the_objection_requires_one_effect_exhibiting_the_full_reach_of_the_power:
  fixes god :: "'kind"
    and unboundedEssence unboundedPower effect :: "'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "unboundedEssence god"
    "\<forall> k. unboundedEssence k \<longrightarrow> unboundedPower k"
    "\<forall> k. unboundedPower k \<longrightarrow> (\<exists> e. produces k e \<and> effect e)"
  shows "\<exists> e. produces god e \<and> effect e"
  using assms by auto

lemma apprehending_a_universal_entails_unlimited_essence_only_via_two_distinct_transfers:
  fixes intellect universal :: "'kind"
    and apprehends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and unboundedInstances infinitePower infiniteEssence :: "'kind \<Rightarrow> bool"
  assumes "apprehends intellect universal \<and> unboundedInstances universal"
    "\<forall> x y. apprehends x y \<longrightarrow> unboundedInstances y \<longrightarrow> infinitePower x"
    "\<forall> k. infinitePower k \<longrightarrow> infiniteEssence k"
  shows "infinitePower intellect \<and> infiniteEssence intellect"
  using assms by auto

lemma prime_matter_supplies_the_objectors_distinct_witness_if_its_potency_counts_as_absolute_infinity:
  fixes god prime :: "'kind"
    and indeterminate infinite :: "'kind \<Rightarrow> bool"
  assumes "prime \<noteq> god"
    "indeterminate prime"
    "\<forall> k. indeterminate k \<longrightarrow> infinite k"
  shows "\<exists> k. k \<noteq> god \<and> infinite k"
  using assms by auto

lemma a_universal_principle_of_other_beings_excludes_an_absolutely_infinite_creature_on_the_cited_criterion:
  fixes god :: "'kind"
    and comesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and infinite :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. k \<noteq> god \<longrightarrow> comesFrom k god"
    "\<forall> k. infinite k \<longrightarrow> (\<forall> source. \<not> comesFrom k source)"
  shows "\<forall> k. k \<noteq> god \<longrightarrow> \<not> infinite k"
  using assms by auto

lemma a_piece_of_wood_can_have_a_fixed_substantial_form_and_arbitrarily_many_possible_figures:
  fixes wood :: "'kind"
    and formed :: "'kind \<Rightarrow> bool"
    and possibleFigure :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "formed wood"
    "\<forall> n. possibleFigure wood n"
  shows "formed wood \<and> (\<forall> n. \<exists> k. n < k \<and> possibleFigure wood k)"
  proof -
    have continuing: "\<forall>n::nat. \<exists>k. n < k \<and> possibleFigure wood k"
    proof
      fix n::nat
      show "\<exists>k. n < k \<and> possibleFigure wood k" using assms(2) by (intro exI[of _ "Suc n"]) auto
    qed
    show ?thesis using assms continuing by blast
  qed

lemma producing_an_unproduced_act_of_being_is_contradictory_given_what_production_requires:
  fixes made receives infinite :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. made k \<longrightarrow> receives k"
    "\<forall> k. infinite k \<longrightarrow> \<not> receives k"
  shows "\<not> (\<exists> k. made k \<and> infinite k)"
  using assms by auto

lemma two_modes_of_immaterial_intellection_can_share_indefinite_reach:
  fixes angel human :: "'kind"
    and separate freeOfOrgan reachesUniversal :: "'kind \<Rightarrow> bool"
  assumes "separate angel"
    "freeOfOrgan human \<and> \<not> separate human"
    "\<forall> k. (separate k \<or> freeOfOrgan k) \<longrightarrow> reachesUniversal k"
  shows "reachesUniversal angel \<and> reachesUniversal human \<and> \<not> separate human"
  using assms by auto

lemma potency_restricted_to_natural_forms_excludes_an_unrestricted_scope_for_prime_matter:
  fixes outside :: "'kind"
    and natural possible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. possible k \<longrightarrow> natural k"
    "\<not> natural outside"
  shows "\<not> possible outside \<and> \<not> (\<forall> k. possible k)"
  using assms by auto

end
