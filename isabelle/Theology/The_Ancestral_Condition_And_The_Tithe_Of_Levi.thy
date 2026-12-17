theory The_Ancestral_Condition_And_The_Tithe_Of_Levi
  imports Matter_In_Potency_Ancestral_Origin_And_Inherited_Condition
begin

lemma the_purity_of_what_wisdom_assumes_does_not_date_its_condition_in_every_ancestor_without_a_continuity_premise:
  fixes pure :: "'t \<Rightarrow> bool"
    and assumption ancestor :: "'t"
  assumes "pure assumption"
    "pure assumption \<longrightarrow> pure ancestor"
  shows "pure ancestor"
  using assms by blast

lemma cleansing_before_assumption_permits_a_real_ancestral_defect_without_an_impurity_in_the_flesh_assumed:
  fixes underFault cleansed :: "'t \<Rightarrow> bool"
    and ancestral assumed :: "'t"
  assumes "underFault ancestral"
    "cleansed assumed"
    "\<forall> t. cleansed t \<longrightarrow> \<not> underFault t"
  shows "(underFault ancestral \<and> \<not> underFault assumed) \<and> ancestral \<noteq> assumed"
  using assms by auto

lemma calling_the_assumed_nature_first_fruits_suggests_uninterrupted_purity_only_if_resemblance_guarantees_continuity:
  fixes resemblesOriginal pureThroughout :: "'f \<Rightarrow> bool"
    and flesh :: "'f"
  assumes "resemblesOriginal flesh"
    "\<forall> f. resemblesOriginal f \<longrightarrow> pureThroughout f"
  shows "pureThroughout flesh"
  using assms by blast

lemma agreement_in_purity_at_two_stages_does_not_force_purity_at_all_intermediate_stages:
  fixes pure :: "'t \<Rightarrow> bool"
    and original middle assumed :: "'t"
  assumes "pure original \<and> pure assumed"
    "\<not> pure middle"
  shows "(pure original \<and> pure assumed) \<and> \<not> (\<forall> t. pure t)"
  using assms by blast

lemma the_claim_that_the_wound_and_its_remedy_were_present_together_needs_actual_remedy_before_it_entails_past_immunity:
  fixes inAncestry actualRemedy immune :: "'p \<Rightarrow> bool"
    and remedy :: "'p"
  assumes "inAncestry remedy"
    "\<forall> p. inAncestry p \<longrightarrow> actualRemedy p"
    "\<forall> p. actualRemedy p \<longrightarrow> immune p"
  shows "immune remedy"
  using assms by blast

lemma the_prior_wound_and_an_origin_from_which_its_remedy_will_arise_can_coexist_before_the_remedy_is_actual:
  fixes wound originOfRemedy actualRemedy :: "'t \<Rightarrow> bool"
    and beforeChrist :: "'t"
  assumes "wound beforeChrist"
    "originOfRemedy beforeChrist"
    "\<not> actualRemedy beforeChrist"
  shows "(wound beforeChrist \<and> originOfRemedy beforeChrist) \<and> \<not> (\<forall> t. originOfRemedy t \<longrightarrow> actualRemedy t)"
  using assms by blast

lemma a_condition_predicated_of_the_ancestral_line_as_a_whole_reaches_the_origin_from_mary_in_that_ancestral_respect:
  fixes belongsToMaternalLine liableInAncestor :: "'p \<Rightarrow> bool"
    and origin :: "'p"
  assumes "belongsToMaternalLine origin"
    "\<forall> p. belongsToMaternalLine p \<longrightarrow> liableInAncestor p"
  shows "liableInAncestor origin"
  using assms by blast

lemma the_analogy_with_levis_tithe_would_include_christ_only_if_material_lineage_alone_sufficed:
  fixes line tithed :: "'p \<Rightarrow> bool"
    and levi christ :: "'p"
  assumes "line levi \<and> line christ"
    "\<forall> p. line p \<longrightarrow> tithed p"
  shows "tithed levi \<and> tithed christ"
  using assms by blast

lemma the_argument_from_marys_tithe_depends_on_a_rule_that_passes_every_priestly_attribution_from_the_mother_to_the_child:
  fixes receives :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and tithed :: "'p \<Rightarrow> bool"
    and child mary :: "'p"
  assumes "receives child mary"
    "tithed mary"
    "\<forall> c m. receives c m \<longrightarrow> tithed m \<longrightarrow> tithed c"
  shows "tithed child"
  using assms by blast

lemma the_mothers_ancestral_attribution_can_differ_from_the_childs_attribution_under_the_same_typological_rule:
  fixes christ mary :: "'p"
    and lineage seminal tithed :: "'p \<Rightarrow> bool"
  assumes "lineage christ"
    "\<not> seminal christ"
    "\<forall> p. tithed p \<longrightarrow> seminal p"
    "lineage mary \<and> seminal mary"
    "\<forall> p. lineage p \<longrightarrow> seminal p \<longrightarrow> tithed p"
  shows "(tithed mary \<and> lineage christ) \<and> \<not> tithed christ"
proof -
  have child: "lineage christ \<and> \<not> tithed christ" by (rule bodily_descent_alone_does_not_make_christ_a_tithe_payer_in_abraham[where christ=christ and bodilyDescent=lineage and seminalDescent=seminal and tithedInAncestor=tithed, OF assms(1-3)])
  from child assms(4,5) show ?thesis by blast
qed

lemma an_ancestral_need_for_healing_entails_tithing_of_christ_only_if_that_need_is_transferred_to_his_own_flesh_as_assumed:
  fixes ancestralNeed personalNeed tithed :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "ancestralNeed christ"
    "\<forall> p. ancestralNeed p \<longrightarrow> personalNeed p"
    "\<forall> p. personalNeed p \<longrightarrow> tithed p"
  shows "tithed christ"
  using assms by blast

lemma the_tithed_ancestor_and_the_flesh_as_actually_christs_do_not_bear_the_same_condition:
  fixes dependent cleansed :: "'t \<Rightarrow> bool"
    and ancestral assumed :: "'t"
  assumes "dependent ancestral"
    "cleansed assumed"
    "\<forall> t. cleansed t \<longrightarrow> \<not> dependent t"
  shows "(dependent ancestral \<and> \<not> dependent assumed) \<and> ancestral \<noteq> assumed"
  by (rule cleansing_before_assumption_permits_a_real_ancestral_defect_without_an_impurity_in_the_flesh_assumed[where underFault=dependent and cleansed=cleansed and ancestral=ancestral and assumed=assumed, OF assms])

lemma a_fathers_payment_to_a_priest_does_not_alone_fix_the_rank_of_a_son_in_a_different_office:
  fixes pays higherThanRecipient :: "'p \<Rightarrow> bool"
    and father son :: "'p"
  assumes "pays father \<and> \<not> higherThanRecipient father"
    "higherThanRecipient son"
  shows "(pays father \<and> higherThanRecipient son) \<and> \<not> (higherThanRecipient son \<longrightarrow> higherThanRecipient father)"
  using assms by blast

lemma the_inference_from_an_ancestors_payment_depends_on_an_office_descending_with_the_flesh:
  fixes hereditary grantedByGrace inheritsRank :: "'p \<Rightarrow> bool"
    and levi christ :: "'p"
  assumes "hereditary levi"
    "\<forall> p. hereditary p \<longrightarrow> inheritsRank p"
    "grantedByGrace christ \<and> \<not> inheritsRank christ"
  shows "(inheritsRank levi \<and> grantedByGrace christ) \<and> \<not> (\<forall> p. grantedByGrace p \<longrightarrow> inheritsRank p)"
  using assms by blast

lemma augustines_wound_and_medicine_distinction_rules_out_the_ancestral_tithe_for_the_one_who_supplies_the_remedy:
  fixes medicine wounded tithed :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "medicine christ"
    "\<forall> p. medicine p \<longrightarrow> \<not> wounded p"
    "\<forall> p. tithed p \<longrightarrow> wounded p"
  shows "medicine christ \<and> \<not> tithed christ"
  using assms by blast

lemma the_levitical_tithe_and_the_priesthood_of_melchizedek_require_more_than_christs_descent_from_abraham:
  fixes levi christ :: "'p"
    and lineage seminal tithed subordinate :: "'p \<Rightarrow> bool"
  assumes "lineage levi \<and> lineage christ"
    "seminal levi"
    "\<not> seminal christ"
    "\<forall> p. tithed p \<longrightarrow> seminal p"
    "\<forall> p. lineage p \<longrightarrow> seminal p \<longrightarrow> tithed p"
    "\<forall> p. tithed p \<longrightarrow> subordinate p"
  shows "(subordinate levi \<and> \<not> tithed christ) \<and> \<not> (\<forall> p. lineage p \<longrightarrow> tithed p)"
proof -
  have prior: "(tithed levi \<and> \<not> tithed christ) \<and> \<not> (\<forall>p. lineage p \<longrightarrow> tithed p)" by (rule levi_and_christ_share_lineage_without_sharing_the_levitical_tithe[where levi=levi and christ=christ and lineage=lineage and seminal=seminal and tithed=tithed, OF assms(1-5)])
  from prior assms(6) show ?thesis by blast
qed

end
