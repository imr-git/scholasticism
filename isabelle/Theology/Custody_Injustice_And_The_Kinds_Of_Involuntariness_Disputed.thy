theory Custody_Injustice_And_The_Kinds_Of_Involuntariness_Disputed
  imports Creation_Stewardship_And_Common_Use_Disputed
begin

lemma the_appeal_to_isaiah_supposes_that_a_mitigating_circumstance_cannot_supply_a_specific_difference:
  fixes merelyMitigating definesKind :: "'f \<Rightarrow> bool"
    and feature :: "'f"
  assumes "merelyMitigating feature"
    "\<forall> f. merelyMitigating f \<longrightarrow> \<not> definesKind f"
  shows "\<not> definesKind feature"
  using assms by blast

lemma ambroses_comparison_gives_refusal_of_surplus_to_the_needy_a_comparable_moral_weight:
  fixes weight :: "'a \<Rightarrow> nat"
    and acquisition retention :: "'a"
  assumes "weight acquisition \<le> weight retention"
    "0 < weight acquisition"
  shows "0 < weight retention"
  using assms by arith

lemma title_of_the_depositor_supplies_the_objections_counterexample_to_an_undifferentiated_alienness:
  fixes holds title :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and depositor custodian :: "'p"
    and deposit :: "'g"
  assumes "title depositor deposit"
    "holds custodian deposit"
    "depositor \<noteq> custodian"
  shows "\<exists> p q g. p \<noteq> q \<and> title p g \<and> holds q g"
  using assms by blast

lemma isidores_etymological_gloss_is_an_authority_for_a_linguistic_association:
  fixes glosses associates :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and word gloss :: "'w"
  assumes "glosses word gloss"
    "\<forall> x y. glosses x y \<longrightarrow> associates x y"
  shows "associates word gloss"
  using assms by blast

lemma a_feature_can_be_incidental_to_one_kind_of_wrong_and_part_of_anothers_definition:
  fixes constituent :: "'k \<Rightarrow> 'f \<Rightarrow> bool"
    and one another :: "'k"
    and feature :: "'f"
  assumes "constituent one feature"
    "\<not> constituent another feature"
  shows "one \<noteq> another"
  using assms by metis

lemma unjust_retention_and_unjust_acquisition_deprive_the_creditor_of_the_same_due:
  fixes denies :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and harmful :: "'a \<Rightarrow> bool"
    and acquisition retention :: "'a"
    and owed :: "'g"
  assumes "denies acquisition owed"
    "denies retention owed"
    "\<forall> a. denies a owed \<longrightarrow> harmful a"
  shows "harmful acquisition \<and> harmful retention"
  using assms by blast

lemma a_depositors_ownership_and_a_custodians_charge_are_different_relations_to_the_same_good:
  fixes custodianOf ownerOf :: "'g \<Rightarrow> 'p"
    and depositor keeper :: "'p"
    and item :: "'g"
  assumes "ownerOf item = depositor"
    "custodianOf item = keeper"
    "depositor \<noteq> keeper"
  shows "ownerOf item \<noteq> custodianOf item"
  using assms by metis

lemma an_observation_about_other_kinds_of_wrongs_cannot_alone_classify_offenses_against_justice:
  fixes unaffectedByPublicity :: "'k \<Rightarrow> bool"
    and otherKind injustice :: "'k"
  assumes "unaffectedByPublicity otherKind"
    "\<not> unaffectedByPublicity injustice"
  shows "unaffectedByPublicity otherKind \<and> \<not> (\<forall> k. unaffectedByPublicity k)"
  using assms by blast

lemma a_shared_end_yields_a_shared_species_only_under_an_additional_classification_premise:
  fixes remote :: "'a \<Rightarrow> 'e"
    and species :: "'a \<Rightarrow> 'k"
    and one other :: "'a"
  assumes "remote one = remote other"
    "\<forall> a b. remote a = remote b \<longrightarrow> species a = species b"
  shows "species one = species other"
  using assms by blast

lemma an_observers_awareness_does_not_settle_whether_the_affected_person_has_consented:
  fixes informed consents :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and observer injured :: "'p"
    and event :: "'a"
  assumes "\<not> informed observer event"
    "\<not> consents injured event"
  shows "\<not> (\<forall> p a. \<not> informed p a \<longrightarrow> consents injured a)"
  using assms by blast

lemma aristotles_distinction_between_ignorance_and_compulsion_separates_the_two_moral_descriptions:
  fixes reasonForInvoluntary :: "'a \<Rightarrow> 'g"
    and theft robbery :: "'a"
    and ignorance compulsion :: "'g"
  assumes "reasonForInvoluntary theft = ignorance"
    "reasonForInvoluntary robbery = compulsion"
    "ignorance \<noteq> compulsion"
  shows "theft \<noteq> robbery"
  using assms by (rule ignorance_and_compulsion_are_different_grounds_of_involuntariness)

lemma where_involuntariness_specifies_the_injury_a_difference_in_its_ground_can_distinguish_moral_species:
  fixes ground :: "'a \<Rightarrow> 'g"
    and species :: "'a \<Rightarrow> 'k"
    and one other :: "'a"
  assumes "ground one \<noteq> ground other"
    "\<forall> a b. species a = species b \<longrightarrow> ground a = ground b"
  shows "species one \<noteq> species other"
  using assms by blast

lemma agreement_on_a_remote_end_leaves_the_proximate_ends_underdetermined:
  "\<exists>x y :: unit \<times> bool. fst x = fst y \<and> snd x \<noteq> snd y \<and> x \<noteq> y"
  by (rule exI[of _ "((), False)"], rule exI[of _ "((), True)"], simp)

lemma a_third_partys_ignorance_does_not_cancel_the_injury_suffered_by_the_person_affected:
  fixes aware consents :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and woman observer :: "'p"
    and event :: "'a"
  assumes "aware woman event"
    "\<not> consents woman event"
    "\<not> aware observer event"
  shows "aware woman event \<and> \<not> consents woman event \<and> woman \<noteq> observer"
  using assms by metis

end
