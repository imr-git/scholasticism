theory One_Divine_Operation_Mission_And_The_Meaning_Of_From
  imports The_Ancestral_Condition_And_The_Tithe_Of_Levi
begin

lemma the_common_operation_would_preclude_the_special_attribution_only_if_attribution_always_meant_exclusive_agency:
  fixes works named :: "'p \<Rightarrow> bool"
    and father spirit :: "'p"
  assumes "works father \<and> works spirit"
    "named spirit \<longrightarrow> \<not> works father"
  shows "\<not> named spirit"
  using assms by blast

lemma naming_the_formation_to_the_spirit_and_the_assumption_to_the_son_preserves_the_fathers_agency:
  fixes father son spirit :: "'p"
    and effects :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and namesFormation assumesFlesh :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. effects p son"
    "\<forall> p q. effects p q \<longrightarrow> q = son"
    "father \<noteq> son"
    "namesFormation spirit"
    "\<not> namesFormation father"
    "assumesFlesh son"
  shows "(namesFormation spirit \<and> effects spirit son) \<and> (effects father son \<and> assumesFlesh son)"
proof -
  have prior: "(namesFormation spirit \<and> effects spirit son) \<and> (effects father son \<and> \<not> namesFormation father)"
    by (rule attribution_to_the_spirit_is_compatible_with_the_fathers_agency_in_the_same_union[where father=father and son=son and spirit=spirit and effectsUnion=effects and named=namesFormation, OF assms(1-5)])
  from prior assms(6) show ?thesis by blast
qed

lemma identifying_the_event_of_sending_and_conception_transfers_a_special_attribution_only_if_the_description_does_not_change_it:
  fixes sameEvent :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and fathers :: "'r \<Rightarrow> bool"
    and sending birth :: "'r"
  assumes "sameEvent sending birth"
    "fathers sending"
    "\<forall> a b. sameEvent a b \<longrightarrow> fathers a \<longrightarrow> fathers b"
  shows "fathers birth"
  using assms by blast

lemma the_same_event_can_be_referred_to_different_persons_as_mission_assumption_and_formation:
  fixes focus :: "'r \<Rightarrow> 'p"
    and sending forming :: "'r"
    and father spirit :: "'p"
  assumes "focus sending = father"
    "focus forming = spirit"
    "father \<noteq> spirit"
  shows "focus sending \<noteq> focus forming \<and> sending \<noteq> forming"
  using assms by auto

lemma wisdoms_building_her_house_would_exclude_the_spirit_only_if_building_by_the_son_were_exclusive:
  fixes builds :: "'p \<Rightarrow> bool"
    and son spirit :: "'p"
  assumes "builds son"
    "\<forall> p. builds p \<longrightarrow> p = son"
    "spirit \<noteq> son"
  shows "builds son \<and> \<not> builds spirit"
  using assms by blast

lemma the_two_readings_of_wisdoms_house_are_compatible_with_attributing_the_work_of_the_spirit_to_the_son:
  fixes sonBuilds spiritBuilds calledHouse :: "'h \<Rightarrow> bool"
    and church body :: "'h"
  assumes "calledHouse church \<and> sonBuilds church"
    "calledHouse body \<and> spiritBuilds body"
    "\<forall> h. spiritBuilds h \<longrightarrow> sonBuilds h"
  shows "(calledHouse church \<and> sonBuilds church) \<and> (calledHouse body \<and> sonBuilds body \<and> spiritBuilds body)"
  using assms by blast

lemma lukes_naming_of_the_spirit_supplies_the_person_to_whom_the_work_is_attributed:
  fixes namedInMessage :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "namedInMessage spirit"
  shows "\<exists> p. namedInMessage p"
  using assms by blast

lemma grace_at_the_first_instant_of_personal_union_excludes_merit_accrued_before_the_union:
  fixes alive united earns :: "'t \<Rightarrow> bool"
    and beginning :: "'t"
  assumes "\<forall> t. alive t \<longrightarrow> united t"
    "\<forall> t. earns t \<longrightarrow> alive t \<and> \<not> united t"
    "alive beginning"
  shows "united beginning \<and> \<not> (\<exists> t. earns t)"
proof -
  have noPrior: "\<not> (\<exists>t. earns t)" by (rule the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union[where humanExists=alive and united=united and earnsUnion=earns, OF assms(1,2)])
  from noPrior assms(1,3) show ?thesis by blast
qed

lemma restricting_de_to_material_source_would_exclude_the_formula_about_the_holy_spirit:
  fixes formula suppliesSubstance :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "\<not> suppliesSubstance spirit"
    "\<forall> p. formula p \<longrightarrow> suppliesSubstance p"
  shows "\<not> formula spirit"
  using assms by blast

lemma the_bodys_efficient_source_and_the_sons_consubstantiality_can_support_distinct_uses_of_from:
  fixes spirit body son :: "'e"
    and forms sameSubstance :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "forms spirit body"
    "sameSubstance son spirit"
    "\<not> sameSubstance body spirit"
  shows "((\<exists> x. forms spirit x) \<and> sameSubstance son spirit) \<and> \<not> sameSubstance body spirit"
proof -
  have prior: "(\<exists>x. forms spirit x) \<and> sameSubstance son spirit" by (rule efficiency_and_consubstantiality_can_be_predicated_in_distinct_respects[where spirit=spirit and body=body and son=son and efficientlyForms=forms and consubstantialWith=sameSubstance, OF assms(1,2)])
  from prior assms(3) show ?thesis by blast
qed

lemma the_denial_of_material_seed_excludes_a_formative_principle_only_if_every_formative_principle_is_material_seed:
  fixes activeSource materialSeed :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "\<not> materialSeed spirit"
    "\<forall> p. activeSource p \<longrightarrow> materialSeed p"
  shows "\<not> activeSource spirit"
  using assms by blast

lemma the_analogy_of_seed_can_concern_active_power_while_the_denial_concerns_substance_that_changes:
  fixes forms byAnalogy material transmuted :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "forms spirit"
    "\<forall> p. forms p \<longrightarrow> byAnalogy p"
    "\<forall> p. material p \<longrightarrow> transmuted p"
    "\<not> transmuted spirit"
  shows "byAnalogy spirit \<and> \<not> material spirit"
  using assms by blast

lemma the_objection_from_mixture_needs_both_sources_to_be_material_constituents:
  fixes material :: "'p \<Rightarrow> bool"
    and mixed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mary spirit :: "'p"
  assumes "material mary"
    "material spirit"
    "\<forall> a b. material a \<longrightarrow> material b \<longrightarrow> mixed a b"
  shows "mixed mary spirit"
  using assms by blast

lemma conceived_of_mary_and_of_the_spirit_does_not_entail_a_mixture_of_material_constituents:
  fixes material efficient :: "'p \<Rightarrow> bool"
    and mixed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mary spirit :: "'p"
  assumes "material mary"
    "efficient spirit \<and> \<not> material spirit"
    "\<forall> a b. mixed a b \<longrightarrow> material a \<and> material b"
  shows "(material mary \<and> efficient spirit) \<and> \<not> mixed mary spirit"
  using assms by blast

lemma matthew_locates_the_maternal_and_spiritual_descriptions_in_one_reported_conception:
  fixes inMary ofSpirit :: "'e \<Rightarrow> bool"
    and conception :: "'e"
  assumes "inMary conception \<and> ofSpirit conception"
  shows "\<exists> e. inMary e \<and> ofSpirit e"
  using assms by blast

end
