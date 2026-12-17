theory Natural_Filiation_Adoption_And_The_Preparation_Of_Matter
  imports One_Divine_Operation_Mission_And_The_Meaning_Of_From
begin

lemma parallel_language_for_maternal_matter_and_formative_agency_does_not_supply_the_missing_condition_for_paternity:
  fixes active father :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "active spirit"
    "\<forall> p. active p \<longrightarrow> father p"
  shows "father spirit"
  using assms by blast

lemma the_role_of_an_active_principle_does_not_yield_the_parental_relation_without_generation_in_likeness:
  fixes forms likeness properParent :: "'p \<Rightarrow> bool"
    and spirit mary :: "'p"
  assumes "forms spirit"
    "\<not> likeness spirit"
    "\<forall> p. properParent p \<longrightarrow> likeness p"
    "properParent mary"
  shows "(properParent mary \<and> forms spirit) \<and> \<not> properParent spirit"
  using assms by blast

lemma transferring_adoptive_filiation_from_sanctified_believers_to_christ_requires_the_same_kind_of_formation_and_sonship:
  fixes formed adopted :: "'p \<Rightarrow> bool"
    and saint christ :: "'p"
  assumes "formed saint \<and> adopted saint"
    "formed christ"
    "\<forall> a b. formed a \<longrightarrow> adopted a \<longrightarrow> formed b \<longrightarrow> adopted b"
  shows "adopted christ"
  using assms by blast

lemma a_title_by_grace_applied_to_the_saints_does_not_replace_the_natural_filiation_already_ascribed_to_christ:
  fixes formedBySpirit naturalSon describedAsAdopted :: "'p \<Rightarrow> bool"
    and believer christ :: "'p"
  assumes "formedBySpirit believer \<and> describedAsAdopted believer"
    "formedBySpirit christ \<and> naturalSon christ"
    "\<forall> p. naturalSon p \<longrightarrow> \<not> describedAsAdopted p"
  shows "(describedAsAdopted believer \<and> naturalSon christ) \<and> \<not> (\<forall> p. formedBySpirit p \<longrightarrow> describedAsAdopted p)"
  using assms by blast

lemma calling_god_father_as_creator_does_not_yield_the_same_title_for_christ_without_a_uniform_rule_for_all_created_effects:
  fixes makesFor fatherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and spirit child people :: "'p"
  assumes "makesFor spirit people \<and> fatherOf spirit people"
    "makesFor spirit child"
    "\<forall> a x y. makesFor a x \<longrightarrow> fatherOf a x \<longrightarrow> makesFor a y \<longrightarrow> fatherOf a y"
  shows "fatherOf spirit child"
  using assms by blast

lemma born_of_the_spirit_and_born_of_mary_do_not_here_imply_the_same_parental_relation:
  fixes source actualParent :: "'p \<Rightarrow> bool"
    and mary spirit :: "'p"
  assumes "source mary \<and> actualParent mary"
    "source spirit \<and> \<not> actualParent spirit"
  shows "(source mary \<and> actualParent mary) \<and> \<not> (\<forall> p. source p \<longrightarrow> actualParent p)"
  using assms by blast

lemma augustines_cases_of_baptism_and_adoption_separate_born_of_from_called_a_child_before_the_account_of_proper_filiation:
  fixes baptized water adopted adopter hair human :: "'p"
    and bornFrom childOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "bornFrom baptized water"
    "\<not> childOf baptized water"
    "childOf adopted adopter"
    "\<not> bornFrom adopted adopter"
    "bornFrom hair human \<and> \<not> childOf hair human"
  shows "(\<not> (\<forall> x y. bornFrom x y \<longrightarrow> childOf x y) \<and> \<not> (\<forall> x y. childOf x y \<longrightarrow> bornFrom x y)) \<and> (bornFrom hair human \<and> \<not> childOf hair human)"
proof -
  have prior: "\<not> (\<forall>x y. bornFrom x y \<longrightarrow> childOf x y) \<and> \<not> (\<forall>x y. childOf x y \<longrightarrow> bornFrom x y)" by (rule birth_from_and_being_called_a_child_fail_to_imply_each_other[where baptized=baptized and water=water and adopted=adopted and adopter=adopter and bornFrom=bornFrom and calledChildOf=childOf, OF assms(1-4)])
  from prior assms(5) show ?thesis by blast
qed

lemma the_damascene_formula_implies_an_added_active_power_only_if_every_additional_generative_gift_has_that_kind:
  fixes furtherGift active :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "furtherGift gift"
    "\<forall> g. furtherGift g \<longrightarrow> active g"
  shows "active gift"
  using assms by blast

lemma a_new_ability_to_conceive_while_remaining_virgin_need_not_include_immediate_formative_agency:
  fixes preserves receivesWord virginallyGenerates immediateAgent :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "preserves mary"
    "receivesWord mary"
    "virginallyGenerates mary \<and> \<not> immediateAgent mary"
  shows "(preserves mary \<and> receivesWord mary \<and> virginallyGenerates mary) \<and> \<not> (\<forall> p. virginallyGenerates p \<longrightarrow> immediateAgent p)"
  using assms by blast

lemma classifying_a_capacity_under_the_vegetative_soul_yields_immediate_formative_agency_only_when_all_such_capacities_are_so_classified:
  fixes vegetative immediatelyForms :: "'p \<Rightarrow> bool"
    and capacity :: "'p"
  assumes "vegetative capacity"
    "\<forall> p. vegetative p \<longrightarrow> immediatelyForms p"
  shows "immediatelyForms capacity"
  using assms by blast

lemma an_activity_that_prepares_the_material_can_be_real_work_without_giving_the_final_form:
  fixes mary :: "'p"
    and prepares forms furnishes :: "'p \<Rightarrow> bool"
  assumes "prepares mary"
    "\<forall> p. prepares p \<longrightarrow> furnishes p"
    "\<not> forms mary"
  shows "(prepares mary \<and> furnishes mary) \<and> \<not> (\<forall> p. prepares p \<longrightarrow> forms p)"
proof -
  have prior: "furnishes mary \<and> \<not> forms mary" by (rule a_prior_act_of_preparation_is_distinct_from_immediate_efficient_formation[where mary=mary and preparedMaterial=prepares and directlyFormed=forms and furnishedMaterial=furnishes, OF assms])
  from prior assms(1) show ?thesis by blast
qed

lemma a_natural_change_implies_an_inner_active_principle_only_if_every_intrinsic_principle_is_an_agent:
  fixes intrinsic active :: "'m \<Rightarrow> bool"
    and matter :: "'m"
  assumes "intrinsic matter"
    "\<forall> m. intrinsic m \<longrightarrow> active m"
  shows "active matter"
  using assms by blast

lemma an_intrinsic_receptive_principle_suffices_to_block_the_inference_to_an_intrinsic_active_cause:
  fixes receptive intrinsic selfForms :: "'m \<Rightarrow> bool"
    and matter :: "'m"
  assumes "receptive matter"
    "\<forall> m. receptive m \<longrightarrow> intrinsic m"
    "\<not> selfForms matter"
  shows "intrinsic matter \<and> \<not> (\<forall> m. intrinsic m \<longrightarrow> selfForms m)"
  using assms by blast

lemma distinguishing_the_maternal_material_from_the_formative_principle_locates_the_scope_of_the_augustinian_citation:
  fixes humanActive humanSeminal furnished :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "furnished mary"
    "\<not> humanSeminal mary"
    "\<forall> p. humanActive p \<longrightarrow> humanSeminal p"
  shows "furnished mary \<and> \<not> humanActive mary"
  using assms by blast

end
