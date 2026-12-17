theory The_Ends_Of_The_Eucharistic_Matter_And_The_Question_Of_Quantity
  imports The_Names_The_Supper_And_The_Three_Respects_Of_Prefiguration
begin

lemma material_that_more_vividly_depicts_the_passion_ranks_first_only_if_that_likeness_sets_the_entire_standard:
  fixes flesh bread :: "'m"
    and depictsBetter preferred :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "depictsBetter flesh bread"
    "\<forall> x y. depictsBetter x y \<longrightarrow> preferred x y"
  shows "preferred flesh bread"
  using assms by blast

lemma closer_likeness_in_one_respect_does_not_ensure_superiority_for_common_use_and_ecclesial_unity:
  fixes flesh bread :: "'m"
    and depictsBetter servesCommonUseBetter :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "depictsBetter flesh bread"
    "servesCommonUseBetter bread flesh"
    "\<forall> x y. servesCommonUseBetter x y \<longrightarrow> \<not> servesCommonUseBetter y x"
  shows "depictsBetter flesh bread \<and> \<not> (\<forall> x y. depictsBetter x y \<longrightarrow> servesCommonUseBetter x y)"
  using assms by blast

lemma absence_of_local_production_rules_out_universal_celebration_if_each_place_must_produce_its_own_materials:
  fixes region :: "'l"
    and locallyProduced canCelebrate :: "'l \<Rightarrow> bool"
  assumes "\<not> locallyProduced region"
    "\<forall> l. canCelebrate l \<longrightarrow> locallyProduced l"
  shows "\<not> (\<forall> l. canCelebrate l)"
  using assms by blast

lemma bread_and_wine_can_reach_a_community_even_where_the_two_crops_are_not_locally_produced:
  fixes region :: "'l"
    and localCrops deliverable :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. deliverable l"
    "\<not> localCrops region"
  shows "(\<forall> l. deliverable l) \<and> \<not> (\<forall> l. deliverable l \<longrightarrow> localCrops l)"
  by (rule transportability_can_satisfy_a_distribution_requirement_in_a_place_without_local_production[where remote=region and found=localCrops and deliverable=deliverable, OF assms(1-2)])

lemma a_problem_with_the_chalice_for_one_recipient_would_exclude_wine_only_if_every_recipient_must_receive_both_kinds:
  fixes patient :: "'p"
    and canReceiveCup admitted :: "'p \<Rightarrow> bool"
  assumes "\<not> canReceiveCup patient"
    "\<forall> p. admitted p \<longrightarrow> canReceiveCup p"
  shows "\<not> admitted patient"
  using assms by blast

lemma admission_to_receive_the_body_need_not_impose_receipt_of_the_chalice_on_every_individual:
  fixes recipient :: "'p"
    and mayReceiveBody mustReceiveCup :: "'p \<Rightarrow> bool"
  assumes "mayReceiveBody recipient"
    "\<not> mustReceiveCup recipient"
  shows "\<not> (\<forall> p. mayReceiveBody p \<longrightarrow> mustReceiveCup p)"
  using assms by blast

lemma the_decretal_prescribes_bread_and_wine_mixed_with_water_and_excludes_an_offering_of_water_alone:
  fixes waterOnly :: "'c"
    and includesWine correctlyOffered :: "'c \<Rightarrow> bool"
  assumes "\<not> includesWine waterOnly"
    "\<forall> c. correctlyOffered c \<longrightarrow> includesWine c"
  shows "\<not> correctlyOffered waterOnly"
  using assms by blast

lemma the_assignment_of_bread_to_body_and_wine_to_soul_can_coexist_with_both_kinds_benefiting_the_whole_person:
  fixes bread wine :: "'k"
    and body soul :: "'p"
    and signifies protects :: "'k \<Rightarrow> 'p \<Rightarrow> bool"
    and receivesWhole :: "'k \<Rightarrow> bool"
  assumes "signifies bread body"
    "signifies wine soul"
    "receivesWhole bread"
    "receivesWhole wine"
    "\<forall> k. receivesWhole k \<longrightarrow> protects k body \<and> protects k soul"
  shows "(signifies bread body \<and> signifies wine soul) \<and> (protects bread body \<and> protects bread soul) \<and> (protects wine body \<and> protects wine soul)"
  by (rule both_kinds_can_protect_body_and_soul_although_their_visible_significance_is_distinguished[where breadKind=bread and wineKind=wine and body=body and soul=soul and signifies=signifies and protects=protects and receivesWhole=receivesWhole, OF assms(1-5)])

lemma an_upper_limit_for_natural_growth_transfers_to_sacramental_quantity_only_if_the_two_have_the_same_kind_of_measuring_end:
  fixes rite :: "'e"
    and ordered fixedLimit :: "'e \<Rightarrow> bool"
  assumes "ordered rite"
    "\<forall> e. ordered e \<longrightarrow> fixedLimit e"
  shows "fixedLimit rite"
  using assms by blast

lemma the_indefinite_number_of_potential_recipients_removes_the_premise_for_a_universal_upper_quantity_bound:
  fixes quantity :: "'c \<Rightarrow> nat"
  assumes "\<forall> n. \<exists> c. n < quantity c"
  shows "\<not> (\<exists> n. \<forall> c. quantity c \<le> n)"
  using assms by (metis not_less)

lemma the_objection_from_mockery_takes_the_wrongfulness_of_a_ministers_further_intention_to_invalidate_his_act:
  fixes act :: "'a"
    and wrongEnd legitimateEnd valid :: "'a \<Rightarrow> bool"
  assumes "wrongEnd act"
    "\<forall> a. wrongEnd a \<longrightarrow> \<not> legitimateEnd a"
    "\<forall> a. valid a \<longrightarrow> legitimateEnd a"
  shows "\<not> valid act"
  using assms by blast

lemma the_proper_act_of_consecration_and_its_ministers_ulterior_purpose_receive_different_judgments:
  fixes minister :: "'p"
    and intendsRite wrongful valid culpable :: "'p \<Rightarrow> bool"
  assumes "intendsRite minister"
    "wrongful minister"
    "\<forall> p. intendsRite p \<longrightarrow> valid p"
    "\<forall> p. wrongful p \<longrightarrow> culpable p"
  shows "valid minister \<and> culpable minister"
  by (rule a_rite_truly_intended_by_the_minister_can_be_valid_even_when_the_ministers_further_end_is_culpable[where minister=minister and intendsRite=intendsRite and evilEnd=wrongful and valid=valid and culpable=culpable, OF assms(1-4)])

lemma only_the_part_of_the_sea_used_for_washing_falls_within_the_scope_of_that_baptismal_act:
  fixes remoteWater :: "'m"
    and washedWith sanctifiedInWashing :: "'m \<Rightarrow> bool"
  assumes "\<not> washedWith remoteWater"
    "\<forall> m. sanctifiedInWashing m \<longrightarrow> washedWith m"
  shows "\<not> sanctifiedInWashing remoteWater"
  using assms by blast

lemma unapplied_eucharistic_matter_can_fall_under_a_consecration_although_unused_water_is_outside_the_baptismal_washing:
  fixes reserve :: "'m"
    and consecrated used completed :: "'m \<Rightarrow> bool"
  assumes "consecrated reserve"
    "\<not> used reserve"
    "\<forall> m. consecrated m \<longrightarrow> completed m"
  shows "(completed reserve \<and> \<not> used reserve) \<and> \<not> (\<forall> m. completed m \<longrightarrow> used m)"
  using assms by blast

lemma the_argument_from_small_quantities_to_large_ones_requires_a_symmetry_principle:
  fixes excessive tooSmall inadmissible :: "'q \<Rightarrow> bool"
  assumes "\<forall> q. tooSmall q \<longrightarrow> \<not> inadmissible q"
    "\<forall> q. excessive q \<longrightarrow> inadmissible q \<longrightarrow> (\<exists> s. tooSmall s \<and> inadmissible s)"
  shows "\<forall> q. excessive q \<longrightarrow> \<not> inadmissible q"
  using assms by blast

end
