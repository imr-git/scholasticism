theory Conceptual_Priority
  imports Being_And_Goodness
begin

lemma the_intellects_first_object_places_being_before_good_in_conception:
  assumes object: "proper being" and reception: "\<And>c. proper c \<Longrightarrow> first c" and distinct: "good \<noteq> being"
    and order: "\<And>a b. first a \<Longrightarrow> b \<noteq> a \<Longrightarrow> prior a b"
  shows "prior being good"
  by (rule being_conceptually_prior[where firstConceived=first]) (use assms in auto)

lemma the_priority_of_created_act_supports_intellectual_priority_given_a_bridge:
  assumes "first_act being" "\<And>c. first_act c \<Longrightarrow> intelligible_first c" "good \<noteq> being"
    "\<And>a b. intelligible_first a \<Longrightarrow> b \<noteq> a \<Longrightarrow> prior a b"
  shows "prior being good"
  by (rule being_conceptually_prior[where firstConceived=intelligible_first]) (use assms in auto)

lemma the_end_can_precede_form_in_causation_while_being_is_first_in_conception:
  assumes "causal good acting" "causal acting being" "\<And>a b c. causal a b \<Longrightarrow> causal b c \<Longrightarrow> causal a c"
    "intellectual being good" "\<And>a b. intellectual a b \<Longrightarrow> \<not> intellectual b a"
  shows "causal good being \<and> \<not> intellectual good being" using assms by blast

lemma the_reported_platonic_use_of_nonbeing_allows_a_wider_participation_in_good:
  assumes "\<not> participates_being matter" "seeks_good matter" "\<And>x. seeks_good x \<Longrightarrow> participates_good x"
  shows "\<exists>x. participates_good x \<and> \<not> participates_being x" using assms by blast

lemma the_unattained_end_can_direct_what_is_only_in_potency_to_it:
  assumes "in_potency x f" "\<not> possesses x f" "\<And>y a. in_potency y a \<Longrightarrow> tends y a"
  shows "tends x f \<and> \<not> (\<forall>y a. tends y a \<longrightarrow> possesses y a)" using assms by blast

lemma desiring_the_removal_of_a_privation_need_not_make_nonbeing_an_intrinsic_end:
  assumes "removes absence evil" "deprives evil due_good" "\<And>x y z. removes x y \<Longrightarrow> deprives y z \<Longrightarrow> desired_for x z"
    "\<not> intrinsic absence"
  shows "desired_for absence due_good \<and> \<not> (\<forall>x y. desired_for x y \<longrightarrow> intrinsic x)" using assms by blast

lemma the_variety_of_desirable_perfections_still_falls_within_being:
  assumes "desired life \<and> desired knowledge" "\<And>f. desired f \<Longrightarrow> actual f" "\<And>f. actual f \<Longrightarrow> being f"
  shows "being life \<and> being knowledge \<and> \<not> (\<exists>f. desired f \<and> \<not> being f)" using assms by blast

lemma adding_a_common_account_need_not_restrict_being_as_a_category_does:
  assumes "\<exists>x. being x \<and> \<not> determinate x" "\<And>x. being x \<Longrightarrow> appetible x"
  shows "(\<exists>x. being x \<and> \<not> determinate x) \<and> (\<forall>x. (being x \<and> appetible x) \<longleftrightarrow> being x)" using assms by blast

lemma a_defective_eye_can_be_good_as_a_being_and_deprived_as_an_eye:
  assumes "present eye existence" "due eye sight" "\<not> present eye sight"
  shows "existence \<noteq> sight \<and> present eye existence \<and> due eye sight \<and> \<not> present eye sight" using assms by blast

lemma aptitude_for_form_gives_matter_a_potential_good_without_actual_possession:
  assumes "apt m f" "\<And>x a. apt x a \<Longrightarrow> good_in_potency x a" "\<not> has m f"
  shows "good_in_potency m f \<and> \<not> (\<forall>x a. good_in_potency x a \<longrightarrow> has x a)" using assms by blast

lemma mathematical_abstraction_can_omit_an_end_without_removing_goodness_from_the_subject:
  fixes being actual perfect appetible considers_end :: "'e \<Rightarrow> bool"
  assumes e: "being x" and act: "\<forall>y. being y \<longrightarrow> actual y" and attained: "\<forall>y. actual y \<longrightarrow> perfect y"
    and desire: "\<forall>y. perfect y \<longrightarrow> appetible y" and omission: "\<not> considers_end x"
  shows "appetible x \<and> \<not> (\<forall>y. appetible y \<longrightarrow> considers_end y)"
proof -
  have h: "\<forall>y. being y \<longrightarrow> perfect y \<and> appetible y"
    by (rule each_being_is_good_as_actual[where being=being and actual=actual and perfection=perfect and appetible=appetible, OF act attained desire])
  from h e omission show ?thesis by blast
qed

lemma the_creator_creature_division_extends_the_pauline_testimony_to_every_being:
  assumes "\<And>x. being x \<Longrightarrow> x = g \<or> created x" "\<And>x. created x \<Longrightarrow> good x" "good g"
  shows "\<forall>x. being x \<longrightarrow> good x" using assms by blast

end
