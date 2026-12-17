theory Forms_And_Ends
  imports Conceptual_Priority
begin

lemma a_common_form_can_ground_distinct_cognitive_and_appetitive_relations:
  assumes "formed_by x form" "seen_as_proportioned x form" "sought_through x form"
    "\<And>y f. formed_by y f \<Longrightarrow> seen_as_proportioned y f \<Longrightarrow> pleases y"
    "\<And>y f. formed_by y f \<Longrightarrow> sought_through y f \<Longrightarrow> attracts y"
  shows "\<exists>f. formed_by x f \<and> pleases x \<and> attracts x" using assms by blast

lemma goodness_can_move_an_agent_to_communicate_a_good_without_being_that_agent:
  assumes "moves end_good agent" "produces agent effect" "end_good \<noteq> agent"
  shows "\<exists>a. moves end_good a \<and> produces a effect \<and> end_good \<noteq> a" using assms by blast

lemma excellence_of_intellect_alone_does_not_ensure_a_well_ordered_will:
  assumes "intellect_good p" "\<not> will_good p" "\<And>x. good_person x \<Longrightarrow> will_good x"
  shows "\<not> good_person p \<and> \<not> (\<forall>x. intellect_good x \<longrightarrow> good_person x)" using assms by blast

lemma the_object_for_whose_sake_an_action_occurs_is_both_end_and_good:
  assumes "\<exists>e. for_sake act e" "\<And>x e. for_sake x e \<Longrightarrow> end_of e x \<and> good_for e x"
  shows "\<exists>e. end_of e act \<and> good_for e act" using assms by blast

lemma fire_can_heat_before_a_new_form_arises_while_its_own_heat_depends_on_form:
  assumes "before action new_form" "depends heat own_form" "\<And>x y. before x y \<Longrightarrow> \<not> before y x"
  shows "before action new_form \<and> \<not> before new_form action \<and> depends heat own_form" using assms by blast

lemma the_three_marks_of_perfected_being_apply_to_it_under_the_account_of_goodness:
  fixes good perfect form measure inclination :: "'e \<Rightarrow> bool"
  assumes hx: "good x" and perfection: "\<forall>y. good y \<longrightarrow> perfect y" and integrity: "\<forall>y. perfect y \<longrightarrow> form y"
    and determination: "\<forall>y. form y \<longrightarrow> measure y" and endward: "\<forall>y. form y \<longrightarrow> inclination y"
  shows "measure x \<and> form x \<and> inclination x"
proof -
  have all: "\<forall>y. good y \<longrightarrow> measure y \<and> form y \<and> inclination y"
    by (rule mode_species_and_order[where good=good and complete=perfect and form=form and measure=measure and inclination=inclination, OF perfection integrity determination endward])
  from all hx show ?thesis by blast
qed

lemma formal_denomination_can_terminate_without_an_infinite_sequence_of_bearers:
  "\<exists>(by_form :: bool \<Rightarrow> bool \<Rightarrow> bool) subject principle.
    by_form subject principle \<and> \<not> (\<exists>other. by_form principle other)"
  by (rule exI[of _ "\<lambda>s f. s \<and> \<not> f"], rule exI[of _ True], rule exI[of _ False]) simp

lemma loss_of_the_order_of_sight_can_leave_the_order_of_human_nature:
  assumes "has_form x nature" "\<And>y r. has_form y r \<Longrightarrow> has_order y r" "\<not> has_order x sight"
  shows "nature \<noteq> sight \<and> \<not> (\<forall>r. \<not> has_order x r)" using assms by blast

lemma the_same_measure_can_be_due_to_one_subject_and_deficient_in_another:
  fixes measure :: nat and required :: "'e \<Rightarrow> nat"
  assumes "measure = required a" "measure < required b"
  shows "a \<noteq> b \<and> measure = required a \<and> measure \<noteq> required b" using assms by auto

lemma a_determinate_power_can_have_every_body_in_its_domain:
  assumes "\<And>x. body x \<Longrightarrow> acts_on light x" "measured light"
  shows "\<not> (\<forall>p. (\<forall>x. body x \<longrightarrow> acts_on p x) \<longrightarrow> \<not> measured p)" using assms by blast

lemma augustines_absence_test_excludes_goodness_where_all_three_marks_are_absent:
  assumes "\<And>y. \<not> mode y \<Longrightarrow> \<not> species y \<Longrightarrow> \<not> order y \<Longrightarrow> \<not> good y" "good x"
  shows "\<not> (\<not> mode x \<and> \<not> species x \<and> \<not> order x)" using assms by blast

lemma adding_a_genuine_difference_changes_the_specific_account:
  assumes "\<exists>x. genus x \<and> \<not> difference x"
  shows "\<not> (\<forall>x. genus x \<longleftrightarrow> genus x \<and> difference x)" using assms by blast

lemma sharing_a_category_does_not_determine_the_role_of_a_good:
  "\<exists>(category :: bool \<Rightarrow> unit) (role :: bool \<Rightarrow> bool). category True = category False \<and> role True \<noteq> role False"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ id]) simp

lemma a_worthy_pleasant_good_and_a_bitter_means_can_exemplify_distinct_accounts:
  assumes "for_itself worthy \<and> pleasant worthy" "\<not> pleasant medicine" "leads_to_end medicine"
  shows "(\<exists>x. for_itself x \<and> pleasant x) \<and> (\<exists>x. leads_to_end x \<and> \<not> pleasant x) \<and> worthy \<noteq> medicine"
  using assms by blast

lemma an_order_of_analogical_predication_preserves_the_goodness_of_the_means:
  assumes "good worthy \<and> good pleasant \<and> good useful" "prior worthy pleasant" "prior pleasant useful"
    "\<And>a b c. prior a b \<Longrightarrow> prior b c \<Longrightarrow> prior a c"
  shows "good useful \<and> prior worthy useful" using assms by blast

lemma an_appetitive_terminus_is_a_means_an_end_sought_or_rest_in_an_end:
  fixes good intermediate final sought rest :: "'e \<Rightarrow> bool"
  assumes route: "\<forall>x. good x \<longrightarrow> intermediate x \<or> final x" and terminus: "\<forall>x. final x \<longrightarrow> sought x \<or> rest x"
  shows "\<not> (\<exists>x. good x \<and> \<not> intermediate x \<and> \<not> sought x \<and> \<not> rest x)"
proof -
  have all: "\<forall>x. good x \<longrightarrow> intermediate x \<or> sought x \<or> rest x"
    by (rule three_terminations_of_appetite[where good=good and intermediate=intermediate and final=final and sought=sought and rest=rest, OF route terminus])
  then show ?thesis by blast
qed

lemma proportion_can_ground_pleasure_in_apprehension_through_formal_likeness:
  fixes power :: "'power"
  assumes "proportioned power f" "\<And>p a. proportioned p a \<Longrightarrow> assimilates p a"
    "\<And>p a. proportioned p a \<Longrightarrow> assimilates p a \<Longrightarrow> delights_in p a"
  shows "assimilates power f \<and> delights_in power f" using assms by blast

lemma a_voluntary_production_can_have_both_an_agent_and_a_good_end:
  assumes "produces maker effect" "\<exists>e. wills_for effect e \<and> good e"
  shows "\<exists>a e. produces a effect \<and> wills_for effect e \<and> good e" using assms by blast

lemma increasing_the_three_marks_can_increase_goodness_without_identifying_the_marks:
  fixes mode species order goodness :: "'e \<Rightarrow> nat"
  assumes "mode small < mode great \<and> species small < species great \<and> order small < order great"
    "\<And>a b. mode a < mode b \<Longrightarrow> species a < species b \<Longrightarrow> order a < order b \<Longrightarrow> goodness a < goodness b"
  shows "goodness small < goodness great \<and> small \<noteq> great" using assms by auto

lemma an_incongruous_placement_need_not_make_the_form_bad_in_itself:
  assumes "fits f proper" "\<not> fits f displaced" "\<And>a x. fits a x \<Longrightarrow> good_for a x"
  shows "good_for f proper \<and> \<not> fits f displaced \<and> proper \<noteq> displaced" using assms by blast

lemma the_pleasantness_of_worthy_goods_does_not_make_every_pleasure_worthy:
  assumes "pleasant p" "harmful p" "\<And>x. harmful x \<Longrightarrow> \<not> worthy x" "\<And>x. worthy x \<Longrightarrow> pleasant x"
  shows "(\<forall>x. worthy x \<longrightarrow> pleasant x) \<and> \<not> (\<forall>x. pleasant x \<longrightarrow> worthy x)" using assms by blast

end
