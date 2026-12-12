theory Aquinas_OneFieldOfActionAndItsManyParts
  imports Aquinas_TwoWaysOfBeingPresentToABodilyPlace
begin

lemma the_whole_soul_at_two_sites_and_a_local_impression_do_not_imply_two_independent_fields_of_angelic_action:
  fixes point elsewhere :: "'person"
    and impression :: "'kind"
    and whole :: "'person \<Rightarrow> bool"
    and occurs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perceived :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. whole x"
    "occurs point impression"
    "\<not> occurs elsewhere impression"
    "\<forall> x e. whole x \<longrightarrow> occurs x e \<longrightarrow> perceived e"
  shows "(whole point \<and> whole elsewhere) \<and> (perceived impression \<and> point \<noteq> elsewhere \<and> \<not> (\<forall> r. occurs r impression))"
  using the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part[where point=point and elsewhere=elsewhere and impression=impression and wholeSoulPresent=whole and occurs=occurs and perceivedByWhole=perceived] assms by blast

lemma different_intensities_in_two_members_of_one_body_do_not_divide_the_wholly_present_soul_into_proportional_parts:
  fixes first second :: "'kind"
    and whole member :: "'kind \<Rightarrow> bool"
    and intensity :: "'kind \<Rightarrow> nat"
  assumes "\<forall> p. whole p"
    "intensity first < intensity second"
    "member first \<and> member second"
  shows "((whole first \<and> whole second) \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. member x \<longrightarrow> member y \<longrightarrow> intensity x = intensity y)"
  proof -
  have earlier: "(whole first \<and> whole second) \<and> first \<noteq> second" using unequal_degrees_of_operation_in_two_members_are_compatible_with_the_whole_souls_presence_in_each[where first=first and second=second and whole=whole and activity=intensity] assms by blast
  have unequal: "intensity first \<noteq> intensity second" using assms by auto
  show ?thesis using earlier unequal assms by blast
qed

lemma two_distinct_portions_of_a_continuous_assumed_body_yield_two_fields_only_if_portions_have_distinct_fields:
  fixes left right :: "'person"
    and field :: "'person \<Rightarrow> 'kind"
    and part :: "'person \<Rightarrow> bool"
    and reached :: "'kind \<Rightarrow> bool"
  assumes "part left \<and> part right"
    "left \<noteq> right"
    "\<forall> x. part x \<longrightarrow> reached (field x)"
    "\<forall> x y. field x = field y \<longrightarrow> x = y"
  shows "\<exists> p q. reached p \<and> reached q \<and> p \<noteq> q"
  using assms by metis

lemma the_destruction_of_several_places_yields_a_multiplace_messenger_only_if_one_angel_acts_immediately_in_each:
  fixes messenger :: "'person"
    and first second :: "'kind"
    and acts present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "acts messenger first \<and> acts messenger second"
    "\<forall> x p. acts x p \<longrightarrow> present x p"
  shows "\<exists> p q. present messenger p \<and> present messenger q \<and> p \<noteq> q"
  using assms by blast

lemma the_two_commissions_in_damascene_make_the_presence_of_the_messenger_definite_without_a_material_barrier:
  fixes above below :: "'person"
    and home mission :: "'kind"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and materialBarrier :: "'kind \<Rightarrow> bool"
  assumes "present above home \<and> \<not> present below home"
    "present below mission \<and> \<not> present above mission"
    "\<not> materialBarrier mission"
  shows "(above \<noteq> below \<and> home \<noteq> mission) \<and> (\<not> materialBarrier mission \<and> \<not> (\<forall> p. present p mission))"
  using assms by metis

lemma a_finite_two_member_range_exposes_the_extra_premise_between_finite_power_and_one_immediate_field:
  shows "(\<exists> p q::nat. p < 2 \<and> q < 2 \<and> p \<noteq> q) \<and> (\<forall> p::nat. p < 2 \<longrightarrow> p = 0 \<or> p = 1)"
  by (intro conjI; presburger)

lemma one_field_determined_by_the_angels_immediate_application_excludes_a_second_different_field:
  fixes angel :: "'person"
    and here :: "'kind"
    and located immediate :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and field :: "'person \<Rightarrow> 'kind"
  assumes "located angel here"
    "\<forall> x p. located x p \<longrightarrow> immediate x p"
    "\<forall> x p. immediate x p \<longrightarrow> p = field x"
  shows "(\<forall> p. located angel p \<longrightarrow> p = here) \<and> \<not> (\<exists> p q. located angel p \<and> located angel q \<and> p \<noteq> q)"
  using one_immediate_field_of_angelic_action[where angel=angel and location=located and immediate=immediate and fieldOf=field] assms by metis

lemma the_indivisibility_of_a_geometric_point_and_the_indivisibility_of_a_spirit_diverge_on_position:
  fixes point angel :: "'kind"
    and indivisible positioned extendedTarget :: "'kind \<Rightarrow> bool"
  assumes "indivisible point \<and> positioned point"
    "indivisible angel \<and> \<not> positioned angel"
    "extendedTarget angel"
  shows "(point \<noteq> angel \<and> (indivisible angel \<and> extendedTarget angel)) \<and> \<not> (\<forall> x. indivisible x \<longrightarrow> positioned x)"
  using assms by metis

lemma a_mover_related_to_the_starting_site_of_one_sphere_need_not_be_present_at_every_site_or_move_every_sphere_immediately:
  fixes east west :: "'person"
    and first second :: "'kind"
    and present :: "'person \<Rightarrow> bool"
    and movesImmediately :: "'kind \<Rightarrow> bool"
  assumes "present east \<and> \<not> present west"
    "movesImmediately first \<and> \<not> movesImmediately second"
  shows "(east \<noteq> west \<and> first \<noteq> second) \<and> (\<not> (\<forall> p. present p) \<and> \<not> (\<forall> s. movesImmediately s))"
  using assms by metis

lemma the_body_the_angel_and_god_exemplify_three_different_distributions_of_measure_and_local_limitation:
  fixes body angel god :: "'person"
    and house other :: "'kind"
    and measured :: "'person \<Rightarrow> bool"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "measured body"
    "\<not> measured angel \<and> present angel house \<and> \<not> present angel other"
    "\<not> measured god \<and> (\<forall> p. present god p)"
  shows "(body \<noteq> angel \<and> body \<noteq> god \<and> angel \<noteq> god) \<and> \<not> (\<forall> x. \<not> measured x \<longrightarrow> (\<forall> p. present x p))"
  using assms by metis

lemma two_points_within_a_single_affected_continuum_can_belong_to_one_immediate_field:
  fixes left right :: "'person"
    and whole :: "'kind"
    and inBody :: "'person \<Rightarrow> bool"
    and field :: "'person \<Rightarrow> 'kind"
  assumes "left \<noteq> right"
    "inBody left \<and> inBody right"
    "\<forall> x. inBody x \<longrightarrow> field x = whole"
  shows "(left \<noteq> right \<and> field left = field right) \<and> \<not> (\<forall> x y. field x = field y \<longrightarrow> x = y)"
  using assms by metis

end
