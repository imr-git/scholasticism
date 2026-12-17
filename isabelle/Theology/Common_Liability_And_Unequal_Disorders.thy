theory Common_Liability_And_Unequal_Disorders
  imports Lombard_Wisdom_And_Connected_Virtues_Arguments Moral_Sin_Gravity Contrary_Aims_And_The_Circumstances_Of_Fault
begin

lemma james_yields_the_commission_of_every_fault_only_if_general_liability_entails_every_particular_transgression:
  fixes person :: "'p"
    and first :: "'c"
    and violates :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and answerable :: "'p \<Rightarrow> bool"
  assumes "violates person first"
    "\<forall> p c. violates p c \<longrightarrow> answerable p"
    "\<forall> p. answerable p \<longrightarrow> (\<forall> c. violates p c)"
  shows "\<forall> c. violates person c"
  using assms by blast

lemma transgressing_one_of_two_commands_from_one_lawgiver_can_incur_liability_to_him_without_committing_the_other_transgression:
  fixes person :: "'p"
    and first second :: "'c"
    and giver :: "'c \<Rightarrow> 'l"
    and violates :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and liableTo :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "giver first = giver second"
    "violates person first \<and> \<not> violates person second"
    "\<forall> p c. violates p c \<longrightarrow> liableTo p (giver c)"
  shows "(liableTo person (giver second) \<and> \<not> violates person second) \<and> \<not> (\<forall> p c. liableTo p (giver c) \<longrightarrow> violates p c)"
  using assms by metis

lemma losing_every_perfect_virtue_implies_possessing_every_opposed_vice_only_if_absence_of_each_virtue_entails_its_specific_contrary:
  fixes first :: "'v"
    and hasVirtue hasOpposite :: "'v \<Rightarrow> bool"
  assumes "\<not> hasVirtue first"
    "\<forall> v. hasVirtue v \<longrightarrow> hasVirtue first"
    "\<forall> v. \<not> hasVirtue v \<longrightarrow> hasOpposite v"
  shows "\<forall> v. hasOpposite v"
  using assms by blast

lemma a_single_grave_act_can_remove_an_infused_virtue_while_an_acquired_disposition_and_some_virtuous_inclinations_remain:
  fixes person :: "'p"
    and turnsAway infused acquiredInclination contraryHabit :: "'p \<Rightarrow> bool"
  assumes "turnsAway person"
    "\<forall> p. turnsAway p \<longrightarrow> \<not> infused p"
    "acquiredInclination person"
    "\<forall> p. acquiredInclination p \<longrightarrow> \<not> contraryHabit p"
  shows "(\<not> infused person \<and> acquiredInclination person \<and> \<not> contraryHabit person) \<and> \<not> (\<forall> p. \<not> infused p \<longrightarrow> contraryHabit p)"
  using assms by blast

lemma the_two_cities_analogy_requires_every_family_with_one_origin_to_share_the_connection_ascribed_to_the_virtues:
  fixes virtues vices :: "'f"
    and oneRoot connected :: "'f \<Rightarrow> bool"
  assumes "oneRoot virtues \<and> oneRoot vices"
    "connected virtues"
    "\<forall> x y. oneRoot x \<longrightarrow> oneRoot y \<longrightarrow> connected x \<longrightarrow> connected y"
  shows "connected vices"
  using assms by blast

lemma self_love_can_extend_to_two_incompatible_temporal_goods_so_a_common_origin_does_not_necessitate_joint_pursuit:
  fixes person :: "'p"
    and first second :: "'g"
    and lovesSelf :: "'p \<Rightarrow> bool"
    and seeks :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "lovesSelf person \<and> seeks person first"
    "\<forall> p. seeks p first \<longrightarrow> \<not> seeks p second"
  shows "(lovesSelf person \<and> \<not> seeks person second) \<and> \<not> (\<forall> p. lovesSelf p \<longrightarrow> (\<forall> g. seeks p g))"
  using assms by blast

lemma one_person_with_one_of_two_contrary_vices_is_a_counterexample_to_their_universal_connection:
  fixes person :: "'p"
    and first second :: "'p \<Rightarrow> bool"
  assumes "first person"
    "\<forall> p. first p \<longrightarrow> \<not> second p"
  shows "\<not> (\<forall> p. first p \<longrightarrow> second p)"
  using assms by blast

lemma the_aim_of_hoarding_can_exclude_the_contrary_aim_while_each_instance_of_disorder_still_departs_from_reason:
  fixes miser :: "'p"
    and departs hoards squanders :: "'p \<Rightarrow> bool"
  assumes "departs miser \<and> hoards miser"
    "\<forall> p. hoards p \<longrightarrow> \<not> squanders p"
  shows "(departs miser \<and> \<not> squanders miser) \<and> \<not> (\<forall> p. departs p \<longrightarrow> squanders p)"
proof -
  note c = two_vices_can_tend_to_incompatible_objects[where pursues=departs and hoards=hoards and squanders=squanders and a=miser, OF assms(1,2)]
  from c assms show ?thesis by blast
qed

lemma measuring_every_fault_solely_by_the_common_verdict_of_illicitness_equalizes_gravity_only_on_that_measure:
  fixes x y :: "'a"
    and forbidden :: "'a \<Rightarrow> bool"
    and gravity :: "'a \<Rightarrow> 'g"
    and common :: "'g"
  assumes "forbidden x \<and> forbidden y"
    "\<forall> a. forbidden a \<longrightarrow> gravity a = common"
  shows "gravity x = gravity y"
  using assms by metis

lemma measuring_gravity_by_degree_of_disorder_exposes_a_limit_of_the_simple_forbidden_permitted_division:
  fixes lighter graver :: "'a"
    and forbidden opposesCharity :: "'a \<Rightarrow> bool"
    and disorder gravity :: "'a \<Rightarrow> nat"
  assumes "forbidden lighter \<and> forbidden graver"
    "\<forall> a. forbidden a \<longrightarrow> opposesCharity a"
    "disorder lighter < disorder graver"
    "\<forall> a. gravity a = disorder a"
  shows "gravity lighter < gravity graver \<and> \<not> (\<forall> x y. opposesCharity x \<longrightarrow> opposesCharity y \<longrightarrow> gravity x = gravity y)"
proof -
  have different: "gravity lighter < gravity graver" using assms(3,4) by simp
  have shared: "opposesCharity lighter \<and> opposesCharity graver" using assms(1,2) by blast
  note r = a_common_violation_of_charity_does_not_make_every_fault_equally_grave[where lighter=lighter and graver=graver and opposesCharity=opposesCharity and gravity=gravity, OF shared different]
  from different r show ?thesis by (rule conjI)
qed

lemma two_positions_can_both_cross_the_same_line_while_their_distances_beyond_it_differ:
  shows "(0 < (1::nat) \<and> 0 < (3::nat)) \<and> (1::nat) < 3"
  by simp

lemma the_binary_model_of_total_darkness_allows_different_numbers_of_coverings_to_have_the_same_effect_when_one_already_blocks_all_light:
  fixes oneCover severalCovers :: "'a"
    and light :: "'a \<Rightarrow> nat"
    and covers :: "'a \<Rightarrow> nat"
  assumes "light oneCover = 0 \<and> light severalCovers = 0"
    "covers oneCover < covers severalCovers"
  shows "light oneCover = light severalCovers \<and> oneCover \<noteq> severalCovers"
  using assms by auto

lemma equalizing_faults_from_their_opposed_virtues_requires_that_equality_of_the_opposites_determine_equality_of_gravity:
  fixes x y :: "'a"
    and opposedVirtue :: "'a \<Rightarrow> 'v"
    and worth :: "'v \<Rightarrow> 'k"
    and gravity :: "'a \<Rightarrow> 'k"
  assumes "worth (opposedVirtue x) = worth (opposedVirtue y)"
    "\<forall> a b. worth (opposedVirtue a) = worth (opposedVirtue b) \<longrightarrow> gravity a = gravity b"
  shows "gravity x = gravity y"
  using assms by blast

lemma proportional_equality_within_one_person_can_hold_even_when_two_people_possess_one_virtue_to_different_degrees:
  shows "\<exists>a b::nat. a < b \<and> a + a < b + b \<and> a + a = 2 * a \<and> b + b = 2 * b"
  by (rule exI[of _ 1], rule exI[of _ 2]) simp

lemma christs_comparison_before_pilate_yields_two_wrongdoing_agents_whose_faults_are_unequal:
  fixes pilate deliverer :: "'p"
    and atFault :: "'p \<Rightarrow> bool"
    and gravity :: "'p \<Rightarrow> nat"
  assumes "atFault pilate \<and> atFault deliverer"
    "gravity pilate < gravity deliverer"
  shows "(atFault pilate \<and> atFault deliverer) \<and> \<not> (\<forall> x y. atFault x \<longrightarrow> atFault y \<longrightarrow> gravity x = gravity y)"
  using assms by (metis less_irrefl)

lemma two_partial_losses_can_each_leave_some_order_and_yet_differ_in_the_amount_of_order_lost:
  shows "\<exists>d s l::nat. 0 < s \<and> s < l \<and> l < d \<and> d-s \<noteq> d-l"
proof -
  obtain d s l :: nat where h: "0 < s" "s < l" "l < d" "d-l < d-s" using partial_privation_can_differ_in_degree by blast
  then have "d-s \<noteq> d-l" by simp
  with h show ?thesis by blast
qed

end
