theory Aquinas_LocalMotionAndTheApplicationOfBodilyCauses
  imports Aquinas_TheProductOfGenerationAndTheReachOfAnInstrument
begin

lemma causing_a_change_of_place_requires_giving_the_bodys_form_only_if_every_such_change_depends_on_the_mover_as_form_giver:
  fixes mover :: "'agent"
    and water :: "'body"
    and givesForm moves :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "moves mover water"
    "\<not> givesForm mover water"
  shows "(moves mover water \<and> \<not> givesForm mover water) \<and> \<not> (\<forall> a x. moves a x \<longrightarrow> givesForm a x)"
  using assms by blast

lemma the_dependence_of_alteration_on_locomotion_does_not_make_a_capacity_to_move_depend_on_a_capacity_to_generate:
  fixes mover :: "'agent"
    and canMove canAlterDirectly :: "'agent \<Rightarrow> bool"
  assumes "\<forall> a. canAlterDirectly a \<longrightarrow> canMove a"
    "canMove mover \<and> \<not> canAlterDirectly mover"
  shows "(\<forall> a. canAlterDirectly a \<longrightarrow> canMove a) \<and> \<not> (\<forall> a. \<not> canAlterDirectly a \<longrightarrow> \<not> canMove a)"
  using assms by blast

lemma the_living_limbs_being_immediately_moved_by_the_soul_does_not_require_life_in_everything_they_move:
  fixes hand stone :: "'body"
    and living :: "'body \<Rightarrow> bool"
    and moves :: "'body \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "living hand \<and> \<not> living stone"
    "moves hand stone"
  shows "(\<exists> h x. living h \<and> moves h x \<and> \<not> living x) \<and> \<not> (\<forall> h x. living h \<longrightarrow> moves h x \<longrightarrow> living x)"
  using assms by blast

lemma bringing_existing_seeds_to_the_right_place_supplies_locomotion_without_making_the_minister_the_creator_of_the_seeds:
  fixes parent farming angel :: "'act"
    and uses :: "'act \<Rightarrow> 'seed \<Rightarrow> bool"
    and helps creates moves :: "'act \<Rightarrow> bool"
  assumes "\<exists> s. uses parent s"
    "\<exists> s. uses farming s"
    "\<exists> s. uses angel s"
    "\<forall> x s. uses x s \<longrightarrow> helps x"
    "\<forall> x. creates x \<longrightarrow> (\<forall> s. \<not> uses x s)"
    "\<forall> s. uses angel s \<longrightarrow> moves angel"
  shows "(moves angel \<and> helps angel \<and> \<not> creates angel) \<and> \<not> (\<forall> x. helps x \<longrightarrow> creates x)"
  using an_angel_can_apply_bodily_seeds_without_having_power_over_the_origin_of_the_material_principles_employed[where parent=parent and farming=farming and angel=angel and uses=uses and helps=helps and creates=creates, OF assms(1-5)] assms(3,6) by blast

lemma the_same_body_can_change_its_place_and_retain_its_form_so_that_its_local_motion_does_not_require_intrinsic_generation:
  fixes displacement :: "'movement"
    and early later :: "'stage"
    and position :: "'stage \<Rightarrow> 'place"
    and shape :: "'stage \<Rightarrow> 'form"
    and changesLocation intrinsic admissible :: "'movement \<Rightarrow> bool"
  assumes "changesLocation displacement"
    "position early \<noteq> position later \<and> shape early = shape later"
    "\<forall> m. changesLocation m \<longrightarrow> \<not> intrinsic m"
    "\<forall> m. changesLocation m \<longrightarrow> \<not> intrinsic m \<longrightarrow> admissible m"
  shows "(admissible displacement \<and> \<not> intrinsic displacement) \<and> (position early \<noteq> position later \<and> shape early = shape later)"
  using local_motion_changes_an_extrinsic_term_without_a_new_substantial_form[where relocation=displacement and changesPlace=changesLocation and requiresIntrinsicForm=intrinsic and admissibleToSpirit=admissible, OF assms(1,3,4)] assms by blast

lemma the_union_of_adjacent_limits_requires_a_further_identification_of_locomotion_as_the_highest_bodily_mode:
  fixes motion limit :: "'mode"
    and reaches :: "'mode \<Rightarrow> bool"
  assumes "reaches limit"
    "motion = limit"
  shows "reaches motion \<and> (\<forall> m. m = limit \<longrightarrow> reaches m)"
  using assms by blast

lemma opposite_tidal_motions_under_one_substantial_form_exclude_the_form_alone_as_a_complete_determination_of_their_direction:
  fixes ebb flood :: "'stage"
    and waterForm :: "'stage \<Rightarrow> 'form"
    and heading :: "'stage \<Rightarrow> 'direction"
  assumes "waterForm ebb = waterForm flood"
    "heading ebb \<noteq> heading flood"
  shows "ebb \<noteq> flood \<and> \<not> (\<forall> a b. waterForm a = waterForm b \<longrightarrow> heading a = heading b)"
  using assms by metis

lemma the_smiths_placing_iron_in_the_fire_explains_softening_through_a_proximate_bodily_cause:
  fixes smith fire :: "'agent"
    and iron :: "'body"
    and applies :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'body \<Rightarrow> bool"
    and softens mediates :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "applies smith fire iron"
    "softens fire iron"
    "\<forall> a b x. applies a b x \<longrightarrow> softens b x \<longrightarrow> mediates a x"
    "\<not> softens smith iron"
  shows "(mediates smith iron \<and> softens fire iron \<and> \<not> softens smith iron) \<and> smith \<noteq> fire"
  using assms by metis

lemma an_external_body_can_be_moved_through_the_souls_own_body_even_when_only_the_latter_lies_in_its_immediate_motor_range:
  fixes soul angel :: "'agent"
    and limb stone :: "'body"
    and joined direct indirect :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
    and contact :: "'body \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "direct soul limb"
    "\<not> joined soul stone"
    "\<forall> x. direct soul x \<longrightarrow> joined soul x"
    "contact limb stone"
    "\<forall> a x y. direct a x \<longrightarrow> contact x y \<longrightarrow> indirect a y"
    "direct angel stone"
  shows "(indirect soul stone \<and> \<not> direct soul stone \<and> direct angel stone) \<and> soul \<noteq> angel"
  using assms by metis

end
