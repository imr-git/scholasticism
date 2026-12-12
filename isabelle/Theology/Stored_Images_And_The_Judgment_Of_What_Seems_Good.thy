theory Stored_Images_And_The_Judgment_Of_What_Seems_Good
  imports Aquinas_SpiritualMinistry Suggesting_An_Object_And_Originating_Consent
begin

lemma the_intrinsic_principle_of_life_excludes_exterior_cooperation_only_if_the_intrinsic_principle_is_the_only_possible_contributor:
  fixes episode :: "'a"
    and outside :: "'c"
    and living :: "'a \<Rightarrow> bool"
    and internal contributes :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "living episode"
    "\<not> internal outside episode"
    "\<forall> a c. living a \<longrightarrow> contributes c a \<longrightarrow> internal c a"
  shows "\<not> contributes outside episode"
  using assms by blast

lemma an_intrinsic_power_of_digestion_can_exercise_its_own_activity_while_exterior_heat_helps_that_activity:
  fixes heat power :: "'c"
    and digestion :: "'a"
    and activates :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and completes helps :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "activates heat power"
    "completes power digestion"
    "\<forall> x y a. activates x y \<longrightarrow> completes y a \<longrightarrow> helps x a"
    "heat \<noteq> power"
  shows "(completes power digestion \<and> helps heat digestion) \<and> \<not> (\<forall> c. helps c digestion \<longrightarrow> c = power)"
proof -
 note r = an_external_inducement_can_act_through_an_internal_principle_without_replacing_that_principle[where external=heat and internal=power and act=digestion and moves=activates and completes=completes and influences=helps, OF assms]
 from r show ?thesis by blast
qed

lemma the_normal_sensory_origin_of_an_image_would_exclude_reactivation_without_present_sensation_if_every_such_reactivation_were_supernatural:
  fixes dream :: "'e"
    and seenNow recalledOutsideNature withinCreatedPower :: "'e \<Rightarrow> bool"
  assumes "\<not> seenNow dream"
    "\<forall> e. \<not> seenNow e \<longrightarrow> recalledOutsideNature e"
    "\<forall> e. recalledOutsideNature e \<longrightarrow> \<not> withinCreatedPower e"
  shows "\<not> withinCreatedPower dream"
  using assms by blast

lemma local_motion_of_an_existing_medium_can_be_admissible_to_a_created_spirit_on_aquinas_account_without_conferment_of_a_new_substantial_form:
  fixes change :: "'e"
    and changesPlace needsForm admissible recalled :: "'e \<Rightarrow> bool"
  assumes "changesPlace change"
    "\<forall> e. changesPlace e \<longrightarrow> \<not> needsForm e"
    "\<forall> e. changesPlace e \<longrightarrow> \<not> needsForm e \<longrightarrow> admissible e"
    "recalled change"
  shows "(recalled change \<and> admissible change \<and> \<not> needsForm change) \<and> \<not> (\<forall> e. recalled e \<longrightarrow> needsForm e)"
proof -
 note r = local_motion_changes_an_extrinsic_term_without_a_new_substantial_form[where relocation=change and changesPlace=changesPlace and requiresIntrinsicForm=needsForm and admissibleToSpirit=admissible, OF assms(1-3)]
 from r assms(1,2,4) show ?thesis by blast
qed

lemma denying_access_to_intellect_and_imagination_would_exclude_interior_inducement_if_the_two_exhausted_its_routes:
  fixes caseAct :: "'a"
    and inner intellect imagination :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. inner a \<longrightarrow> intellect a \<or> imagination a"
    "\<not> intellect caseAct \<and> \<not> imagination caseAct"
  shows "\<not> inner caseAct"
  using assms by blast

lemma the_sensory_origin_of_a_form_is_consistent_with_its_later_reappearance_without_the_same_external_object_present:
  fixes perception dream :: "'t"
    and presented represented stored :: "'t \<Rightarrow> bool"
  assumes "presented perception"
    "stored dream \<and> \<not> presented dream"
    "\<forall> t. stored t \<longrightarrow> represented t"
  shows "(presented perception \<and> represented dream \<and> \<not> presented dream) \<and> \<not> (\<forall> t. represented t \<longrightarrow> presented t)"
  using assms by blast

lemma the_possibility_of_temptation_without_a_visible_apparition_refutes_the_claim_that_every_temptation_occurs_only_through_such_an_apparition:
  fixes hidden :: "'a"
    and tempted visible inward :: "'a \<Rightarrow> bool"
  assumes "tempted hidden \<and> \<not> visible hidden"
    "\<forall> a. tempted a \<longrightarrow> visible a \<or> inward a"
  shows "(\<exists> a. tempted a \<and> inward a) \<and> \<not> (\<forall> a. tempted a \<longrightarrow> visible a)"
  using assms by blast

lemma reactivation_of_an_impression_and_its_coloring_by_a_passion_give_an_indirect_route_to_what_appears_good:
  fixes spirit :: "'c"
    and image :: "'f"
    and canMove canActivate :: "'c \<Rightarrow> 'f \<Rightarrow> bool"
    and embodied charged seemsGood :: "'f \<Rightarrow> bool"
  assumes "embodied image"
    "canMove spirit image"
    "\<forall> c f. embodied f \<longrightarrow> canMove c f \<longrightarrow> canActivate c f"
    "charged image"
    "\<forall> c f. canActivate c f \<longrightarrow> charged f \<longrightarrow> seemsGood f"
  shows "canActivate spirit image \<and> seemsGood image"
proof -
 note r = the_angelic_account_of_imagination_works_through_bodily_movement[where angel=spirit and image=image and canMoveMedium=canMove and canActivateImage=canActivate and dependsOnBodilyMotion=embodied, OF assms(1-3)]
 from r assms(4,5) show ?thesis by blast
qed

end
