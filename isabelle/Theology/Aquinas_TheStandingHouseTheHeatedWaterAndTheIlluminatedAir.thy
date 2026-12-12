theory Aquinas_TheStandingHouseTheHeatedWaterAndTheIlluminatedAir
  imports Aquinas_TheGoodSoughtInAnActOfResistance
begin

lemma an_indestructible_form_has_no_intrinsic_principle_of_corruption_under_the_objectors_exhaustion_of_form_and_matter:
  fixes separate fixed :: "'subject"
    and inForm inMatter corruptible needsCause :: "'subject \<Rightarrow> bool"
  assumes "\<not> inForm separate \<and> \<not> inForm fixed"
    "\<not> inMatter separate \<and> \<not> inMatter fixed"
    "\<forall> s. corruptible s \<longrightarrow> inForm s \<or> inMatter s"
    "needsCause separate"
  shows "(\<not> corruptible separate \<and> \<not> corruptible fixed) \<and> \<not> (\<forall> s. needsCause s \<longrightarrow> corruptible s)"
  using assms by blast

lemma a_house_standing_after_the_builder_departs_and_water_remaining_warm_for_a_time_refute_the_immediate_disappearance_of_every_produced_effect:
  fixes house heat :: "'effect"
    and produced agentActive remains :: "'effect \<Rightarrow> bool"
  assumes "produced house \<and> \<not> agentActive house \<and> remains house"
    "produced heat \<and> \<not> agentActive heat \<and> remains heat"
  shows "(\<exists> e. produced e \<and> remains e \<and> \<not> agentActive e) \<and> \<not> (\<forall> e. produced e \<longrightarrow> \<not> agentActive e \<longrightarrow> \<not> remains e)"
  using assms by blast

lemma absence_of_a_natural_destroyer_excludes_destruction_by_a_contrary_without_establishing_independence_of_a_sustaining_cause:
  fixes spirit :: "'subject"
    and corrupts :: "'agent \<Rightarrow> 'subject \<Rightarrow> bool"
    and destroyed dependent :: "'subject \<Rightarrow> bool"
  assumes "\<forall> a. \<not> corrupts a spirit"
    "\<forall> s. destroyed s \<longrightarrow> (\<exists> a. corrupts a s)"
    "dependent spirit"
  shows "(\<not> destroyed spirit \<and> dependent spirit) \<and> \<not> (\<forall> s. dependent s \<longrightarrow> destroyed s)"
  using assms by blast

lemma the_objection_from_an_ever_growing_effect_requires_every_efficacious_act_of_conservation_to_add_a_new_item:
  fixes prior afterward :: "'stage"
    and additions :: "'stage \<Rightarrow> nat"
    and efficacious :: "'stage \<Rightarrow> bool"
  assumes "additions afterward = additions prior"
    "efficacious afterward \<longrightarrow> additions prior < additions afterward"
  shows "\<not> efficacious afterward"
  using assms by auto

lemma the_sons_upholding_all_things_in_hebrews_grounds_a_claim_about_present_support_in_addition_to_the_claim_about_making_the_ages:
  fixes creature :: "'thing"
    and making present :: "'stage"
    and made sustained :: "'thing \<Rightarrow> 'stage \<Rightarrow> bool"
    and existing :: "'thing \<Rightarrow> bool"
  assumes "made creature making"
    "existing creature"
    "\<forall> x. existing x \<longrightarrow> sustained x present"
  shows "(made creature making \<and> sustained creature present) \<and> \<not> (\<exists> x. existing x \<and> \<not> sustained x present)"
  using assms by blast

lemma a_guardian_prevents_a_childs_fall_into_fire_while_a_creature_with_no_natural_destroyer_still_needs_direct_support:
  fixes child incorruptible :: "'thing"
    and endangered safeguarded participates existsNow dependsNow active :: "'thing \<Rightarrow> bool"
  assumes "endangered child \<and> safeguarded child"
    "\<not> endangered incorruptible"
    "participates incorruptible"
    "existsNow incorruptible"
    "\<forall> x. participates x \<longrightarrow> existsNow x \<longrightarrow> dependsNow x"
    "\<forall> x. dependsNow x \<longrightarrow> active x"
  shows "(endangered child \<and> safeguarded child) \<and> (active incorruptible \<and> \<not> endangered incorruptible) \<and> \<not> (\<forall> x. active x \<longrightarrow> endangered x)"
  using participated_existence_requires_continued_causation[where creature=incorruptible and participates=participates and existsNow=existsNow and dependsNow=dependsNow and sourceActive=active, OF assms(3,4,5,6)] assms(1,2) by blast

lemma lombards_reading_of_augustines_standing_house_separates_the_end_of_building_from_the_continuance_of_created_being:
  fixes creature house :: "'thing"
    and seventh :: "'stage"
    and subsists sustained established attended :: "'thing \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "subsists creature seventh"
    "\<forall> k t. subsists k t \<longrightarrow> sustained k t"
    "\<forall> k. \<not> established k seventh"
    "subsists house seventh"
    "\<not> attended house seventh"
  shows "(sustained creature seventh \<and> \<not> established creature seventh) \<and> (subsists house seventh \<and> \<not> attended house seventh) \<and> \<not> (\<forall> k. \<not> sustained k seventh)"
  using the_builders_departure_from_a_standing_house_does_not_model_the_creators_withdrawal_from_a_subsisting_creature[where creature=creature and house=house and seventh=seventh and subsists=subsists and sustained=sustained and established=established and attendedByBuilder=attended, OF assms] by blast

lemma causing_this_subject_to_acquire_a_form_does_not_make_the_generator_the_cause_of_the_common_form_as_such:
  fixes parent child :: "'bearer"
    and sharesForm :: "'bearer \<Rightarrow> bool"
    and givesForm :: "'bearer \<Rightarrow> 'bearer \<Rightarrow> bool"
  assumes "sharesForm parent \<and> sharesForm child"
    "givesForm parent child"
    "\<not> givesForm parent parent"
  shows "(givesForm parent child \<and> sharesForm child) \<and> \<not> (\<forall> x. sharesForm x \<longrightarrow> givesForm parent x)"
  using assms by blast

lemma a_residual_heat_and_an_illumination_lost_with_the_source_distinguish_two_ways_a_subject_can_receive_a_quality:
  fixes converted warm lit :: "'state"
    and soon later quality :: "'state \<Rightarrow> bool"
  assumes "soon converted \<and> later converted"
    "soon warm \<and> \<not> later warm"
    "quality lit \<and> \<not> soon lit"
  shows "(converted \<noteq> warm \<and> warm \<noteq> lit \<and> converted \<noteq> lit) \<and> \<not> (\<forall> x. quality x \<longrightarrow> soon x)"
  using a_temporary_residue_of_heat_and_the_immediate_loss_of_light_express_different_degrees_of_dependence_on_the_agent[where converted=converted and warmed=warm and lit=lit and soon=soon and later=later and countsAsQuality=quality, OF assms] .

lemma the_soul_illuminated_by_god_and_the_creature_sustained_in_being_give_two_distinct_applications_of_augustines_luminous_air:
  fixes human :: "'person"
    and dim :: "'stage"
    and existsAt sustained illuminated enlightened :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "existsAt human dim"
    "\<not> enlightened human dim"
    "\<forall> p t. existsAt p t \<longrightarrow> sustained p t"
    "\<forall> p t. illuminated p t \<longrightarrow> enlightened p t"
  shows "(sustained human dim \<and> \<not> illuminated human dim) \<and> \<not> (\<forall> p t. existsAt p t \<longrightarrow> illuminated p t)"
  using assms by blast

lemma job_can_call_god_alone_immutable_in_his_own_being_while_the_creatures_listed_by_gregory_really_exist_through_a_sustaining_cause:
  fixes god creature :: "'being"
    and existsAt underived sustained :: "'being \<Rightarrow> bool"
  assumes "existsAt god \<and> existsAt creature"
    "creature \<noteq> god"
    "\<forall> x. underived x \<longrightarrow> x = god"
    "\<forall> x. existsAt x \<longrightarrow> \<not> underived x \<longrightarrow> sustained x"
  shows "(existsAt creature \<and> \<not> underived creature \<and> sustained creature) \<and> \<not> (\<forall> x. existsAt x \<longrightarrow> x = god)"
  using assms by blast

lemma a_form_necessarily_followed_by_existence_on_the_supposition_of_influx_does_not_make_the_influx_itself_intrinsically_necessary:
  fixes withSource withdrawn :: "'case"
    and form influx existsAt :: "'case \<Rightarrow> bool"
  assumes "\<forall> c. form c \<longrightarrow> influx c \<longrightarrow> existsAt c"
    "form withSource \<and> influx withSource"
    "\<not> influx withdrawn"
    "\<forall> c. existsAt c \<longrightarrow> influx c"
  shows "(existsAt withSource \<and> \<not> existsAt withdrawn) \<and> \<not> (\<forall> c. existsAt c)"
  using assms by blast

lemma granting_a_created_effect_independence_of_the_very_source_of_its_existence_would_remove_the_presupposition_that_it_is_that_sources_effect:
  fixes creature :: "'thing"
    and givenBeing persists unsupported :: "'thing \<Rightarrow> bool"
  assumes "givenBeing creature"
    "\<forall> x. givenBeing x \<longrightarrow> persists x \<longrightarrow> \<not> unsupported x"
  shows "\<not> (persists creature \<and> unsupported creature)"
  using assms by blast

lemma incorruptibility_removes_the_need_for_a_guard_against_a_contrary_while_leaving_the_question_of_direct_support_open:
  fixes spirit :: "'thing"
    and threat needsGuard receivesBeing :: "'thing \<Rightarrow> bool"
  assumes "\<not> threat spirit"
    "\<forall> x. needsGuard x \<longrightarrow> threat x"
    "receivesBeing spirit"
  shows "(\<not> needsGuard spirit \<and> receivesBeing spirit) \<and> \<not> (\<forall> x. receivesBeing x \<longrightarrow> needsGuard x)"
  using assms by blast

lemma two_times_at_which_a_creature_receives_the_same_gift_of_being_do_not_require_two_giving_acts:
  fixes first later :: "'stage"
    and giving :: "'act"
    and receivedFrom :: "'stage \<Rightarrow> 'act"
  assumes "first \<noteq> later"
    "receivedFrom first = giving \<and> receivedFrom later = giving"
  shows "receivedFrom first = receivedFrom later \<and> \<not> (\<forall> t u. receivedFrom t = receivedFrom u \<longrightarrow> t = u)"
  using assms by metis

end
