theory Aquinas_IlluminationAsAChangeAndTheHistoricalArgumentsAgainstItsBeingABody
  imports Aquinas_TheInitialMeaningAndExtendedUseOfLight
begin

lemma first_place_among_bodies_implies_that_light_is_a_body_only_when_the_subject_ranked_is_illumination_itself:
  fixes ranked illumination :: "'kind"
    and firstAmongBodies body :: "'kind \<Rightarrow> bool"
  assumes "firstAmongBodies ranked"
    "\<forall> x. firstAmongBodies x \<longrightarrow> body x"
    "ranked = illumination"
  shows "body illumination \<and> (\<not> body illumination \<longrightarrow> ranked \<noteq> illumination)"
  using assms by blast

lemma the_species_of_fire_example_would_classify_illumination_as_a_body_if_it_uses_the_same_sense_of_light:
  fixes light :: "'kind"
    and speciesOfFire fireKind body :: "'kind \<Rightarrow> bool"
  assumes "speciesOfFire light"
    "\<forall> x. speciesOfFire x \<longrightarrow> fireKind x"
    "\<forall> x. fireKind x \<longrightarrow> body x"
  shows "fireKind light \<and> body light"
  using assms by blast

lemma words_for_the_meeting_and_separation_of_rays_imply_that_rays_are_bodies_only_if_each_such_use_is_local_motion_of_a_subject:
  fixes ray :: "'kind"
    and reflected meets body :: "'kind \<Rightarrow> bool"
  assumes "reflected ray \<and> meets ray"
    "\<forall> x. reflected x \<or> meets x \<longrightarrow> body x"
  shows "body ray \<and> (\<not> body ray \<longrightarrow> \<not> (\<forall> x. reflected x \<or> meets x \<longrightarrow> body x))"
  using assms by blast

lemma illuminated_air_and_its_light_cannot_both_be_distinct_bodies_if_each_place_admits_only_one_natural_body:
  fixes air light :: "'person"
    and region :: "'kind"
    and occupies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and body :: "'person \<Rightarrow> bool"
  assumes "body air"
    "light \<noteq> air"
    "occupies light region \<and> occupies air region"
    "\<forall> a b r. body a \<longrightarrow> body b \<longrightarrow> occupies a r \<longrightarrow> occupies b r \<longrightarrow> a = b"
  shows "(occupies light region \<and> occupies air region \<and> body air) \<and> \<not> body light"
  proof -
  note n = light_and_air_in_a_common_place[where light=light and air=air and region=region and occupies=occupies and body=body, OF assms(1,2,3,4)]
  show ?thesis using n assms(1,3) by blast
qed

lemma two_contiguous_bodies_require_distinguishable_situations_which_identity_of_place_would_remove:
  fixes light air :: "'kind"
    and position :: "'kind \<Rightarrow> 'kind"
    and adjoining :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and body :: "'kind \<Rightarrow> bool"
  assumes "position light = position air"
    "body light \<longrightarrow> adjoining light air"
    "\<forall> x y. adjoining x y \<longrightarrow> position x \<noteq> position y"
  shows "\<not> adjoining light air \<and> \<not> body light"
  using assms by blast

lemma a_locally_moving_body_must_arrive_at_the_middle_before_the_end_and_so_cannot_illuminate_both_at_one_instant_under_that_model:
  fixes trajectory :: "'kind"
    and midTime endTime :: "'kind \<Rightarrow> nat"
    and localMotion :: "'kind \<Rightarrow> bool"
  assumes "\<forall> c. localMotion c \<longrightarrow> midTime c < endTime c"
    "midTime trajectory = endTime trajectory"
  shows "\<not> localMotion trajectory \<and> \<not> (\<exists> c. localMotion c \<and> midTime c = endTime c)"
  using assms by (metis less_irrefl)

lemma a_delay_too_small_for_an_observer_to_distinguish_can_still_be_strictly_positive:
  fixes delay threshold :: "nat"
    and detectable :: "nat \<Rightarrow> bool"
  assumes "0 < delay"
    "delay < threshold"
    "\<forall> d. detectable d \<longrightarrow> threshold \<le> d"
  shows "(delay \<noteq> 0 \<and> \<not> detectable delay) \<and> \<not> (\<forall> d. \<not> detectable d \<longrightarrow> d = 0)"
  proof -
  have n: "\<not> detectable delay" using assms(2,3) by (meson not_le)
  have d: "delay \<noteq> 0" using assms(1) by simp
  show ?thesis using n d by blast
qed

lemma illumination_in_different_directions_is_incompatible_with_one_unique_natural_direction_of_a_locally_translated_body:
  fixes first second :: "'kind"
    and reached :: "'kind \<Rightarrow> bool"
    and naturalBodilyCourse :: "bool"
  assumes "reached first \<and> reached second \<and> first \<noteq> second"
    "naturalBodilyCourse \<longrightarrow> (\<forall> x y. reached x \<longrightarrow> reached y \<longrightarrow> x = y)"
  shows "\<not> naturalBodilyCourse \<and> (\<exists> x y. reached x \<and> reached y \<and> x \<noteq> y)"
  using assms by blast

lemma material_corruption_would_require_a_successor_form_for_the_supposed_body_of_light_when_the_medium_grows_dark:
  fixes light darkness :: "'kind"
    and successor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and corporealCorruption body :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. corporealCorruption x \<longrightarrow> (\<exists> y. successor x y \<and> body y)"
    "\<forall> y. successor light y \<longrightarrow> y = darkness"
    "\<not> body darkness"
  shows "\<not> corporealCorruption light"
  using assms by blast

lemma screening_a_candle_excludes_the_recollection_of_a_conserved_body_of_light_if_recollection_would_increase_nearby_brightness:
  fixes before after :: "nat"
    and gathered darkRoom :: "bool"
  assumes "darkRoom"
    "gathered \<longrightarrow> before < after"
    "after \<le> before"
  shows "(darkRoom \<and> \<not> gathered) \<and> \<not> (darkRoom \<longrightarrow> gathered)"
  using assms by (meson not_le_imp_less leD)

lemma the_fire_ranked_first_among_elements_and_the_light_present_in_air_are_distinct_referents_for_the_same_name:
  fixes fire illumination :: "'kind"
    and body calledLight :: "'kind \<Rightarrow> bool"
  assumes "body fire \<and> calledLight fire"
    "calledLight illumination \<and> \<not> body illumination"
  shows "(calledLight fire \<and> calledLight illumination \<and> fire \<noteq> illumination) \<and> \<not> (\<forall> x. calledLight x \<longrightarrow> body x)"
  using assms by blast

lemma a_dialectical_example_concerning_fire_does_not_override_a_different_physical_account_of_illumination:
  fixes dialectic inquiry :: "'kind"
    and usesAsPlausible affirmsBody :: "'kind \<Rightarrow> bool"
  assumes "usesAsPlausible dialectic"
    "\<not> affirmsBody inquiry"
  shows "(usesAsPlausible dialectic \<and> \<not> affirmsBody inquiry) \<and> \<not> (\<forall> x y. usesAsPlausible x \<longrightarrow> affirmsBody y)"
  using assms by blast

lemma a_term_applied_first_to_change_of_place_can_describe_an_alteration_without_making_the_change_locally_bodily:
  fixes heating :: "'kind"
    and alteration usesLocalTerm isTranslation :: "'kind \<Rightarrow> bool"
  assumes "alteration heating \<and> usesLocalTerm heating"
    "\<forall> x. alteration x \<longrightarrow> \<not> isTranslation x"
  shows "(usesLocalTerm heating \<and> \<not> isTranslation heating) \<and> \<not> (\<forall> x. usesLocalTerm x \<longrightarrow> isTranslation x)"
  using assms by blast

end
