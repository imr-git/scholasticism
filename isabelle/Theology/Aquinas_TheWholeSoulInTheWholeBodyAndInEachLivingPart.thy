theory Aquinas_TheWholeSoulInTheWholeBodyAndInEachLivingPart
  imports Aquinas_AFormItsInstrumentsAndTheHypothesisOfACelestialVehicle
begin

lemma a_local_source_of_motion_can_move_another_part_without_requiring_a_distinct_source_at_each_site:
  fixes center limb :: "'kind"
    and startsMotion moved :: "'kind \<Rightarrow> bool"
    and directs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "startsMotion center"
    "directs center limb"
    "\<forall> x y. startsMotion x \<longrightarrow> directs x y \<longrightarrow> moved y"
    "\<not> startsMotion limb"
  shows "(moved limb \<and> \<not> startsMotion limb) \<and> center \<noteq> limb \<and> \<not> (\<forall> p. moved p \<longrightarrow> startsMotion p)"
  using assms by metis

lemma requiring_every_recipient_to_be_a_complete_organic_body_would_exclude_incomplete_members:
  fixes whole finger :: "'kind"
    and organic part informed :: "'kind \<Rightarrow> bool"
  assumes "organic whole"
    "part finger \<and> \<not> organic finger"
    "\<forall> p. informed p \<longrightarrow> organic p"
  shows "(part finger \<and> \<not> informed finger) \<and> whole \<noteq> finger"
  using assms by metis

lemma the_whole_soul_in_the_eye_would_make_another_animal_only_if_its_presence_made_the_eye_an_adequate_body:
  fixes eye :: "'kind"
    and present adequate animal :: "'kind \<Rightarrow> bool"
  assumes "\<not> animal eye"
    "\<forall> x. present x \<longrightarrow> adequate x"
    "\<forall> x. adequate x \<longrightarrow> animal x"
  shows "\<not> adequate eye \<and> \<not> present eye"
  using assms by blast

lemma locating_every_founded_power_wherever_the_essence_is_present_would_place_sight_in_the_ear:
  fixes ear :: "'person"
    and sight :: "'kind"
    and founded :: "'kind \<Rightarrow> bool"
    and present :: "'person \<Rightarrow> bool"
    and organ :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "founded sight"
    "\<not> organ ear sight"
    "\<forall> p k. present p \<longrightarrow> founded k \<longrightarrow> organ p k"
  shows "\<not> present ear \<and> \<not> (\<forall> p. present p)"
  using assms by blast

lemma a_single_relation_of_immediate_dependence_would_exclude_the_observed_subordination_of_one_member_to_another:
  fixes lower upper :: "'kind"
    and immediate :: "'kind \<Rightarrow> bool"
    and uses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "uses lower upper"
    "\<forall> x y. immediate x \<longrightarrow> immediate y \<longrightarrow> \<not> uses x y"
  shows "\<not> (immediate lower \<and> immediate upper) \<and> \<not> (\<forall> p. immediate p)"
  using assms by blast

lemma augustines_touch_at_one_site_gives_the_whole_soul_a_perception_without_spreading_the_touch_to_every_living_part:
  fixes point elsewhere :: "'person"
    and impression :: "'kind"
    and whole :: "'person \<Rightarrow> bool"
    and occurs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perceived :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. whole p"
    "occurs point impression"
    "\<not> occurs elsewhere impression"
    "\<forall> p e. whole p \<longrightarrow> occurs p e \<longrightarrow> perceived e"
  shows "(whole point \<and> whole elsewhere) \<and> (perceived impression \<and> \<not> occurs elsewhere impression) \<and> point \<noteq> elsewhere"
  proof -
  note h = the_whole_soul_at_two_sites_and_a_local_impression_do_not_imply_two_independent_fields_of_angelic_action[where point=point and elsewhere=elsewhere and impression=impression and whole=whole and occurs=occurs and perceived=perceived, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_brick_retains_its_kind_after_an_arrangement_is_lost_but_a_hand_lacking_its_characteristic_operation_cannot_retain_its_living_kind:
  fixes brick hand :: "'kind"
    and retains capable formerName :: "'kind \<Rightarrow> bool"
  assumes "retains brick"
    "\<not> capable hand"
    "\<forall> x. retains x \<longrightarrow> x = hand \<longrightarrow> capable x"
    "formerName hand"
  shows "(retains brick \<and> \<not> retains hand) \<and> (formerName hand \<and> \<not> (\<forall> x. formerName x \<longrightarrow> retains x))"
  using assms by blast

lemma where_each_living_member_receives_its_being_from_the_one_form_that_form_is_present_in_every_member:
  fixes soul :: "'person"
    and member living :: "'kind \<Rightarrow> bool"
    and actualizes presentTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. member p \<longrightarrow> living p \<longrightarrow> actualizes soul p"
    "\<forall> f p. actualizes f p \<longrightarrow> presentTo f p"
  shows "\<forall> p. member p \<longrightarrow> living p \<longrightarrow> presentTo soul p"
  using assms by blast

lemma equal_whiteness_in_its_species_can_coexist_with_differences_in_area_and_in_the_effect_on_vision:
  fixes patch surface :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and area effect :: "'person \<Rightarrow> nat"
  assumes "species patch = species surface"
    "area patch < area surface"
    "effect patch < effect surface"
  shows "(species patch = species surface \<and> area patch \<noteq> area surface \<and> effect patch \<noteq> effect surface) \<and> \<not> (\<forall> x y. species x = species y \<longrightarrow> area x = area y \<and> effect x = effect y)"
  using assms by (metis less_irrefl)

lemma a_form_requiring_differentiated_organs_lacks_the_uniform_reception_needed_for_accidental_quantitative_division:
  fixes eye ear :: "'kind"
    and sees :: "'kind \<Rightarrow> bool"
    and divisibleForm :: "bool"
  assumes "sees eye \<and> \<not> sees ear"
    "divisibleForm \<longrightarrow> (\<forall> x y. sees x \<longleftrightarrow> sees y)"
  shows "\<not> divisibleForm \<and> eye \<noteq> ear"
  using assms by metis

lemma whole_presence_in_both_members_leaves_their_powers_unequally_effective:
  fixes first second :: "'kind"
    and whole :: "'kind \<Rightarrow> bool"
    and activity :: "'kind \<Rightarrow> nat"
  assumes "\<forall> p. whole p"
    "activity first < activity second"
  shows "(whole first \<and> whole second \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. whole x \<longrightarrow> whole y \<longrightarrow> activity x = activity y)"
  proof -
  note h = unequal_degrees_of_operation_in_two_members_are_compatible_with_the_whole_souls_presence_in_each[where first=first and second=second and whole=whole and activity=activity, OF assms]
  show ?thesis using h by blast
qed

lemma a_part_can_be_informed_through_its_order_to_the_organism_while_only_the_organism_is_the_primary_adequate_subject:
  fixes whole member :: "'kind"
    and primary informed :: "'kind \<Rightarrow> bool"
    and toward :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "primary whole"
    "toward member whole"
    "\<forall> p w. toward p w \<longrightarrow> primary w \<longrightarrow> informed p"
    "\<not> primary member"
  shows "(informed member \<and> \<not> primary member) \<and> whole \<noteq> member \<and> \<not> (\<forall> p. informed p \<longrightarrow> primary p)"
  using assms by metis

lemma aristotles_localized_source_of_motion_does_not_exclude_an_actualizing_form_from_the_limb_it_moves:
  fixes center limb :: "'kind"
    and source informed :: "'kind \<Rightarrow> bool"
    and moves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "source center \<and> moves center limb"
    "\<not> source limb"
    "informed limb"
  shows "(informed limb \<and> \<not> source limb) \<and> (moves center limb \<and> center \<noteq> limb) \<and> \<not> (\<forall> p. informed p \<longrightarrow> source p)"
  using assms by metis

lemma the_requirement_of_an_organic_body_can_apply_to_every_primary_subject_without_extending_to_every_informed_part:
  fixes member :: "'kind"
    and primary organic informed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. primary x \<longrightarrow> organic x"
    "informed member \<and> \<not> organic member"
  shows "(\<forall> x. primary x \<longrightarrow> organic x) \<and> \<not> primary member \<and> \<not> (\<forall> x. informed x \<longrightarrow> organic x)"
  using assms by blast

lemma a_living_eye_and_the_living_animal_differ_in_whether_they_are_the_adequate_body_of_that_soul:
  fixes eye animalBody :: "'kind"
    and informed adequate animal :: "'kind \<Rightarrow> bool"
  assumes "informed eye \<and> informed animalBody"
    "animal animalBody"
    "\<not> adequate eye"
    "\<forall> p. animal p \<longrightarrow> adequate p"
  shows "(informed eye \<and> \<not> animal eye) \<and> eye \<noteq> animalBody \<and> \<not> (\<forall> p. informed p \<longrightarrow> animal p)"
  using assms by metis

lemma sight_requires_its_proper_organ_while_intellect_exceeds_the_capacity_of_any_bodily_member:
  fixes eye ear :: "'person"
    and vision intellect :: "'kind"
    and living essence :: "'person \<Rightarrow> bool"
    and organ :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "living eye \<and> living ear"
    "\<forall> p. living p \<longrightarrow> essence p"
    "organ eye vision"
    "\<not> organ ear vision"
    "\<forall> p. \<not> organ p intellect"
  shows "(essence eye \<and> essence ear) \<and> \<not> (\<forall> p. living p \<longrightarrow> organ p vision) \<and> \<not> (\<exists> p. organ p intellect) \<and> vision \<noteq> intellect"
  proof -
  note h = whole_essence_in_a_part_does_not_require_every_power[where eye=eye and ear=ear and vision=vision and livingPart=living and essencePresent=essence and organFor=organ, OF assms(1-4)]
  show ?thesis using h assms by metis
qed

lemma the_rank_of_a_power_and_the_degree_of_service_to_one_power_give_two_distinct_ways_in_which_an_organ_can_be_principal:
  fixes first second third :: "'kind"
    and power service :: "'kind \<Rightarrow> nat"
    and superior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "power second < power first"
    "power third = power second"
    "service third < service second"
    "\<forall> x y. power y < power x \<longrightarrow> superior x y"
    "\<forall> x y. power x = power y \<longrightarrow> service y < service x \<longrightarrow> superior x y"
  shows "(superior first second \<and> superior second third) \<and> \<not> (\<forall> x y. superior x y \<longrightarrow> power y < power x)"
  proof -
  have h: "superior second third" using assms(2,3,5) by metis
  show ?thesis using h assms by (metis less_irrefl)
qed

end
