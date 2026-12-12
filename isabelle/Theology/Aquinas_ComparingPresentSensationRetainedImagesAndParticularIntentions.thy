theory Aquinas_ComparingPresentSensationRetainedImagesAndParticularIntentions
  imports Aquinas_FiveExternalSensesAndTheReceptionOfSensibleForm
begin

lemma a_generic_common_sense_would_include_sight_among_its_instances_and_could_not_be_coordinate_with_sight:
  fixes vision :: "'kind"
    and visual generic :: "'kind \<Rightarrow> bool"
  assumes "visual vision"
    "\<forall> x. visual x \<longrightarrow> generic x"
  shows "(\<exists> x. visual x \<and> generic x) \<and> \<not> (\<forall> x. visual x \<longrightarrow> \<not> generic x)"
  using assms by blast

lemma the_nearness_of_seeing_to_sight_would_make_seeing_visible_only_with_a_monotonic_rule_for_access_to_objects:
  fixes color seeing :: "'kind"
    and distance :: "'kind \<Rightarrow> nat"
    and visible :: "'kind \<Rightarrow> bool"
  assumes "visible color"
    "distance seeing < distance color"
    "\<forall> x y. distance x < distance y \<longrightarrow> visible y \<longrightarrow> visible x"
  shows "visible seeing \<and> seeing \<noteq> color"
  using assms by (metis less_irrefl)

lemma assigning_memory_and_imagination_to_primary_sensation_excludes_further_powers_only_if_every_dependent_operation_is_identical_with_its_source:
  fixes primarySense image memory :: "'kind"
    and depends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "depends image primarySense \<and> depends memory primarySense"
    "\<forall> x y. depends x y \<longrightarrow> x = y"
  shows "image = memory \<and> image = primarySense"
  using assms by metis

lemma losing_a_sense_can_remove_a_route_to_knowledge_without_showing_that_every_item_known_is_an_object_of_that_sense:
  fixes percept significance :: "'kind"
    and sensible learned :: "'kind \<Rightarrow> bool"
    and drawsOn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sensible percept"
    "learned significance \<and> \<not> sensible significance"
    "drawsOn significance percept"
  shows "(\<exists> x y. learned x \<and> drawsOn x y \<and> sensible y \<and> \<not> sensible x) \<and> \<not> (\<forall> x. learned x \<longrightarrow> sensible x)"
  using assms by blast

lemma the_objection_splits_human_cogitation_from_estimation_if_every_equal_or_greater_difference_of_operation_splits_its_power:
  fixes estimation imagination comparison memory recollection :: "'kind"
    and distance :: "'kind \<Rightarrow> 'kind \<Rightarrow> nat"
    and power :: "'kind \<Rightarrow> 'kind"
  assumes "power estimation \<noteq> power imagination"
    "distance estimation imagination \<le> distance comparison estimation \<and> distance estimation imagination \<le> distance recollection memory"
    "\<forall> x y. power estimation \<noteq> power imagination \<longrightarrow> distance estimation imagination \<le> distance x y \<longrightarrow> power x \<noteq> power y"
  shows "power comparison \<noteq> power estimation \<and> power recollection \<noteq> power memory"
  using assms by blast

lemma the_three_modes_of_vision_would_exclude_further_interior_powers_only_if_one_mode_always_meant_one_power:
  fixes recall picture :: "'person"
    and mode :: "'person \<Rightarrow> 'kind"
    and source :: "'person \<Rightarrow> 'kind"
  assumes "mode recall = mode picture"
    "source recall \<noteq> source picture"
  shows "(\<exists> x y. mode x = mode y \<and> source x \<noteq> source y) \<and> \<not> (\<forall> x y. mode x = mode y \<longrightarrow> source x = source y)"
  using assms by blast

lemma avicenna_distinguishes_reception_and_retention_from_composition_even_when_the_material_for_a_new_image_was_already_stored:
  fixes first second composite :: "'kind"
    and retained produced :: "'kind \<Rightarrow> bool"
    and joins :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind"
  assumes "retained first \<and> retained second"
    "joins first second = composite \<and> produced composite"
    "\<not> retained composite"
  shows "(composite \<noteq> first \<and> composite \<noteq> second \<and> produced (joins first second)) \<and> \<not> (\<forall> x y. retained x \<longrightarrow> retained y \<longrightarrow> retained (joins x y))"
  using assms by metis

lemma an_animal_searching_for_absent_food_requires_a_retained_representation_that_current_contact_does_not_supply:
  fixes animal :: "'person"
    and food :: "'kind"
    and pursues present represented retains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "pursues animal food"
    "\<not> present animal food"
    "\<forall> x y. pursues x y \<longrightarrow> represented x y"
    "\<forall> x y. represented x y \<longrightarrow> \<not> present x y \<longrightarrow> retains x y"
  shows "(represented animal food \<and> retains animal food) \<and> \<not> (\<forall> x y. pursues x y \<longrightarrow> present x y)"
  proof -
  have h: "retains animal food" using pursuing_an_absent_object_requires_more_than_current_sensation[where animal=animal and food=food and pursues=pursues and present=present and represented=represented and retains=retains] assms by blast
  show ?thesis using h assms by blast
qed

lemma easy_reception_and_durable_retention_can_vary_in_opposite_directions_in_different_substrates:
  fixes damp dry :: "'kind"
    and ease duration :: "'kind \<Rightarrow> nat"
  assumes "ease dry < ease damp"
    "duration damp < duration dry"
  shows "(damp \<noteq> dry \<and> \<not> (\<forall> x y. ease x < ease y \<longrightarrow> duration x \<le> duration y)) \<and> \<not> (\<forall> x y. duration x < duration y \<longrightarrow> ease x \<le> ease y)"
  using assms by (metis less_irrefl not_le)

lemma the_sheep_fleeing_a_wolf_and_the_bird_collecting_straw_require_different_practical_significances_beyond_sensory_pleasantness:
  fixes wolf straw :: "'kind"
    and avoids pursues disagreeable pleasant harmful useful :: "'kind \<Rightarrow> bool"
  assumes "avoids wolf \<and> harmful wolf \<and> \<not> disagreeable wolf"
    "pursues straw \<and> useful straw \<and> \<not> pleasant straw"
  shows "(harmful wolf \<and> useful straw) \<and> \<not> (\<forall> x. avoids x \<longrightarrow> disagreeable x) \<and> \<not> (\<forall> x. pursues x \<longrightarrow> pleasant x)"
  using assms by blast

lemma the_four_internal_offices_are_distinguished_by_what_is_apprehended_and_by_whether_it_is_received_or_kept:
  fixes common image estimation memory :: "'person"
    and form kept :: "'person \<Rightarrow> bool"
  assumes "form common \<and> \<not> kept common"
    "form image \<and> kept image"
    "\<not> form estimation \<and> \<not> kept estimation"
    "\<not> form memory \<and> kept memory"
  shows "(common \<noteq> image \<and> common \<noteq> estimation \<and> common \<noteq> memory) \<and> (image \<noteq> estimation \<and> image \<noteq> memory \<and> estimation \<noteq> memory)"
  using assms by metis

lemma the_gold_and_the_mountain_can_be_recombined_in_imagination_without_any_prior_sighting_of_a_golden_mountain:
  fixes gold mountain composite :: "'kind"
    and saw pictured :: "'kind \<Rightarrow> bool"
    and joins :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind"
  assumes "saw gold \<and> saw mountain"
    "\<forall> x. saw x \<longrightarrow> pictured x"
    "\<forall> x y. pictured x \<longrightarrow> pictured y \<longrightarrow> pictured (joins x y)"
    "joins gold mountain = composite"
    "\<not> saw composite"
  shows "(pictured composite \<and> \<not> saw composite) \<and> \<not> (\<forall> x. pictured x \<longrightarrow> saw x)"
  using assms by metis

lemma spontaneous_recall_and_an_ordered_search_that_recovers_an_event_supply_different_ways_to_a_particular_past_object:
  fixes beginning clue event :: "'kind"
    and recalls :: "'kind \<Rightarrow> bool"
    and leadsTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "recalls beginning"
    "leadsTo beginning clue \<and> leadsTo clue event"
    "\<forall> x y. recalls x \<longrightarrow> leadsTo x y \<longrightarrow> recalls y"
  shows "recalls clue \<and> recalls event \<and> (\<exists> x. leadsTo beginning x \<and> leadsTo x event)"
  using assms by blast

lemma one_root_of_sight_and_hearing_can_be_distinct_from_both_powers_that_depend_on_it:
  fixes root sight hearing :: "'kind"
    and depends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "depends sight root \<and> depends hearing root"
    "\<forall> x. \<not> depends x x"
  shows "(root \<noteq> sight \<and> root \<noteq> hearing) \<and> (\<exists> r. depends sight r \<and> depends hearing r)"
  using assms by metis

lemma neither_sight_nor_taste_can_compare_white_with_sweet_when_comparison_requires_both_objects:
  fixes sight taste common :: "'person"
    and white sweet :: "'kind"
    and gets :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and compares :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> gets sight sweet \<and> \<not> gets taste white"
    "gets common white \<and> gets common sweet"
    "\<forall> s x y. compares s x y \<longrightarrow> gets s x \<and> gets s y"
  shows "(\<not> compares sight white sweet \<and> \<not> compares taste white sweet) \<and> (gets common white \<and> gets common sweet)"
  using assms by blast

lemma perceiving_the_act_of_seeing_requires_reception_beyond_sights_proper_object_on_aquinass_account:
  fixes sight common :: "'person"
    and color seeing :: "'kind"
    and receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receives sight color"
    "\<not> receives sight seeing"
    "receives sight color \<longrightarrow> receives common seeing"
  shows "(receives common seeing \<and> common \<noteq> sight) \<and> \<not> (\<forall> x. receives common x \<longrightarrow> receives sight x)"
  using assms by metis

lemma being_an_affection_of_the_primary_sensitive_principle_is_compatible_with_a_distinct_proximate_power_of_the_same_soul:
  fixes soul primarySense image :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'kind"
    and mediates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bearer primarySense = soul"
    "bearer image = soul"
    "mediates primarySense image"
    "soul \<noteq> primarySense"
    "\<forall> x. \<not> mediates x x"
  shows "(bearer primarySense = bearer image \<and> mediates primarySense image) \<and> primarySense \<noteq> image"
  proof -
  have h: "bearer image = bearer primarySense \<and> mediates primarySense image" using surface_and_color_can_have_one_substantial_subject_while_the_surface_mediates_the_reception_of_color[where body=soul and surface=primarySense and color=image and bearer=bearer and mediates=mediates] assms by blast
  show ?thesis using h assms by metis
qed

lemma beginning_from_sense_in_encountering_a_wolf_need_not_make_harmfulness_a_proper_stimulus_of_an_external_sense:
  fixes shape danger :: "'kind"
    and visible estimated :: "'kind \<Rightarrow> bool"
    and promptedBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "visible shape"
    "estimated danger \<and> \<not> visible danger"
    "promptedBy danger shape"
  shows "(shape \<noteq> danger \<and> promptedBy danger shape \<and> estimated danger) \<and> \<not> (\<forall> x y. promptedBy x y \<longrightarrow> visible y \<longrightarrow> visible x)"
  using assms by metis

lemma sharing_a_type_of_particular_apprehension_is_compatible_with_distinct_modes_in_instinct_and_rationally_assisted_comparison:
  fixes estimate comparison :: "'person"
    and faculty :: "'person \<Rightarrow> 'kind"
    and reflective :: "'person \<Rightarrow> bool"
  assumes "faculty estimate = faculty comparison"
    "\<not> reflective estimate"
    "reflective comparison"
  shows "(estimate \<noteq> comparison \<and> faculty estimate = faculty comparison) \<and> \<not> (\<forall> x y. faculty x = faculty y \<longrightarrow> (reflective x \<longleftrightarrow> reflective y))"
  using assms by metis

lemma the_shared_class_of_apprehending_bodily_likenesses_does_not_turn_all_such_acts_into_one_proximate_operation:
  fixes letters neighbor love stored compared :: "'kind"
    and presentToEye pictured understood :: "'kind \<Rightarrow> bool"
    and operation :: "'kind \<Rightarrow> nat"
  assumes "presentToEye letters"
    "\<not> presentToEye neighbor \<and> pictured neighbor"
    "understood love \<and> \<not> pictured love"
    "pictured stored \<and> pictured compared"
    "operation stored \<noteq> operation compared"
  shows "(neighbor \<noteq> love \<and> (\<exists> x. pictured x \<and> \<not> presentToEye x)) \<and> \<not> (\<forall> x y. pictured x \<longrightarrow> pictured y \<longrightarrow> operation x = operation y)"
  proof -
  have h: "neighbor \<noteq> love \<and> (\<exists>x. pictured x \<and> \<not> presentToEye x)" using an_absent_neighbour_imagined_and_the_love_grasped_in_a_command_exhibit_two_kinds_of_object_beyond_present_visual_stimuli[where letters=letters and neighbor=neighbor and love=love and presentToEye=presentToEye and pictured=pictured and understood=understood] assms by blast
  show ?thesis using h assms by blast
qed

end
