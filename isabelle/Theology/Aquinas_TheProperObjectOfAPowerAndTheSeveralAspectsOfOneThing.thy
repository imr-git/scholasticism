theory Aquinas_TheProperObjectOfAPowerAndTheSeveralAspectsOfOneThing
  imports Aquinas_DifferentCapacitiesAndDifferentWaysOfAttainingAnEnd
begin

lemma temporal_posteriority_and_externality_would_exclude_acts_and_objects_only_under_a_single_criterion_for_definition:
  fixes act obj :: "'kind"
    and after external determines :: "'kind \<Rightarrow> bool"
  assumes "after act"
    "external obj"
    "\<forall> x. determines x \<longrightarrow> \<not> after x \<and> \<not> external x"
  shows "\<not> determines act \<and> \<not> determines obj"
  using assms by blast

lemma white_and_black_sensed_by_one_power_rule_out_a_different_power_for_every_pair_of_contraries:
  fixes sight taste :: "'person"
    and white black sweet bitter :: "'kind"
    and senses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "senses sight white \<and> senses sight black"
    "senses taste sweet \<and> senses taste bitter"
    "opposed white black \<and> opposed sweet bitter"
  shows "(\<exists> p x y. opposed x y \<and> senses p x \<and> senses p y) \<and> \<not> (\<forall> p x y. opposed x y \<longrightarrow> senses p x \<longrightarrow> \<not> senses p y)"
  using assms by blast

lemma the_same_desired_and_known_thing_rules_out_unique_assignment_of_a_power_to_each_material_object:
  fixes knower appetitive :: "'person"
    and thing :: "'kind"
    and reaches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reaches knower thing"
    "reaches appetitive thing"
    "knower \<noteq> appetitive"
  shows "(\<exists> x. reaches knower x \<and> reaches appetitive x) \<and> \<not> (\<forall> x p q. reaches p x \<longrightarrow> reaches q x \<longrightarrow> p = q)"
  using assms by blast

lemma the_common_sense_refutes_a_rule_separating_colour_and_sound_at_every_level_of_sensation:
  fixes sight hearing common :: "'person"
    and color sound :: "'kind"
    and reaches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reaches sight color \<and> \<not> reaches sight sound \<and> reaches hearing sound"
    "reaches common color \<and> reaches common sound"
  shows "(sight \<noteq> common \<and> sight \<noteq> hearing) \<and> \<not> (\<forall> p. reaches p color \<longrightarrow> \<not> reaches p sound)"
  using assms by metis

lemma priority_of_objects_over_acts_and_of_acts_over_powers_gives_the_order_of_explanation_without_a_date_of_exercise:
  fixes obj exercise faculty :: "'kind"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "earlier obj exercise"
    "earlier exercise faculty"
    "\<forall> x y z. earlier x y \<longrightarrow> earlier y z \<longrightarrow> earlier x z"
    "\<forall> x. \<not> earlier x x"
  shows "earlier obj faculty \<and> obj \<noteq> faculty \<and> exercise \<noteq> faculty"
  using assms by metis

lemma the_passive_senses_of_color_and_sound_differ_by_the_proper_character_of_the_stimulus:
  fixes sight hearing :: "'person"
    and color sound :: "'kind"
    and obj :: "'person \<Rightarrow> 'kind"
    and available :: "'kind \<Rightarrow> bool"
  assumes "obj sight = color"
    "obj hearing = sound"
    "color \<noteq> sound"
    "available color \<and> available sound"
  shows "(sight \<noteq> hearing \<and> available (obj sight) \<and> available (obj hearing)) \<and> obj sight \<noteq> obj hearing"
  proof -
  note d = formal_objects_distinguish_sight_and_hearing[where sight=sight and hearing=hearing and color=color and sound=sound and formalObject=obj, OF assms(1-3)]
  show ?thesis using d assms by simp
qed

lemma an_active_power_can_be_specified_by_the_end_of_growth_or_by_the_opposed_end_of_a_change:
  fixes heating cooling :: "'person"
    and patient hot cold :: "'kind"
    and subject target :: "'person \<Rightarrow> 'kind"
  assumes "subject heating = patient \<and> subject cooling = patient"
    "target heating = hot \<and> target cooling = cold"
    "hot \<noteq> cold"
  shows "(subject heating = subject cooling \<and> target heating \<noteq> target cooling) \<and> heating \<noteq> cooling"
  using assms by metis

lemma different_sizes_and_acquired_skills_of_colored_subjects_need_not_specify_different_acts_of_sight:
  fixes musician grammarian :: "'person"
    and visibleKind skill :: "'person \<Rightarrow> 'kind"
    and sightOf :: "'person \<Rightarrow> 'kind"
  assumes "visibleKind musician = visibleKind grammarian"
    "skill musician \<noteq> skill grammarian"
    "\<forall> x y. visibleKind x = visibleKind y \<longrightarrow> sightOf x = sightOf y"
  shows "(sightOf musician = sightOf grammarian \<and> skill musician \<noteq> skill grammarian) \<and> \<not> (\<forall> x y. skill x \<noteq> skill y \<longrightarrow> sightOf x \<noteq> sightOf y)"
  using assms by blast

lemma the_power_may_be_earlier_in_time_while_the_act_is_earlier_in_the_account_of_its_purpose:
  fixes power act :: "'kind"
    and time explanation :: "'kind \<Rightarrow> nat"
  assumes "time power < time act"
    "explanation act < explanation power"
  shows "(time power < time act \<and> explanation act < explanation power) \<and> \<not> (\<forall> x y. time x < time y \<longrightarrow> explanation x < explanation y)"
  using assms by (metis less_asym)

lemma white_and_black_have_one_formal_sensory_object_even_though_their_opposed_determinations_differ:
  fixes white black :: "'person"
    and color :: "'kind"
    and aspect faculty :: "'person \<Rightarrow> 'kind"
  assumes "aspect white = color \<and> aspect black = color"
    "white \<noteq> black"
    "\<forall> x y. aspect x = aspect y \<longrightarrow> faculty x = faculty y"
  shows "(white \<noteq> black \<and> faculty white = faculty black) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> faculty x \<noteq> faculty y)"
  using assms by metis

lemma knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects:
  fixes knowledge desire :: "'person"
    and fruit :: "'kind"
    and material aspect :: "'person \<Rightarrow> 'kind"
  assumes "material knowledge = fruit \<and> material desire = fruit"
    "aspect knowledge \<noteq> aspect desire"
  shows "(material knowledge = material desire \<and> knowledge \<noteq> desire) \<and> \<not> (\<forall> x y. material x = material y \<longrightarrow> aspect x = aspect y)"
  using assms by metis

lemma a_more_general_character_of_sensible_quality_can_take_color_and_sound_together_while_the_special_senses_distinguish_them:
  fixes color sound :: "'person"
    and broader special :: "'person \<Rightarrow> 'kind"
  assumes "broader color = broader sound"
    "special color \<noteq> special sound"
  shows "(broader color = broader sound \<and> special color \<noteq> special sound) \<and> \<not> (\<forall> x y. broader x = broader y \<longrightarrow> special x = special y)"
  using assms by blast

end
