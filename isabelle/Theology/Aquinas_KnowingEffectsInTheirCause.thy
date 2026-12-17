theory Aquinas_KnowingEffectsInTheirCause
  imports Aquinas_TheMeasureOfSelfKnowledgeAndItsAct
begin

lemma the_objection_moves_from_no_exterior_exemplar_to_no_exterior_object:
  fixes god creature :: "'person"
    and knows outside :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "outside creature god"
    "\<forall> x. outside x god \<longrightarrow> \<not> knows god x"
  shows "\<not> knows god creature"
  using assms by auto

lemma the_objection_requires_the_exterior_object_itself_to_confer_a_superior_perfection:
  fixes god creature :: "'person"
    and knows perfects nobler :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. knows x y \<longrightarrow> perfects y x"
    "\<forall> y. perfects y god \<longrightarrow> nobler y god"
    "\<not> nobler creature god"
  shows "\<not> knows god creature"
  using assms by auto

lemma specification_by_every_known_object_would_make_divine_being_depend_on_a_creature:
  fixes god act creature :: "'kind"
    and knownBy specifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "act = god"
    "\<forall> x. knownBy x act \<longrightarrow> specifies x act"
    "\<not> specifies creature god"
  shows "\<not> knownBy creature act"
  using assms(1,3) assms(2)[rule_format, of creature] by auto

lemma the_visibility_of_every_creature_in_hebrews_includes_things_other_than_god:
  fixes god creature :: "'kind"
    and created openToSight :: "'kind \<Rightarrow> bool"
  assumes "created creature \<and> creature \<noteq> god"
    "\<forall> x. created x \<longrightarrow> openToSight x"
  shows "\<exists> x. x \<noteq> god \<and> openToSight x"
  using assms by auto

lemma perfect_knowledge_of_the_first_agents_power_reaches_a_distinct_effect_in_its_cause:
  fixes god creature :: "'person"
    and perfectlyKnown powerKnown :: "'person \<Rightarrow> bool"
    and effectOf knownIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "perfectlyKnown god"
    "\<forall> x. perfectlyKnown x \<longrightarrow> powerKnown x"
    "\<forall> x y. powerKnown x \<longrightarrow> effectOf y x \<longrightarrow> knownIn y x"
    "effectOf creature god \<and> creature \<noteq> god"
  shows "\<exists> x. x \<noteq> god \<and> knownIn x god"
  using knowledge_of_power_includes_its_effects[where god=god and perfectlyKnown=perfectlyKnown and powerKnown=powerKnown and effectOf=effectOf and knownIn=knownIn, OF assms(1,2,3), rule_format, of creature] assms(4) by blast

lemma knowing_a_part_in_a_whole_and_a_person_in_a_mirror_distinguishes_what_is_seen_from_that_through_which_it_is_seen:
  fixes person mirror :: "'kind"
    and seenThrough :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and givenIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "givenIn person mirror"
    "\<forall> x m. givenIn x m \<longrightarrow> seenThrough x m"
    "person \<noteq> mirror"
  shows "\<exists> x m. seenThrough x m \<and> x \<noteq> m"
  using assms by auto

lemma an_external_effect_known_by_an_internal_exemplar_is_consistent_with_augustines_denial:
  fixes god creature :: "'person"
    and reasonFor :: "'person \<Rightarrow> 'kind"
    and exemplarIn knownBy :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "creature \<noteq> god"
    "exemplarIn (reasonFor creature) god"
    "\<forall> x. exemplarIn (reasonFor x) god \<longrightarrow> knownBy (reasonFor x) god"
  shows "creature \<noteq> god \<and> knownBy (reasonFor creature) god \<and> exemplarIn (reasonFor creature) god"
  using assms by auto

lemma knowing_a_stone_through_a_species_does_not_put_the_stone_itself_in_the_soul:
  fixes stone :: "'kind"
    and speciesInMind materialThingInMind known :: "'kind \<Rightarrow> bool"
  assumes "speciesInMind stone"
    "\<not> materialThingInMind stone"
    "\<forall> x. speciesInMind x \<longrightarrow> known x"
  shows "known stone \<and> \<not> (\<forall> x. known x \<longrightarrow> materialThingInMind x)"
  using assms by auto

lemma the_principal_intelligible_form_specifies_an_act_which_also_reaches_other_objects:
  fixes act essence creature :: "'kind"
    and principalOf :: "'kind \<Rightarrow> 'kind"
    and specifies seenInAct :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "principalOf act = essence"
    "\<forall> f. specifies f act \<longleftrightarrow> f = principalOf act"
    "creature \<noteq> essence"
    "seenInAct creature act"
  shows "specifies essence act \<and> seenInAct creature act \<and> \<not> specifies creature act"
  using assms(1,3,4) assms(2)[rule_format, of essence] assms(2)[rule_format, of creature] by simp

lemma the_objection_from_a_universal_cause_assumes_it_explains_only_what_effects_share:
  fixes cause :: "'kind"
    and universalCause onlyCommonGround groundsDifferences :: "'kind \<Rightarrow> bool"
  assumes "universalCause cause"
    "\<forall> x. universalCause x \<longrightarrow> onlyCommonGround x"
    "\<forall> x. onlyCommonGround x \<longrightarrow> \<not> groundsDifferences x"
  shows "\<not> groundsDifferences cause"
  using assms by auto

lemma symmetric_distance_yields_symmetric_epistemic_failure_only_on_an_added_reciprocity_rule:
  fixes god creature :: "'kind"
    and distance :: "'kind \<Rightarrow> 'kind \<Rightarrow> nat"
    and discloses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "distance god creature = distance creature god"
    "\<not> discloses creature god"
    "\<forall> x y. distance x y = distance y x \<longrightarrow> \<not> discloses y x \<longrightarrow> \<not> discloses x y"
  shows "\<not> discloses god creature"
  using assms by auto

lemma the_third_objection_requires_a_single_ratio_to_be_adequate_in_exactly_one_way:
  fixes first second :: "'person"
    and onePattern :: "'kind"
    and fitsPattern :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> f x y. fitsPattern f x \<longrightarrow> fitsPattern f y \<longrightarrow> x = y"
  shows "\<not> (fitsPattern onePattern first \<and> fitsPattern onePattern second)"
  using assms by auto

lemma discerning_thoughts_and_intentions_goes_beyond_a_common_classification_of_inner_acts:
  fixes thought intention :: "'kind"
    and discerns :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and indiscriminate :: "bool"
  assumes "thought \<noteq> intention"
    "discerns thought intention"
    "\<forall> x y. indiscriminate \<longrightarrow> x \<noteq> y \<longrightarrow> \<not> discerns x y"
  shows "\<not> indiscriminate"
  using assms by auto

lemma a_common_center_does_not_by_itself_determine_the_directions_of_its_lines:
  fixes east north :: "'person"
    and center direction :: "'person \<Rightarrow> 'kind"
  assumes "center east = center north"
    "direction east \<noteq> direction north"
  shows "\<not> (\<exists> f. (\<forall> x. direction x = f (center x)))"
  proof
  assume "\<exists>f. \<forall>x. direction x = f (center x)"
  then obtain f where h: "\<forall>x. direction x = f (center x)" by blast
  show False using h[rule_format, of east] h[rule_format, of north] assms by simp
qed

lemma a_cause_containing_differentiating_perfections_can_be_known_as_ground_of_distinct_creatures:
  fixes first second :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and mode :: "'person \<Rightarrow> 'kind"
    and attainable knownMode :: "'kind \<Rightarrow> bool"
    and knownDistinctly :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. creature x \<longrightarrow> attainable (mode x)"
    "\<forall> m. attainable m \<longrightarrow> knownMode m"
    "\<forall> x. knownMode (mode x) \<longrightarrow> knownDistinctly x"
    "creature first \<and> creature second"
    "mode first \<noteq> mode second"
  shows "knownDistinctly first \<and> knownDistinctly second \<and> mode first \<noteq> mode second"
  using proper_knowledge_of_particular_modes[where creature=creature and mode=mode and attainable=attainable and knownMode=knownMode and knowsDistinctly=knownDistinctly, OF assms(1,2,3), rule_format, of first] proper_knowledge_of_particular_modes[where creature=creature and mode=mode and attainable=attainable and knownMode=knownMode and knowsDistinctly=knownDistinctly, OF assms(1,2,3), rule_format, of second] assms(4,5) by blast

lemma six_has_exactly_three_positive_proper_divisors_and_is_their_sum:
  fixes d :: "nat"
  assumes "0 < d"
    "d < 6"
  shows "(6 mod d = 0 \<longleftrightarrow> d = 1 \<or> d = 2 \<or> d = 3) \<and> (1 + 2 + 3 :: nat) = 6"
  proof -
  have "d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5" using assms by arith
  then show ?thesis by auto
qed

lemma knowing_a_stone_as_naturally_existing_differs_from_knowing_only_its_mental_existence:
  fixes stone :: "'kind"
    and hasForm knowsIntelligiblePresence knowsNaturalThing :: "'kind \<Rightarrow> bool"
  assumes "hasForm stone"
    "\<forall> x. hasForm x \<longrightarrow> knowsIntelligiblePresence x"
    "\<forall> x. hasForm x \<longrightarrow> knowsNaturalThing x"
  shows "knowsIntelligiblePresence stone \<and> knowsNaturalThing stone"
  using assms by auto

lemma the_one_way_explanatory_inclusion_of_an_imperfect_act_defeats_the_distance_argument:
  fixes god creature :: "'kind"
    and containsPerfection discloses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "containsPerfection god creature"
    "\<forall> x y. containsPerfection x y \<longrightarrow> discloses x y"
    "\<not> discloses creature god"
  shows "discloses god creature \<and> \<not> (\<forall> x y. discloses x y \<longrightarrow> discloses y x)"
  using assms by auto

lemma two_ways_of_imitating_one_exemplar_can_yield_different_proper_accounts:
  fixes first second :: "'person"
    and exemplar imitation :: "'person \<Rightarrow> 'kind"
    and account :: "'kind \<Rightarrow> 'kind"
  assumes "exemplar first = exemplar second"
    "imitation first \<noteq> imitation second"
    "\<forall> i j. account i = account j \<longrightarrow> i = j"
  shows "exemplar first = exemplar second \<and> account (imitation first) \<noteq> account (imitation second)"
  using assms(1,2) assms(3)[rule_format, of "imitation first" "imitation second"] by blast

end
