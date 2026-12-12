theory Aquinas_ModesOfPresenceAndUbiquity
  imports Aquinas_ImmediateAgencyAndLocation
begin

lemma the_objection_reads_presence_by_essence_as_being_a_constituent_of_the_patient:
  fixes stone :: "'kind"
    and essentialPresence constituent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. essentialPresence k \<longrightarrow> constituent k"
    "\<not> constituent stone"
  shows "\<not> (\<forall> k. essentialPresence k)"
  using assms by auto

lemma defining_two_kinds_of_presence_as_the_same_absence_of_distance_makes_them_coextensive:
  fixes byEssence byPresence nonabsent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. byEssence k \<longleftrightarrow> nonabsent k"
    "\<forall> k. byPresence k \<longleftrightarrow> nonabsent k"
  shows "\<forall> k. byEssence k \<longleftrightarrow> byPresence k"
  using assms by auto

lemma the_objection_transfers_the_usage_of_knowledge_and_will_to_power_on_a_parity_principle:
  fixes knowledge will power :: "'kind"
    and principle licenses :: "'kind \<Rightarrow> bool"
  assumes "principle knowledge \<and> principle will \<and> principle power"
    "\<not> licenses knowledge"
    "\<forall> x y. principle x \<longrightarrow> principle y \<longrightarrow> licenses x \<longrightarrow> licenses y"
  shows "\<not> licenses power"
  using assms by auto

lemma treating_superaddition_as_the_whole_reason_for_special_presence_extends_the_rule_to_other_perfections:
  fixes grace learning :: "'kind"
    and superadded special :: "'kind \<Rightarrow> bool"
  assumes "superadded grace \<and> superadded learning"
    "\<forall> k. superadded k \<longrightarrow> special k"
  shows "special grace \<and> special learning"
  using assms by auto

lemma gregorys_testimony_distinguishes_universal_presence_and_the_special_gift:
  fixes p :: "'person"
    and present possesses lovesGod :: "'person \<Rightarrow> bool"
  assumes "present p"
    "\<not> lovesGod p"
    "\<forall> q. possesses q \<longrightarrow> lovesGod q"
  shows "\<exists> q. present q \<and> \<not> possesses q"
  using universal_presence_need_not_include_sanctifying_possession[where recipient=p and present=present and possesses=possesses and lovesGod=lovesGod, OF assms] .

lemma a_king_and_a_witness_separate_power_sight_and_substantial_presence:
  fixes district room :: "'kind"
    and governed seen located :: "'kind \<Rightarrow> bool"
  assumes "governed district \<and> \<not> seen district"
    "seen room \<and> \<not> located room"
  shows "\<not> (\<forall> k. governed k \<longrightarrow> seen k) \<and> \<not> (\<forall> k. seen k \<longrightarrow> located k)"
  using assms by auto

lemma universal_rule_providential_knowledge_and_immediate_creation_answer_three_independent_restrictions:
  fixes visible lower later :: "'kind"
    and rule seen caused :: "'kind \<Rightarrow> bool"
  assumes "(\<forall> k. rule k) \<and> (\<forall> k. seen k) \<and> (\<forall> k. caused k)"
  shows "\<not> (\<not> rule visible \<or> \<not> seen lower \<or> \<not> caused later)"
  using assms by auto

lemma the_agents_own_substantial_presence_is_compatible_with_its_exclusion_from_the_patients_essence:
  fixes creature :: "'kind"
    and immediate present constituent :: "'kind \<Rightarrow> bool"
  assumes "immediate creature"
    "\<forall> k. immediate k \<longrightarrow> present k"
    "\<not> constituent creature"
  shows "present creature \<and> \<not> constituent creature"
  using assms by auto

lemma the_household_witness_refutes_the_equation_of_sight_and_substantial_position:
  fixes district room :: "'kind"
    and governed seen located :: "'kind \<Rightarrow> bool"
  assumes "governed district \<and> \<not> seen district"
    "seen room \<and> \<not> located room"
  shows "\<not> (\<forall> k. seen k \<longrightarrow> located k)"
  using a_king_and_a_witness_separate_power_sight_and_substantial_presence[where district=district and room=room and governed=governed and seen=seen and located=located, OF assms] by blast

lemma the_direction_of_intentional_presence_differs_from_the_reach_of_active_power:
  fixes agent object :: "'kind"
    and inMind actsOn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "inMind object agent"
    "actsOn agent object"
    "\<not> inMind agent object"
  shows "inMind object agent \<and> actsOn agent object \<and> \<not> (\<forall> x y. actsOn x y \<longrightarrow> inMind x y)"
  using assms by auto

lemma the_kind_of_presence_by_grace_depends_on_an_operation_with_a_divine_object:
  fixes gift :: "'kind"
    and added knowsAndLoves special :: "'kind \<Rightarrow> bool"
  assumes "added gift \<and> \<not> knowsAndLoves gift"
    "\<forall> k. special k \<longrightarrow> knowsAndLoves k"
  shows "added gift \<and> \<not> special gift"
  using assms by auto

lemma instantiation_throughout_a_domain_yields_the_objectors_counterexample_only_if_it_counts_as_primary_presence:
  fixes god matter :: "'kind"
    and occurs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and everywhere :: "'kind \<Rightarrow> bool"
  assumes "matter \<noteq> god"
    "\<forall> k. occurs matter k"
    "\<forall> x. (\<forall> k. occurs x k) \<longrightarrow> everywhere x"
  shows "\<exists> x. x \<noteq> god \<and> everywhere x"
  using assms by auto

lemma the_objector_reads_a_single_number_of_the_whole_into_every_numbered_member:
  fixes member countIn :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. member k"
    "\<forall> k. member k \<longrightarrow> countIn k"
  shows "\<forall> k. countIn k"
  using assms by auto

lemma the_absence_of_a_place_outside_the_universe_proves_only_coverage_of_current_places:
  fixes existing inside :: "'kind \<Rightarrow> bool"
  assumes "\<not> (\<exists> k. existing k \<and> \<not> inside k)"
  shows "\<forall> k. existing k \<longrightarrow> inside k"
  using assms by auto

lemma a_hypothetically_unbounded_body_covers_every_place_only_on_the_assumed_meaning_of_unbounded:
  fixes existsBody :: "bool"
    and liesOutside within :: "'kind \<Rightarrow> bool"
  assumes "existsBody \<longrightarrow> (\<forall> k. \<not> liesOutside k)"
    "\<forall> k. within k \<or> liesOutside k"
  shows "existsBody \<longrightarrow> (\<forall> k. within k)"
  using assms by auto

lemma a_one_animal_world_could_make_the_soul_present_at_all_its_places:
  fixes existing partOfBody soulAt :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. existing k \<longrightarrow> partOfBody k"
    "\<forall> k. partOfBody k \<longrightarrow> soulAt k"
  shows "\<forall> k. existing k \<longrightarrow> soulAt k"
  using assms by auto

lemma the_chain_from_seeing_to_being_yields_only_the_places_reached_under_one_reading_of_where:
  fixes sees senses lives present :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. sees k \<longrightarrow> senses k"
    "\<forall> k. senses k \<longrightarrow> lives k"
    "\<forall> k. lives k \<longrightarrow> present k"
  shows "\<forall> k. sees k \<longrightarrow> present k"
  using assms by auto

lemma ambroses_argument_against_creaturely_omnipresence_applies_to_the_spirit:
  fixes spirit :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. creature p \<longrightarrow> (\<exists> k. \<not> present p k)"
    "\<forall> k. present spirit k"
  shows "\<not> creature spirit"
  using the_omnipresent_spirit_cannot_be_a_locally_bounded_creature[where spirit=spirit and created=creature and present=present, OF assms] .

lemma a_grain_in_an_otherwise_empty_world_separates_actual_coverage_from_intrinsic_ubiquity:
  fixes extra :: "'kind"
    and actual possible containsGrain :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. actual p \<longrightarrow> containsGrain p"
    "possible extra \<and> \<not> containsGrain extra"
  shows "(\<forall> p. actual p \<longrightarrow> containsGrain p) \<and> \<not> (\<forall> p. possible p \<longrightarrow> containsGrain p)"
  using assms by auto

lemma distributed_instantiation_does_not_supply_one_identical_occurrence_in_all_subjects:
  fixes first second :: "'kind"
    and atFirst atSecond :: "'kind \<Rightarrow> bool"
  assumes "atFirst first"
    "atSecond second"
    "\<forall> k. atFirst k \<longrightarrow> \<not> atSecond k"
  shows "(\<exists> k. atFirst k) \<and> (\<exists> k. atSecond k) \<and> \<not> (\<exists> k. atFirst k \<and> atSecond k)"
  using assms by auto

lemma each_locus_of_a_numbered_collection_may_contain_a_proper_part_of_its_count:
  fixes first second total :: "nat"
  assumes "first = 1"
    "second = 1"
    "total = first + second"
  shows "first < total \<and> second < total"
  using assms by simp

lemma the_universe_fails_both_whole_presence_here_and_coverage_of_a_further_possible_place:
  fixes here extra :: "'kind"
    and actual possible whole anyPart :: "'kind \<Rightarrow> bool"
  assumes "actual here \<and> \<not> whole here"
    "possible extra \<and> \<not> anyPart extra"
  shows "\<not> (\<forall> k. actual k \<longrightarrow> whole k) \<and> \<not> (\<forall> k. possible k \<longrightarrow> anyPart k)"
  using assms by auto

lemma partwise_presence_of_a_hypothetical_infinite_body_is_compatible_with_failure_of_whole_presence:
  fixes here :: "'kind"
    and part whole :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. part k"
    "\<not> whole here"
  shows "(\<forall> k. part k) \<and> \<not> (\<forall> k. whole k)"
  using assms by auto

lemma a_soul_can_be_whole_in_all_places_of_one_hypothetical_world_without_covering_every_possible_place:
  fixes extra :: "'kind"
    and bodily possible wholeSoul :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. bodily k \<longrightarrow> wholeSoul k"
    "possible extra \<and> \<not> wholeSoul extra"
  shows "(\<forall> k. bodily k \<longrightarrow> wholeSoul k) \<and> \<not> (\<forall> k. possible k \<longrightarrow> wholeSoul k)"
  using a_grain_in_an_otherwise_empty_world_separates_actual_coverage_from_intrinsic_ubiquity[where extra=extra and actual=bodily and possible=possible and containsGrain=wholeSoul, OF assms] .

lemma seeing_an_object_in_heaven_does_not_locate_the_life_of_the_observer_there:
  fixes observer sky :: "'kind"
    and seenObject actOfObserver lives :: "'kind \<Rightarrow> bool"
  assumes "seenObject sky \<and> \<not> lives sky"
    "actOfObserver observer"
    "\<forall> k. actOfObserver k \<longrightarrow> lives k"
  shows "lives observer \<and> \<not> (\<forall> k. seenObject k \<longrightarrow> lives k)"
  using assms by auto

end
