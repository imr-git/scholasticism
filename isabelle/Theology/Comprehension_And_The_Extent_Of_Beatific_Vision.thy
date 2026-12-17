theory Comprehension_And_The_Extent_Of_Beatific_Vision
  imports Human_Knowledge
begin

lemma isidores_exception_entails_comprehension_if_it_communicates_the_mode_of_divine_self_knowledge:
  fixes assumed :: "'p"
    and trinitarian :: "'k"
    and knowsBy :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and comprehensive :: "'k \<Rightarrow> bool"
  assumes "knowsBy assumed trinitarian"
    "comprehensive trinitarian"
  shows "\<exists> k. knowsBy assumed k \<and> comprehensive k"
  using assms by blast

lemma a_unique_excellence_among_created_knowers_can_ground_isidores_exception_without_comprehension:
  fixes christ :: "'s"
    and created sees comprehends unlimited singledOut :: "'s \<Rightarrow> bool"
    and surpasses :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "created christ"
    "sees christ"
    "\<forall> s. created s \<longrightarrow> \<not> unlimited s"
    "\<forall> s. comprehends s \<longrightarrow> unlimited s"
    "\<forall> s. created s \<longrightarrow> s \<noteq> christ \<longrightarrow> surpasses christ s"
    "(\<forall> s. created s \<longrightarrow> s \<noteq> christ \<longrightarrow> surpasses christ s) \<longrightarrow> singledOut christ"
  shows "singledOut christ \<and> sees christ \<and> \<not> comprehends christ"
proof -
  have h: "sees christ \<and> \<not> comprehends christ"
    by (rule seeing_the_essence_without_comprehending_it[where created=created and unlimited=unlimited]) (use assms in blast)+
  from h assms(5,6) show ?thesis by blast
qed

lemma whole_divinity_in_personal_union_gives_comprehension_only_if_seeing_the_whole_exhausts_its_visibility:
  fixes whollyUnited seenWhole adequate comprehends :: "bool"
  assumes "whollyUnited"
    "whollyUnited \<longrightarrow> seenWhole"
    "seenWhole \<longrightarrow> adequate"
    "adequate \<longrightarrow> comprehends"
  shows "comprehends"
  using assms by blast

lemma continued_divine_governance_excludes_confinement_of_the_word_to_the_assumed_body:
  fixes world :: "'o"
    and governs outsideBody :: "'o \<Rightarrow> bool"
    and whollyUnited confined :: "bool"
  assumes "whollyUnited"
    "governs world \<and> outsideBody world"
    "confined \<longrightarrow> (\<forall> x. outsideBody x \<longrightarrow> \<not> governs x)"
  shows "(whollyUnited \<and> \<not> confined) \<and> \<not> (whollyUnited \<longrightarrow> confined)"
  using assms by blast

lemma transferring_a_divine_predicate_to_the_son_of_man_requires_another_step_to_reach_his_soul:
  fixes sonOfGod sonOfMan :: "'p"
    and bynature byGrace humanSoulComprehends :: "'p \<Rightarrow> bool"
  assumes "bynature sonOfGod"
    "bynature sonOfGod \<longrightarrow> byGrace sonOfMan"
    "\<forall> p. byGrace p \<longrightarrow> humanSoulComprehends p"
  shows "humanSoulComprehends sonOfMan"
  using assms by blast

lemma personal_identity_permits_predicating_comprehension_and_creation_of_the_son_of_man_on_the_divine_ground:
  fixes sonOfGod sonOfMan :: "'p"
    and creates comprehends divineGround soulGround :: "'p \<Rightarrow> bool"
  assumes "sonOfMan = sonOfGod"
    "creates sonOfGod \<and> comprehends sonOfGod \<and> divineGround sonOfGod"
    "\<not> soulGround sonOfMan"
  shows "(creates sonOfMan \<and> comprehends sonOfMan \<and> divineGround sonOfMan) \<and> \<not> soulGround sonOfMan"
  using assms by blast

lemma augustines_boundedness_test_excludes_comprehension_of_an_essence_infinitely_exceeding_the_created_soul:
  fixes god :: "'o"
    and soul :: "'s"
    and exceeds boundedFor comprehendedBy :: "'o \<Rightarrow> 's \<Rightarrow> bool"
  assumes "exceeds god soul"
    "\<forall> x s. exceeds x s \<longrightarrow> \<not> boundedFor x s"
    "\<forall> x s. comprehendedBy x s \<longrightarrow> boundedFor x s"
  shows "\<not> comprehendedBy god soul"
  using assms by blast

lemma taking_marks_exception_as_ignorance_by_the_human_soul_would_exhibit_an_actual_unknown:
  fixes day :: "'e"
    and actual knowsInWord :: "'e \<Rightarrow> bool"
    and markSaying :: "bool"
  assumes "markSaying"
    "actual day"
    "markSaying \<longrightarrow> \<not> knowsInWord day"
  shows "\<not> (\<forall> e. actual e \<longrightarrow> knowsInWord e)"
  using assms by blast

lemma making_all_times_and_declining_to_disclose_the_hour_are_consistent_with_knowledge_of_the_hour:
  fixes hour :: "'t"
    and time made knows discloses :: "'t \<Rightarrow> bool"
  assumes "time hour"
    "\<forall> t. time t \<longrightarrow> made t"
    "\<forall> t. made t \<longrightarrow> knows t"
    "\<not> discloses hour"
  shows "(knows hour \<and> \<not> discloses hour) \<and> \<not> (\<forall> t. \<not> discloses t \<longrightarrow> \<not> knows t)"
  using assms by blast

lemma a_larger_range_known_in_the_principle_exhibits_an_unknown_actuality_only_if_the_extra_object_is_actual:
  fixes actual godsKnowledge soulsKnowledge :: "'o \<Rightarrow> bool"
  assumes "\<exists> x. godsKnowledge x \<and> \<not> soulsKnowledge x"
    "\<forall> x. godsKnowledge x \<longrightarrow> \<not> soulsKnowledge x \<longrightarrow> actual x"
  shows "\<exists> x. actual x \<and> \<not> soulsKnowledge x"
  using assms by blast

lemma equality_of_extension_equates_the_two_acts_if_every_cognitive_difference_is_extensional:
  fixes divine human :: "'o \<Rightarrow> bool"
    and equalActs :: "bool"
  assumes "\<not> equalActs"
    "(\<forall> x. divine x \<longleftrightarrow> human x) \<longrightarrow> equalActs"
  shows "\<not> (\<forall> x. divine x \<longleftrightarrow> human x)"
  using assms by blast

lemma equality_in_the_objects_of_vision_leaves_room_for_unequal_clarity_in_the_acts:
  fixes god soul :: "'a"
    and actual :: "'o \<Rightarrow> bool"
    and knows :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and clarity :: "'a \<Rightarrow> 'd"
  assumes "\<forall> x. actual x \<longrightarrow> (knows god x \<longleftrightarrow> knows soul x)"
    "clarity god \<noteq> clarity soul"
  shows "(\<forall> x. actual x \<longrightarrow> (knows god x \<longleftrightarrow> knows soul x)) \<and> god \<noteq> soul"
  using assms by blast

lemma the_slain_lamb_identifies_the_recipient_of_the_universal_knowledge_described_in_the_gloss:
  fixes christ :: "'p"
    and slainLamb receivesWisdom :: "'p \<Rightarrow> bool"
    and inScope :: "'o \<Rightarrow> bool"
    and knows :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "slainLamb christ"
    "\<forall> p. slainLamb p \<longrightarrow> receivesWisdom p"
    "\<forall> p x. receivesWisdom p \<longrightarrow> inScope x \<longrightarrow> knows p x"
  shows "receivesWisdom christ \<and> (\<forall> x. inScope x \<longrightarrow> knows christ x)"
  using assms by blast

lemma a_successively_measured_quantity_cannot_be_exhausted_at_a_stage_leaving_something_untaken:
  fixes taken :: "'s \<Rightarrow> 'o \<Rightarrow> bool"
    and exhausts :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. \<exists> x. \<not> taken s x"
    "\<forall> s. exhausts s \<longrightarrow> (\<forall> x. taken s x)"
  shows "\<not> (\<exists> s. exhausts s)"
  using assms by blast

lemma one_known_power_discloses_cases_beyond_each_finite_stage_without_successive_traversal:
  fixes knowsPower :: "bool"
    and knows :: "nat \<Rightarrow> bool"
  assumes "knowsPower"
    "\<forall> n. knowsPower \<longrightarrow> knows n"
  shows "(\<forall> n. knows n) \<and> (\<forall> b. \<exists> n. b < n \<and> knows n)"
by (rule knowing_potentialities_through_a_single_power[where known_power=knowsPower]) (use assms in blast)+

lemma an_infinite_range_excludes_a_created_knower_if_it_entails_an_infinite_capacity:
  fixes infiniteRange infiniteCapacity createdSoul :: "bool"
  assumes "createdSoul"
    "createdSoul \<longrightarrow> \<not> infiniteCapacity"
    "infiniteRange \<longrightarrow> infiniteCapacity"
  shows "\<not> infiniteRange"
  using assms by blast

lemma one_intelligible_species_can_characterize_every_member_of_an_unbounded_indexed_family:
  fixes person :: "nat \<Rightarrow> 'p"
    and kind :: "'p \<Rightarrow> 'k"
    and species :: "'k"
  assumes "\<forall> n. kind (person n) = species"
  shows "\<forall> b. \<exists> n. b < n \<and> kind (person n) = species"
  using assms by (metis lessI)

lemma the_exclusion_of_an_infinite_subrange_from_a_larger_divine_range_requires_an_absolute_maximality_principle:
  fixes divine human :: "'o \<Rightarrow> bool"
    and humanRangeInfinite :: "bool"
  assumes "\<exists> x. divine x \<and> \<not> human x"
    "humanRangeInfinite \<longrightarrow> (\<forall> x. divine x \<longrightarrow> human x)"
  shows "\<not> humanRangeInfinite"
  using assms by blast

lemma knowing_ones_power_of_propitiation_discloses_possible_cases_beyond_each_proposed_bound:
  fixes possibleCleansing known :: "'g \<Rightarrow> bool"
    and beyond :: "'g \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> b. \<exists> g. possibleCleansing g \<and> beyond g b"
    "\<forall> g. possibleCleansing g \<longrightarrow> known g"
  shows "\<forall> b. \<exists> g. known g \<and> beyond g b"
  using assms by blast

lemma sharing_the_immediate_medium_equates_vision_if_its_perfection_depends_entirely_on_that_medium:
  fixes christ blessed :: "'s"
    and medium :: "'s \<Rightarrow> 'm"
    and grade :: "'s \<Rightarrow> 'd"
  assumes "medium christ = medium blessed"
    "\<forall> s t. medium s = medium t \<longrightarrow> grade s = grade t"
  shows "grade christ = grade blessed"
  using assms by blast

lemma the_angelic_order_of_natural_power_ranks_beatific_vision_only_if_the_same_order_governs_the_gift:
  fixes angel soul :: "'s"
    and naturallyAbove seesAbove :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "naturallyAbove angel soul"
    "\<forall> x y. naturallyAbove x y \<longrightarrow> \<not> seesAbove y x"
  shows "\<not> seesAbove soul angel"
  using assms by blast

lemma supernatural_vision_can_reverse_the_order_of_angelic_and_human_natural_powers:
  fixes angel soul :: "'s"
    and naturallyAbove graceAbove seesAbove :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "naturallyAbove angel soul"
    "graceAbove soul angel"
    "\<forall> x y. graceAbove x y \<longrightarrow> seesAbove x y"
  shows "(naturallyAbove angel soul \<and> seesAbove soul angel) \<and> \<not> (\<forall> x y. naturallyAbove x y \<longrightarrow> \<not> seesAbove y x)"
  using assms by blast

lemma an_intermediate_possible_grade_defeats_actual_supremacy_only_if_another_creature_realizes_it:
  fixes other :: "'s \<Rightarrow> bool"
    and between :: "'d \<Rightarrow> bool"
    and realizes :: "'s \<Rightarrow> 'd \<Rightarrow> bool"
    and surpasses :: "'s \<Rightarrow> bool"
  assumes "\<exists> d. between d"
    "\<forall> d. between d \<longrightarrow> (\<exists> s. other s \<and> realizes s d)"
    "\<forall> s d. realizes s d \<longrightarrow> between d \<longrightarrow> surpasses s"
  shows "\<exists> s. other s \<and> surpasses s"
  using assms by blast

lemma a_higher_degree_considered_absolutely_can_lie_outside_the_measure_of_this_personal_union:
  fixes possible higher inThisUnion :: "'d \<Rightarrow> bool"
  assumes "\<exists> d. possible d \<and> higher d"
    "\<forall> d. inThisUnion d \<longrightarrow> \<not> higher d"
  shows "(\<exists> d. possible d \<and> higher d \<and> \<not> inThisUnion d) \<and> \<not> (\<forall> d. possible d \<longrightarrow> inThisUnion d)"
  using assms by blast

lemma the_order_of_glory_in_ephesians_gives_an_order_of_vision_on_the_comparative_rule_of_heavenly_glory:
  fixes christ :: "'s"
    and other :: "'s \<Rightarrow> bool"
    and aboveGlory aboveVision :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "\<forall> s. other s \<longrightarrow> aboveGlory christ s"
    "\<forall> p q. aboveGlory p q \<longrightarrow> aboveVision p q"
  shows "\<forall> s. other s \<longrightarrow> aboveGlory christ s \<and> aboveVision christ s"
  using assms by blast

end
