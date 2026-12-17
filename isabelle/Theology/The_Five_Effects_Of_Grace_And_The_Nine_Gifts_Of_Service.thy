theory The_Five_Effects_Of_Grace_And_The_Nine_Gifts_Of_Service
  imports Lombard_Perseverance_And_Divine_Love_Arguments Lombard_Wisdom_And_Connected_Virtues_Arguments The_Beneficiary_Of_Grace_And_The_Cooperation_Of_The_Will
begin

lemma the_priority_of_gods_love_carries_over_to_every_temporal_effect_only_if_cause_and_effect_have_the_same_order:
  fixes love gift :: "'e"
    and subsequent :: "'e \<Rightarrow> bool"
  assumes "\<not> subsequent love"
    "subsequent gift \<longrightarrow> subsequent love"
  shows "\<not> subsequent gift"
  using assms by blast

lemma a_temporal_effect_of_eternal_love_can_follow_one_created_event_and_precede_another:
  fixes love early effect later :: "'e"
    and causes before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes love effect"
    "before early effect"
    "before effect later"
    "\<forall> a b. before a b \<longrightarrow> \<not> before b a"
  shows "causes love effect \<and> (before early effect \<and> before effect later) \<and> \<not> before effect early"
  using assms by blast

lemma one_sufficient_gift_cannot_be_earlier_and_later_than_itself_in_one_and_the_same_respect:
  fixes one :: "'g"
    and before :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> g. \<not> before g g"
  shows "\<not> (before one one \<and> before one one)"
  using assms by blast

lemma as_charity_can_abide_after_imperfection_ceases_the_light_of_grace_can_be_perfected_without_a_second_numerical_gift:
  fixes way glory :: "'s"
    and lightAt :: "'s \<Rightarrow> 'g"
    and love imperfect :: "'s \<Rightarrow> bool"
  assumes "love way \<and> imperfect way"
    "love glory \<and> \<not> imperfect glory"
    "lightAt glory = lightAt way"
  shows "((love way \<and> love glory) \<and> \<not> (\<forall> t. love t \<longrightarrow> imperfect t)) \<and> lightAt glory = lightAt way"
proof -
  note love = abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing[where way=way and glory=glory and love=love and imperfect=imperfect, OF assms(1,2)]
  from love assms(3) show ?thesis by (rule conjI)
qed

lemma counting_a_new_kind_for_every_successive_act_would_require_an_injection_from_acts_to_kinds:
  fixes earlier later :: "'a"
    and kindOf :: "'a \<Rightarrow> 'k"
  assumes "earlier \<noteq> later"
    "\<forall> a b. kindOf a = kindOf b \<longrightarrow> a = b"
  shows "kindOf earlier \<noteq> kindOf later"
  using assms by blast

lemma two_distinct_acts_of_one_kind_refute_the_count_of_species_by_the_number_of_acts:
  fixes first second :: "'a"
    and kindOf :: "'a \<Rightarrow> 'k"
    and before :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "before first second"
    "\<forall> x. \<not> before x x"
    "kindOf first = kindOf second"
  shows "(first \<noteq> second \<and> kindOf first = kindOf second) \<and> \<not> (\<forall> x y. kindOf x = kindOf y \<longrightarrow> x = y)"
  using assms by metis

lemma the_psalms_can_name_the_same_mercy_as_going_before_and_following_with_different_terms_of_comparison:
  fixes mercy first middle last :: "'e"
    and fromMercy precedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fromMercy first mercy \<and> fromMercy last mercy"
    "precedes first middle"
    "precedes middle last"
  shows "(fromMercy first mercy \<and> precedes first middle) \<and> (fromMercy last mercy \<and> precedes middle last)"
  using assms by blast

lemma healing_willing_doing_persevering_and_glory_support_relative_priority_at_each_interior_stage:
  fixes h w d p g :: "'e"
    and before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "before h w"
    "before w d"
    "before d p"
    "before p g"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
  shows "(before h w \<and> before w d \<and> before h d) \<and> (before d p \<and> before p g \<and> before d g) \<and> before h g"
proof -
  note first = one_effect_can_be_prevenient_and_subsequent_relatively[where precedes=before and healing=h and willing=w and doing=d, OF assms(1,2,5)]
  note last = one_effect_can_be_prevenient_and_subsequent_relatively[where precedes=before and healing=d and willing=p and doing=g, OF assms(3-5)]
  from first last assms(5) show ?thesis by blast
qed

lemma an_inventory_of_charisms_would_have_to_include_all_bodily_endowments_only_if_every_unearned_benefit_were_a_charism:
  fixes naturalBenefit :: "'g"
    and freelyGiven inInventory :: "'g \<Rightarrow> bool"
  assumes "freelyGiven naturalBenefit"
    "\<forall> g. freelyGiven g \<longrightarrow> inInventory g"
  shows "inInventory naturalBenefit"
  using assms by blast

lemma a_fishermans_abundance_of_doctrinal_speech_exceeds_the_natural_endowments_on_which_the_objection_relied:
  fixes teaching naturalGood :: "'g"
    and freelyGiven exceedsNature charismatic :: "'g \<Rightarrow> bool"
  assumes "freelyGiven teaching \<and> exceedsNature teaching \<and> freelyGiven naturalGood \<and> \<not> exceedsNature naturalGood"
    "\<forall> g. charismatic g \<longrightarrow> exceedsNature g"
  shows "(freelyGiven teaching \<and> exceedsNature teaching) \<and> \<not> (\<forall> g. freelyGiven g \<longrightarrow> charismatic g)"
  using assms by blast

lemma faith_would_be_outside_the_list_if_its_justifying_and_teaching_uses_were_the_same_description:
  fixes faith :: "'g"
    and justifies byOfficeForOthers :: "'g \<Rightarrow> bool"
  assumes "justifies faith"
    "\<forall> g. justifies g \<longrightarrow> \<not> byOfficeForOthers g"
  shows "\<not> byOfficeForOthers faith"
  using assms by blast

lemma the_special_certainty_enabling_a_person_to_teach_exceeds_the_faith_that_one_must_personally_have:
  fixes teacher learner :: "'p"
    and believes canTeach certainForTeaching :: "'p \<Rightarrow> bool"
  assumes "certainForTeaching teacher"
    "\<forall> p. certainForTeaching p \<longrightarrow> canTeach p"
    "believes learner \<and> \<not> canTeach learner"
  shows "canTeach teacher \<and> \<not> (\<forall> p. believes p \<longrightarrow> certainForTeaching p)"
  using assms by blast

lemma shared_membership_in_a_broad_class_excludes_a_separate_entry_only_if_every_special_office_is_counted_under_the_broad_name_alone:
  fixes healing :: "'g"
    and miraculous separatelyListed :: "'g \<Rightarrow> bool"
  assumes "miraculous healing"
    "\<forall> g. miraculous g \<longrightarrow> \<not> separatelyListed g"
  shows "\<not> separatelyListed healing"
  using assms by blast

lemma a_healing_can_be_a_sign_in_general_and_have_a_distinct_appeal_as_a_benefit_to_its_recipient:
  fixes healing :: "'g"
    and sign benefitsBody speciallyCommends :: "'g \<Rightarrow> bool"
  assumes "sign healing \<and> benefitsBody healing"
    "\<forall> g. sign g \<longrightarrow> benefitsBody g \<longrightarrow> speciallyCommends g"
  shows "(sign healing \<and> speciallyCommends healing) \<and> \<not> (\<forall> g. sign g \<longrightarrow> \<not> speciallyCommends g)"
  using assms by blast

lemma listing_every_gift_of_the_spirit_as_a_teaching_charism_would_also_require_placing_fortitude_and_fear_in_that_list:
  fixes fortitude fear :: "'g"
    and giftOfSpirit inTeachingList :: "'g \<Rightarrow> bool"
  assumes "giftOfSpirit fortitude \<and> giftOfSpirit fear"
    "\<forall> g. giftOfSpirit g \<longrightarrow> inTeachingList g"
  shows "inTeachingList fortitude \<and> inTeachingList fear"
  using assms by blast

lemma discernment_in_a_believer_does_not_by_itself_supply_the_word_of_knowledge_for_teaching_and_defending_the_faith:
  fixes believer :: "'p"
    and strongFaith discerns teachingScience instructs defends wordOfKnowledge :: "'p \<Rightarrow> bool"
  assumes "strongFaith believer"
    "discerns believer"
    "\<not> teachingScience believer"
    "\<forall> p. teachingScience p \<longleftrightarrow> instructs p \<and> defends p"
    "\<forall> p. wordOfKnowledge p \<longrightarrow> instructs p \<and> defends p"
  shows "(strongFaith believer \<and> discerns believer \<and> \<not> (instructs believer \<and> defends believer)) \<and> \<not> wordOfKnowledge believer"
proof -
  note augustine = a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense[where believer=believer and strongFaith=strongFaith and discerns=discerns and teachingScience=teachingScience and canInstruct=instructs and canDefend=defends, OF assms(1-4)]
  from augustine assms(5) show ?thesis by blast
qed

datatype pauline_gift = WordOfWisdom | WordOfKnowledge | CertitudeOfFaith | Healing | MightyWorks | Prophecy | DiscerningSpirits | KindsOfTongues | Interpretation

datatype task_of_instruction = Knowing | Confirming | Communicating

fun teaching_task :: "pauline_gift \<Rightarrow> task_of_instruction" where
  "teaching_task WordOfWisdom = Knowing" | "teaching_task WordOfKnowledge = Knowing" | "teaching_task CertitudeOfFaith = Knowing" |
  "teaching_task Healing = Confirming" | "teaching_task MightyWorks = Confirming" | "teaching_task Prophecy = Confirming" |
  "teaching_task DiscerningSpirits = Confirming" | "teaching_task KindsOfTongues = Communicating" | "teaching_task Interpretation = Communicating"

definition pauline_order :: "pauline_gift list" where
  "pauline_order = [WordOfWisdom, WordOfKnowledge, CertitudeOfFaith, Healing, MightyWorks, Prophecy, DiscerningSpirits, KindsOfTongues, Interpretation]"

lemma pauls_nine_named_manifestations_in_first_corinthians_twelve_are_distinct_entries_in_the_transmitted_list:
  fixes g :: pauline_gift
  shows "length pauline_order = 9 \<and> distinct pauline_order \<and> g \<in> set pauline_order"
  by (cases g; simp add: pauline_order_def)

lemma the_nine_manifestations_have_three_distinguishable_teaching_tasks_with_three_four_and_two_entries:
  fixes g :: pauline_gift
  shows "(teaching_task g = Knowing \<longleftrightarrow> g = WordOfWisdom \<or> g = WordOfKnowledge \<or> g = CertitudeOfFaith) \<and>
         (teaching_task g = Confirming \<longleftrightarrow> g = Healing \<or> g = MightyWorks \<or> g = Prophecy \<or> g = DiscerningSpirits) \<and>
         (teaching_task g = Communicating \<longleftrightarrow> g = KindsOfTongues \<or> g = Interpretation)"
  by (cases g; simp)

lemma an_argument_from_the_common_good_of_the_church_ranks_the_charism_higher_only_if_sanctification_reaches_a_merely_private_good:
  fixes ministry unionWithGod :: "'g"
    and communal privateEnd :: "'g \<Rightarrow> bool"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "communal ministry"
    "privateEnd unionWithGod"
    "\<forall> x y. communal x \<longrightarrow> privateEnd y \<longrightarrow> higher x y"
  shows "higher ministry unionWithGod"
  using assms by blast

lemma the_internal_order_of_a_community_can_be_directed_to_a_common_good_beyond_the_community_itself:
  fixes service ecclesialOrder god :: "'e"
    and orderedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "orderedTo service ecclesialOrder"
    "orderedTo ecclesialOrder god"
    "\<forall> a b c. orderedTo a b \<longrightarrow> orderedTo b c \<longrightarrow> orderedTo a c"
    "\<forall> x. \<not> orderedTo x x"
  shows "orderedTo service god \<and> ecclesialOrder \<noteq> god"
  using assms by metis

lemma the_analogy_of_a_luminous_body_illuminating_another_requires_the_same_perfection_to_be_communicated:
  fixes ministry personal :: "'g"
    and givesSamePerfection :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "givesSamePerfection ministry personal"
    "\<forall> x y. givesSamePerfection x y \<longrightarrow> higher x y"
  shows "higher ministry personal"
  using assms by blast

lemma a_minister_can_prepare_someone_for_union_while_the_power_to_produce_that_union_remains_divine:
  fixes minister god :: "'a"
    and learner :: "'p"
    and prepares causesUnion :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "prepares minister learner"
    "minister \<noteq> god"
    "\<forall> a p. causesUnion a p \<longrightarrow> a = god"
  shows "(prepares minister learner \<and> \<not> causesUnion minister learner) \<and> \<not> (\<forall> a p. prepares a p \<longrightarrow> causesUnion a p)"
  using assms by blast

lemma from_a_rarer_role_to_higher_excellence_the_objector_needs_a_premise_ranking_every_specialized_gift_above_the_common_one:
  fixes charisma sanctity :: "'g"
    and rare common :: "'g \<Rightarrow> bool"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "rare charisma"
    "common sanctity"
    "\<forall> x y. rare x \<longrightarrow> common y \<longrightarrow> higher x y"
  shows "higher charisma sanctity"
  using assms by blast

lemma what_is_shared_can_be_the_end_of_the_special_office_so_distribution_does_not_fix_precedence:
  fixes ministry sanctity :: "'g"
    and rare common :: "'g \<Rightarrow> bool"
    and serves higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "rare ministry \<and> common sanctity"
    "serves ministry sanctity"
    "\<forall> x y. serves x y \<longrightarrow> higher y x"
    "\<forall> x y. higher x y \<longrightarrow> \<not> higher y x"
  shows "higher sanctity ministry \<and> \<not> (\<forall> x y. rare x \<longrightarrow> common y \<longrightarrow> higher x y)"
  using assms by blast

lemma pauls_more_excellent_way_reinterprets_the_rank_of_the_preceding_list_through_his_discussion_of_charity:
  fixes way charity charism :: "'g"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "higher way charism"
    "way = charity"
  shows "higher charity charism"
  using assms by metis

lemma immediate_union_with_the_last_end_outweighs_a_service_whose_purpose_is_to_prepare_someone_for_that_union:
  fixes sanctity service :: "'g"
    and unites prepares :: "'g \<Rightarrow> bool"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "unites sanctity"
    "prepares service"
    "\<forall> g h. unites g \<longrightarrow> prepares h \<longrightarrow> higher g h"
    "\<forall> g h. higher g h \<longrightarrow> \<not> higher h g"
  shows "higher sanctity service \<and> \<not> higher service sanctity"
proof -
  note p = sanctifying_grace_has_priority_by_its_end[where unites=unites and prepares=prepares and higher=higher and sanctifying=sanctity and charismatic=service, OF assms(1-3)]
  from p assms(4) show ?thesis by blast
qed

end
