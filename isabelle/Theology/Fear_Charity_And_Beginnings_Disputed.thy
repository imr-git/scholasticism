theory Fear_Charity_And_Beginnings_Disputed
  imports Objects_And_Directions_Of_Fear_Disputed
begin

lemma identity_of_habit_across_formed_and_unformed_faith_transfers_to_fear_only_by_an_analogy:
  fixes kind :: "'h \<Rightarrow> 'k"
    and formedFaith unformedFaith filial servile :: "'h"
  assumes "kind formedFaith = kind unformedFaith"
    "kind formedFaith = kind unformedFaith \<longrightarrow> kind filial = kind servile"
  shows "kind filial = kind servile"
  using assms by blast

lemma a_single_material_object_would_identify_the_fears_only_if_it_uniquely_specified_their_kind:
  fixes objectOf :: "'f \<Rightarrow> 'g"
    and kind :: "'f \<Rightarrow> 'k"
    and filial servile :: "'f"
  assumes "objectOf filial = objectOf servile"
    "\<forall> x y. objectOf x = objectOf y \<longrightarrow> kind x = kind y"
  shows "kind filial = kind servile"
  using assms by blast

lemma unity_of_hope_across_two_benefits_gives_unity_of_fear_only_if_the_relations_to_god_match:
  fixes sharesGroundOfHope :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and sharesGroundOfFear :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and fruition benefit :: "'g"
    and separation penalty :: "'f"
  assumes "sharesGroundOfHope fruition benefit"
    "sharesGroundOfHope fruition benefit \<longrightarrow> sharesGroundOfFear separation penalty"
  shows "sharesGroundOfFear separation penalty"
  using assms by blast

lemma augustines_identification_of_two_fears_excludes_their_being_one_under_his_count:
  fixes augustinianKind :: "'f \<Rightarrow> 'k"
    and servile filial :: "'f"
    and first second :: "'k"
  assumes "augustinianKind servile = first"
    "augustinianKind filial = second"
    "first \<noteq> second"
  shows "servile \<noteq> filial"
  using assms by metis

lemma the_argument_from_faith_breaks_at_the_difference_of_formal_objects_in_fear:
  fixes objectOf :: "'f \<Rightarrow> 'e"
    and servile filial :: "'f"
    and penalty fault :: "'e"
  assumes "objectOf servile = penalty"
    "objectOf filial = fault"
    "penalty \<noteq> fault"
  shows "servile \<noteq> filial"
  using assms by (rule penalty_and_offense_distinguish_the_formal_objects_of_fear)

lemma a_common_terminus_can_enter_two_relations_in_opposed_directions:
  fixes source target :: "'m \<Rightarrow> 't"
    and outwards inwards :: "'m"
    and white other :: "'t"
  assumes "source outwards = white"
    "target inwards = white"
    "source inwards = other"
    "white \<noteq> other"
  shows "source outwards = target inwards \<and> outwards \<noteq> inwards"
  using assms by metis

lemma several_goods_can_be_hoped_from_one_source_although_the_moral_evil_of_fault_has_another_origin:
  fixes hopedFrom causedBy :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and fruition benefit fault :: "'g"
    and god :: "'p"
  assumes "hopedFrom fruition god"
    "hopedFrom benefit god"
    "\<not> causedBy fault god"
  shows "(\<exists> p. hopedFrom fruition p \<and> hopedFrom benefit p) \<and> \<not> causedBy fault god"
  using assms by blast

lemma the_augustinian_expulsion_formula_excludes_all_penalty_fear_only_if_it_is_identified_with_what_is_expelled:
  fixes inCharity hasPreparingFear fearsPenalty :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. inCharity p \<longrightarrow> \<not> hasPreparingFear p"
    "\<forall> p. fearsPenalty p \<longrightarrow> hasPreparingFear p"
  shows "\<forall> p. inCharity p \<longrightarrow> \<not> fearsPenalty p"
  using assms by blast

lemma freedom_in_the_spirit_rules_out_servitude_through_the_two_pauline_premises:
  fixes inCharity hasSpirit freeInSpirit inServitude :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. inCharity p \<longrightarrow> hasSpirit p"
    "\<forall> p. hasSpirit p \<longrightarrow> freeInSpirit p"
    "\<forall> p. freeInSpirit p \<longrightarrow> \<not> inServitude p"
  shows "\<forall> p. inCharity p \<longrightarrow> \<not> inServitude p"
  using assms by blast

lemma the_argument_from_self_love_depends_on_identifying_ordinary_self_concern_with_the_rival_love_of_self:
  fixes fearsPenalty lovesSelfAsFinal lovesGodAboveSelf :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. fearsPenalty p \<longrightarrow> lovesSelfAsFinal p"
    "\<forall> p. lovesGodAboveSelf p \<longrightarrow> \<not> lovesSelfAsFinal p"
  shows "\<forall> p. lovesGodAboveSelf p \<longrightarrow> \<not> fearsPenalty p"
  using assms by blast

lemma the_gift_argument_preserves_the_feature_of_fear_attributed_to_the_spirit:
  fixes fromSpirit persistsWithCharity :: "'f \<Rightarrow> bool"
    and fearOfPenalty :: "'f"
  assumes "fromSpirit fearOfPenalty"
    "\<forall> f. fromSpirit f \<longrightarrow> persistsWithCharity f"
  shows "persistsWithCharity fearOfPenalty"
  using assms by blast

lemma limiting_augustines_expulsion_to_servility_allows_penalty_to_remain_a_subordinate_evil:
  fixes inCharity fearsPenalty makesPenaltyChief :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "inCharity person"
    "fearsPenalty person"
    "\<forall> p. inCharity p \<longrightarrow> \<not> makesPenaltyChief p"
  shows "fearsPenalty person \<and> \<not> makesPenaltyChief person"
  using assms by (rule a_penalty_can_be_feared_under_charity_as_a_subordinate_evil)

lemma both_remaining_objections_target_a_servile_priority_and_leave_room_for_subordinate_self_concern:
  fixes freeInSpirit lovesGodAboveSelf avoidsPenalty treatsSelfAsEnd :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "freeInSpirit person"
    "lovesGodAboveSelf person"
    "avoidsPenalty person"
    "\<forall> p. lovesGodAboveSelf p \<longrightarrow> \<not> treatsSelfAsEnd p"
  shows "\<exists> p. freeInSpirit p \<and> avoidsPenalty p \<and> \<not> treatsSelfAsEnd p"
  using assms by blast

lemma an_appetitive_act_cannot_be_a_part_of_wisdom_under_a_strictly_intellectual_part_test:
  fixes appetitive intellectualPart startOfWisdom :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "appetitive fear"
    "\<forall> a. appetitive a \<longrightarrow> \<not> intellectualPart a"
    "\<forall> a. startOfWisdom a \<longrightarrow> intellectualPart a"
  shows "\<not> startOfWisdom fear"
  using assms by blast

lemma literal_identity_in_job_would_preclude_being_ones_own_beginning:
  fixes begins :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and fear wisdom :: "'x"
  assumes "fear = wisdom"
    "\<forall> x. \<not> begins x x"
  shows "\<not> begins fear wisdom"
  using assms by metis

lemma an_earlier_faith_excludes_fear_only_as_an_absolutely_first_item:
  fixes precedes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and absolutelyFirst :: "'v \<Rightarrow> bool"
    and faith fear :: "'v"
  assumes "precedes faith fear"
    "\<forall> v. absolutelyFirst v \<longrightarrow> (\<forall> w. \<not> precedes w v)"
  shows "\<not> absolutelyFirst fear"
  using assms by blast

lemma the_psalms_attribution_of_an_initial_role_to_fear_can_be_read_in_the_practical_order:
  fixes namedAsBeginning practicalPreparation :: "'v \<Rightarrow> bool"
    and fear :: "'v"
  assumes "namedAsBeginning fear"
    "\<forall> v. namedAsBeginning v \<longrightarrow> practicalPreparation v"
  shows "\<exists> v. namedAsBeginning v \<and> practicalPreparation v"
  using assms by blast

lemma exclusion_from_wisdoms_intellectual_essence_leaves_its_first_practical_operation_available:
  fixes intellectualConstituent preparesPractice :: "'v \<Rightarrow> bool"
    and fear :: "'v"
  assumes "\<not> intellectualConstituent fear"
    "preparesPractice fear"
  shows "\<not> (\<forall> v. preparesPractice v \<longrightarrow> intellectualConstituent v)"
  using assms by blast

lemma the_root_image_preserves_its_initial_office_without_requiring_identity_with_the_whole_tree:
  fixes givesRiseTo namedForWhole :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and root tree :: "'x"
  assumes "givesRiseTo root tree"
    "\<forall> x y. givesRiseTo x y \<longrightarrow> namedForWhole x y"
    "root \<noteq> tree"
  shows "\<exists> x y. namedForWhole x y \<and> x \<noteq> y"
  using assms by blast

lemma faith_and_fear_can_each_be_a_beginning_with_different_offices:
  fixes suppliesArticles initiatesPractice :: "'v \<Rightarrow> bool"
    and faith fear :: "'v"
  assumes "suppliesArticles faith"
    "initiatesPractice fear"
    "\<not> suppliesArticles fear"
  shows "faith \<noteq> fear \<and> initiatesPractice fear"
  using assms by (rule a_first_operation_and_a_first_principle_have_different_roles)

lemma beginnings_and_effects_of_love_are_distinct_under_one_asymmetric_order:
  fixes begins :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and initial filial love :: "'v"
  assumes "begins initial love"
    "begins love filial"
    "\<forall> x y. begins x y \<longrightarrow> \<not> begins y x"
  shows "initial \<noteq> filial"
  using assms by metis

lemma the_shared_penalty_object_gives_the_objection_only_if_it_identifies_initial_fear_with_servile_fear:
  fixes kind :: "'f \<Rightarrow> 'k"
    and fearsPenalty :: "'f \<Rightarrow> bool"
    and initial servile filial :: "'f"
  assumes "fearsPenalty initial \<and> fearsPenalty servile"
    "\<forall> x y. fearsPenalty x \<longrightarrow> fearsPenalty y \<longrightarrow> kind x = kind y"
    "kind servile \<noteq> kind filial"
  shows "kind initial \<noteq> kind filial"
  using assms by metis

lemma the_midpoint_objection_uses_a_symmetric_conception_of_intermediation:
  fixes kind :: "'f \<Rightarrow> 'k"
    and between :: "'f \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
    and initial servile filial :: "'f"
  assumes "between initial servile filial"
    "\<forall> m x y. between m x y \<longrightarrow> kind m \<noteq> kind x \<and> kind m \<noteq> kind y"
  shows "kind initial \<noteq> kind filial"
  using assms by blast

lemma difference_in_degree_of_charity_can_distinguish_stages_without_distinguishing_their_formal_object:
  fixes objectOf :: "'f \<Rightarrow> 'e"
    and degree :: "'f \<Rightarrow> 'd"
    and beginning mature :: "'f"
  assumes "objectOf beginning = objectOf mature"
    "degree beginning \<noteq> degree mature"
  shows "beginning \<noteq> mature \<and> objectOf beginning = objectOf mature"
  using assms by (rule initial_and_perfect_filial_fear_can_differ_only_in_state)

lemma preparing_for_mature_charity_does_not_require_complete_absence_of_charity_at_the_beginning:
  fixes hasCharity hasMatureCharity disposedToMaturity :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "hasCharity beginner"
    "\<not> hasMatureCharity beginner"
    "disposedToMaturity beginner"
  shows "\<exists> p. hasCharity p \<and> disposedToMaturity p \<and> \<not> hasMatureCharity p"
  using assms by blast

lemma an_additional_penalty_motive_does_not_exclude_the_beginners_love_of_justice:
  fixes lovesJustice fearsPenalty :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "lovesJustice beginner"
    "fearsPenalty beginner"
  shows "\<not> (\<forall> p. fearsPenalty p \<longrightarrow> \<not> lovesJustice p)"
  using assms by blast

lemma a_stage_between_absence_and_maturity_can_share_the_kind_of_what_is_mature:
  fixes hasKind :: "'s \<Rightarrow> 'k \<Rightarrow> bool"
    and absent beginning mature :: "'s"
    and filial :: "'k"
  assumes "hasKind beginning filial"
    "hasKind mature filial"
    "\<not> hasKind absent filial"
  shows "\<exists> k. hasKind beginning k \<and> hasKind mature k \<and> \<not> hasKind absent k"
  using assms by blast

end
