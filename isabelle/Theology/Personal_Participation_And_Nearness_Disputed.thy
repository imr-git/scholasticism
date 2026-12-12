theory Personal_Participation_And_Nearness_Disputed
  imports Source_And_Measure_Of_Priority_Disputed
begin

lemma the_objector_measures_love_of_neighbor_and_self_by_their_respective_nearness_to_god:
  fixes closerToGod shouldPrefer :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and neighbor person :: "'p"
  assumes "closerToGod neighbor person"
    "\<forall> x y. closerToGod x y \<longrightarrow> shouldPrefer x y"
  shows "shouldPrefer neighbor person"
  using assms by blast

lemma the_argument_from_proverbs_reads_acceptance_of_a_loss_as_priority_for_the_friend:
  fixes bearsLossFor prefersOther :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person friend :: "'p"
  assumes "bearsLossFor person friend"
    "\<forall> x y. bearsLossFor x y \<longrightarrow> prefersOther x y"
  shows "prefersOther person friend"
  using assms by blast

lemma denying_that_charity_seeks_its_own_excludes_self_preference_on_the_objectors_interpretation:
  fixes seeksOwnAdvantage lovesSelfMost :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "\<not> seeksOwnAdvantage agent"
    "\<forall> p. lovesSelfMost p \<longrightarrow> seeksOwnAdvantage p"
  shows "\<not> lovesSelfMost agent"
  using assms by blast

lemma neighbor_love_modeled_on_self_love_receives_the_objects_order_if_the_exemplar_takes_precedence:
  fixes modeledOn prior :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and selfLove neighborLove :: "'l"
  assumes "modeledOn neighborLove selfLove"
    "\<forall> a b. modeledOn a b \<longrightarrow> prior b a"
  shows "prior selfLove neighborLove"
  using assms by blast

lemma the_better_neighbors_nearness_to_god_can_coexist_with_a_different_nearness_to_the_lover:
  fixes closerToGod closerToAgent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person betterNeighbor :: "'p"
  assumes "closerToGod betterNeighbor person"
    "closerToAgent person betterNeighbor"
    "\<forall> x y. closerToAgent x y \<longrightarrow> \<not> closerToAgent y x"
  shows "\<not> (\<forall> x y. closerToGod x y \<longrightarrow> closerToAgent x y)"
  using assms by blast

lemma an_aim_to_free_a_friend_does_not_make_a_choice_contrary_to_beatitude_permissible:
  fixes rescueAim rejectsBeatitude permissible :: "'a \<Rightarrow> bool"
    and means :: "'a"
  assumes "rescueAim means"
    "rejectsBeatitude means"
    "\<forall> a. permissible a \<longrightarrow> \<not> rejectsBeatitude a"
  shows "rescueAim means \<and> \<not> permissible means"
  using assms by (rule rescuing_a_neighbor_does_not_warrant_rejecting_ones_own_final_good)

lemma augustines_reading_of_what_is_ones_own_expresses_priority_for_the_common_good:
  fixes groundedIn prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and privateGood commonGood :: "'g"
  assumes "groundedIn privateGood commonGood"
    "\<forall> x y. groundedIn x y \<longrightarrow> prior y x"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "\<not> prior privateGood commonGood"
  using assms by (rule the_common_good_has_priority_even_for_a_participant_in_it)

lemma the_inference_to_preferring_a_neighbors_body_requires_priority_to_distribute_to_every_part:
  fixes partOf prior :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and neighbor neighborsBody myBody :: "'o"
  assumes "prior neighbor myBody"
    "partOf neighborsBody neighbor"
    "\<forall> x y z. prior x z \<longrightarrow> partOf y x \<longrightarrow> prior y z"
  shows "prior neighborsBody myBody"
  using assms by blast

lemma the_objection_from_intimacy_with_ones_own_body_needs_constitutive_nearness_to_fix_charitys_rank:
  fixes nearerToSoul priority :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and body neighbor :: "'o"
  assumes "nearerToSoul body neighbor"
    "\<forall> x y. nearerToSoul x y \<longrightarrow> priority x y"
  shows "priority body neighbor"
  using assms by blast

lemma the_objection_from_supererogation_needs_a_universal_duty_of_bodily_risk_as_a_test_of_priority:
  fixes boundToRisk prioritizesNeighbor :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> boundToRisk person"
    "\<forall> p. prioritizesNeighbor p \<longrightarrow> boundToRisk p"
  shows "\<not> prioritizesNeighbor person"
  using assms by blast

lemma augustines_comparison_excludes_the_reversed_priority_of_ones_body:
  fixes prior :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and neighbor ownBody :: "'o"
  assumes "prior neighbor ownBody"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "\<not> prior ownBody neighbor"
  using assms by blast

lemma the_principal_part_governs_the_comparison_when_neighbor_names_the_whole:
  fixes principal :: "'o \<Rightarrow> 'o"
    and prior :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and neighbor soul myBody :: "'o"
  assumes "principal neighbor = soul"
    "prior (principal neighbor) myBody"
  shows "prior soul myBody"
  using assms by simp

lemma constitutive_nearness_and_fellowship_in_beatitude_can_order_body_and_neighbor_differently:
  fixes constitutivelyNearer nearerInBeatitude :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and body neighbor :: "'o"
  assumes "constitutivelyNearer body neighbor"
    "nearerInBeatitude neighbor body"
    "\<forall> x y. nearerInBeatitude x y \<longrightarrow> \<not> nearerInBeatitude y x"
  shows "\<not> (\<forall> x y. constitutivelyNearer x y \<longrightarrow> nearerInBeatitude x y)"
  using assms by blast

lemma a_special_responsibility_can_make_a_sacrificial_act_due_without_imposing_it_in_every_case:
  fixes responsible boundToOffer :: "'p \<Rightarrow> bool"
    and entrusted ordinary :: "'p"
  assumes "responsible entrusted"
    "\<forall> p. responsible p \<longrightarrow> boundToOffer p"
    "\<not> boundToOffer ordinary"
  shows "(\<exists> p. boundToOffer p) \<and> \<not> (\<forall> p. boundToOffer p)"
  using assms by blast

lemma augustines_limited_opportunities_for_assistance_are_compatible_with_wishing_a_good_to_everyone:
  fixes goodwill receivesHelp :: "'p \<Rightarrow> bool"
    and distant :: "'p"
  assumes "\<forall> p. goodwill p"
    "\<not> receivesHelp distant"
  shows "\<exists> p. goodwill p \<and> \<not> receivesHelp p"
  using assms by blast

lemma a_single_divine_reason_yields_equal_degrees_only_if_it_determines_all_differences_in_loving:
  fixes reason :: "'p \<Rightarrow> 'g"
    and intensity :: "'p \<Rightarrow> 'r"
    and god :: "'g"
    and a b :: "'p"
  assumes "reason a = god"
    "reason b = god"
    "\<forall> x y. reason x = reason y \<longrightarrow> intensity x = intensity y"
  shows "intensity a = intensity b"
  using assms by metis

lemma the_aristotelian_objection_equates_wishing_all_people_one_end_with_equal_love:
  fixes wished :: "'p \<Rightarrow> 'g"
    and degree :: "'p \<Rightarrow> 'r"
    and endGood :: "'g"
    and a b :: "'p"
  assumes "\<forall> p. wished p = endGood"
    "\<forall> p q. wished p = wished q \<longrightarrow> degree p = degree q"
  shows "degree a = degree b"
  using assms by metis

lemma a_comparison_of_gravity_indicates_a_difference_in_obligations_under_the_argument_from_leviticus:
  fixes graverOffense strongerObligation :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent other :: "'p"
  assumes "graverOffense parent other"
    "\<forall> p q. graverOffense p q \<longrightarrow> strongerObligation p q"
  shows "strongerObligation parent other"
  using assms by blast

lemma universal_goodwill_does_not_force_every_attachment_to_have_one_intensity:
  fixes wished :: "'p \<Rightarrow> 'g"
    and intensity :: "'p \<Rightarrow> 'r"
    and endGood :: "'g"
    and near far :: "'p"
  assumes "\<forall> p. wished p = endGood"
    "intensity near \<noteq> intensity far"
  shows "wished near = wished far \<and> \<not> (\<forall> a b. intensity a = intensity b)"
  using assms by metis

lemma one_reference_to_god_can_ground_a_comparison_between_differently_related_neighbors:
  fixes better closerToGod greaterByObject :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "better one other"
    "\<forall> p q. better p q \<longrightarrow> closerToGod p q"
    "\<forall> p q. closerToGod p q \<longrightarrow> greaterByObject p q"
  shows "greaterByObject one other"
  using assms by blast

lemma measuring_by_the_wished_good_alone_yields_equality_in_that_respect:
  fixes wished :: "'p \<Rightarrow> 'g"
    and commonEnd :: "'g"
    and one other :: "'p"
  assumes "\<forall> p. wished p = commonEnd"
  shows "wished one = wished other"
  using assms by simp

lemma the_objections_purity_test_treats_any_ground_for_opposition_as_a_defect_in_the_whole_object:
  fixes possibleOpposition :: "'p \<Rightarrow> bool"
    and higher :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and kin goodPerson :: "'p"
  assumes "possibleOpposition kin"
    "\<not> possibleOpposition goodPerson"
    "\<forall> p q. \<not> possibleOpposition p \<longrightarrow> possibleOpposition q \<longrightarrow> higher p q"
  shows "higher goodPerson kin"
  using assms by blast

lemma literal_identity_of_divine_and_human_rankings_would_transfer_the_divine_comparison:
  fixes divinePreference humanPreference :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and better relative :: "'p"
  assumes "divinePreference better relative"
    "\<forall> p q. divinePreference p q \<longrightarrow> humanPreference p q"
  shows "humanPreference better relative"
  using assms by blast

lemma the_object_only_comparison_ranks_the_person_nearer_to_the_good_shared_in_friendship:
  fixes closerToBeatitude higherByFoundingGood :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and better relative :: "'p"
  assumes "closerToBeatitude better relative"
    "\<forall> x y. closerToBeatitude x y \<longrightarrow> higherByFoundingGood x y"
  shows "higherByFoundingGood better relative"
  using assms by blast

lemma special_household_care_can_indicate_a_distinct_priority_of_affection:
  fixes specialCare specialAffection :: "'p \<Rightarrow> bool"
    and householder :: "'p"
  assumes "specialCare householder"
    "\<forall> p. specialCare p \<longrightarrow> specialAffection p"
  shows "specialAffection householder"
  using assms by blast

lemma opposing_the_obstacle_in_a_relative_does_not_entail_rejecting_the_kinship_itself:
  fixes opposes :: "'r \<Rightarrow> bool"
    and obstacle kinship :: "'r"
  assumes "opposes obstacle"
    "\<not> opposes kinship"
  shows "obstacle \<noteq> kinship"
  using assms by blast

lemma proportional_conformity_can_preserve_the_relation_to_ones_own_without_copying_every_divine_wish:
  fixes appropriate wishes :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and human god :: "'p"
    and task :: "'o"
  assumes "appropriate human task"
    "\<forall> p x. appropriate p x \<longrightarrow> wishes p x"
    "\<not> wishes god task"
  shows "wishes human task \<and> \<not> wishes god task"
  using assms by blast

lemma comparisons_from_the_object_and_from_the_lover_can_run_in_different_directions:
  fixes greaterGood greaterIntensity :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and better relative :: "'p"
  assumes "greaterGood better relative"
    "greaterIntensity relative better"
    "\<forall> x y. greaterIntensity x y \<longrightarrow> \<not> greaterIntensity y x"
  shows "\<not> (\<forall> x y. greaterGood x y \<longrightarrow> greaterIntensity x y)"
  using assms by blast

end
