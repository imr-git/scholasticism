theory Union_Benefit_And_Glory_Disputed
  imports Offices_Kinship_And_Generation_Disputed
begin

lemma the_inference_from_leaving_parents_assumes_every_such_departure_marks_a_greater_love:
  fixes leavesFor prefers :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent spouse :: "'p"
  assumes "leavesFor parent spouse"
    "\<forall> a b. leavesFor a b \<longrightarrow> prefers b a"
  shows "prefers spouse parent"
  using assms by blast

lemma the_objection_from_ephesians_treats_as_oneself_as_an_equality_of_degree:
  fixes degree :: "'p \<Rightarrow> 'r"
    and higher :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and self spouse parent :: "'p"
  assumes "degree spouse = degree self"
    "higher (degree self) (degree parent)"
  shows "higher (degree spouse) (degree parent)"
  using assms by simp

lemma multiple_reasons_rank_a_spouse_higher_on_the_objectors_assumed_count_of_the_two_friendships:
  fixes hasMoreReasons higher :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and spouse parent :: "'p"
  assumes "hasMoreReasons spouse parent"
    "\<forall> a b. hasMoreReasons a b \<longrightarrow> higher a b"
  shows "higher spouse parent"
  using assms by blast

lemma ranking_the_spouse_like_ones_own_body_transfers_the_ranking_of_the_body_if_the_measures_coincide:
  fixes degree :: "'p \<Rightarrow> 'r"
    and higher :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and parent body spouse :: "'p"
  assumes "higher (degree parent) (degree body)"
    "degree spouse = degree body"
  shows "higher (degree parent) (degree spouse)"
  using assms by simp

lemma forming_a_new_household_can_change_cohabitation_while_leaving_other_filial_assistance_due:
  fixes spouseHasPriority parentHasPriority :: "'taskOffice \<Rightarrow> bool"
    and household assistance :: "'taskOffice"
  assumes "spouseHasPriority household"
    "parentHasPriority assistance"
    "\<forall> taskOffice. parentHasPriority taskOffice \<longrightarrow> \<not> spouseHasPriority taskOffice"
  shows "spouseHasPriority household \<and> \<not> (\<forall> taskOffice. spouseHasPriority taskOffice)"
  using assms by blast

lemma self_love_can_supply_a_reason_for_conjugal_love_without_fixing_its_degree:
  "\<exists>(groundedIn :: bool \<Rightarrow> bool \<Rightarrow> bool) (degree :: bool \<Rightarrow> nat).
    groundedIn False True \<and> degree False \<noteq> degree True"
  by (intro exI[where x="\<lambda>act source. act = False \<and> source = True"]
            exI[where x="\<lambda>act. if act then (2::nat) else 1"]) simp

lemma the_reasons_for_parental_reverence_and_conjugal_intimacy_are_both_present_in_the_comparison:
  fixes greaterReverence closerUnion :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent spouse :: "'p"
  assumes "greaterReverence parent spouse"
    "closerUnion spouse parent"
    "\<forall> x y. closerUnion x y \<longrightarrow> \<not> closerUnion y x"
  shows "greaterReverence parent spouse \<and> \<not> closerUnion parent spouse"
  using assms by (rule reverence_for_parents_and_intimate_union_with_a_spouse_can_coexist)

lemma a_corporeal_union_can_explain_spousal_love_without_identifying_the_spouse_with_the_lovers_body:
  fixes unitedTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and loveOnAccountOfUnion :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and reference :: "'p \<Rightarrow> 'taskOffice"
    and husband wife :: "'p"
  assumes "unitedTo husband wife"
    "\<forall> a b. unitedTo a b \<longrightarrow> loveOnAccountOfUnion a b"
    "reference husband \<noteq> reference wife"
  shows "loveOnAccountOfUnion husband wife \<and> husband \<noteq> wife"
  using assms by blast

lemma the_initiative_of_the_benefactor_gives_the_recipient_a_reason_to_return_love:
  fixes firstInLoving givesReasonToReturn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and donor recipient :: "'p"
  assumes "firstInLoving donor recipient"
    "\<forall> x y. firstInLoving x y \<longrightarrow> givesReasonToReturn y x"
  shows "givesReasonToReturn recipient donor"
  using assms by blast

lemma a_differing_gravity_of_ingratitude_implies_a_differing_obligation_under_the_objectors_rule:
  fixes graverFailure strongerObligation :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and benefactor assisted :: "'p"
  assumes "graverFailure benefactor assisted"
    "\<forall> p q. graverFailure p q \<longrightarrow> strongerObligation p q"
  shows "strongerObligation benefactor assisted"
  using assms by blast

lemma the_examples_of_god_and_a_parent_establish_the_existence_of_highly_ranked_benefactors:
  fixes benefactor highlyRanked :: "'p \<Rightarrow> bool"
    and god parent :: "'p"
  assumes "benefactor god \<and> highlyRanked god"
    "benefactor parent \<and> highlyRanked parent"
    "god \<noteq> parent"
  shows "\<exists> a b. benefactor a \<and> highlyRanked a \<and> benefactor b \<and> highlyRanked b \<and> a \<noteq> b"
  using assms by blast

lemma aristotles_comparison_between_giver_and_recipient_excludes_equal_attachment_in_the_observed_case:
  fixes intensity :: "'p \<Rightarrow> 'p \<Rightarrow> 'r"
    and above :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and giver recipient :: "'p"
  assumes "above (intensity giver recipient) (intensity recipient giver)"
    "\<forall> x. \<not> above x x"
  shows "intensity giver recipient \<noteq> intensity recipient giver"
  using assms by metis

lemma being_prompted_to_return_a_benefit_and_initiating_one_spontaneously_can_have_different_sources:
  fixes promptedBy spontaneouslyInitiates :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and giver recipient :: "'p"
  assumes "promptedBy recipient giver"
    "spontaneouslyInitiates giver recipient"
    "\<forall> x y. spontaneouslyInitiates x y \<longrightarrow> \<not> promptedBy x y"
  shows "promptedBy recipient giver \<and> \<not> promptedBy giver recipient"
  using assms by blast

lemma a_stronger_debt_can_run_in_the_opposite_direction_from_greater_spontaneity:
  fixes moreOwed moreSpontaneous :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and returnLove initiatingLove :: "'d"
  assumes "moreOwed returnLove initiatingLove"
    "moreSpontaneous initiatingLove returnLove"
    "\<forall> x y. moreSpontaneous x y \<longrightarrow> \<not> moreSpontaneous y x"
  shows "\<not> (\<forall> x y. moreOwed x y \<longrightarrow> moreSpontaneous x y)"
  using assms by blast

lemma a_great_benefactor_and_a_recipient_of_a_smaller_gift_block_an_unqualified_ranking_of_recipients_and_givers:
  fixes benefactor recipient :: "'p \<Rightarrow> bool"
    and prefers :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent personHelped :: "'p"
  assumes "benefactor parent"
    "recipient personHelped"
    "prefers parent personHelped"
    "\<forall> x y. prefers x y \<longrightarrow> \<not> prefers y x"
  shows "\<not> (\<forall> r g. recipient r \<longrightarrow> benefactor g \<longrightarrow> prefers r g)"
  using assms by blast

lemma augustines_order_of_goods_places_the_better_neighbor_first_if_goodness_is_the_sole_comparison:
  fixes better preferredInGlory :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and betterNeighbor self :: "'p"
  assumes "better betterNeighbor self"
    "\<forall> a b. better a b \<longrightarrow> preferredInGlory a b"
  shows "preferredInGlory betterNeighbor self"
  using assms by blast

lemma the_blessed_will_for_the_better_person_a_greater_good_if_conformity_preserves_the_divine_allocation:
  fixes better hasGreaterGood wishedGreaterGood :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "better one other"
    "\<forall> x y. better x y \<longrightarrow> hasGreaterGood x y"
    "\<forall> x y. hasGreaterGood x y \<longrightarrow> wishedGreaterGood x y"
  shows "wishedGreaterGood one other"
  using assms by blast

lemma a_ranking_entirely_by_nearness_to_god_can_give_a_stranger_priority_over_a_relative:
  fixes nearerGod preferred :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and stranger relative :: "'p"
  assumes "nearerGod stranger relative"
    "\<forall> a b. nearerGod a b \<longrightarrow> preferred a b"
  shows "preferred stranger relative"
  using assms by blast

lemma a_natural_order_survives_if_glory_perfects_the_relevant_natural_disposition:
  fixes naturalDisposition perfectedInGlory remains :: "'d \<Rightarrow> bool"
    and selfLove :: "'d"
  assumes "naturalDisposition selfLove"
    "\<forall> x. naturalDisposition x \<longrightarrow> perfectedInGlory x"
    "\<forall> x. perfectedInGlory x \<longrightarrow> remains x"
  shows "remains selfLove"
  using assms by blast

lemma the_perfection_of_charity_orders_the_blessed_persons_own_mind_to_god:
  fixes perfectlyOrdered directsOwnMind rightlyLovesSelf :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "perfectlyOrdered blessed"
    "\<forall> p. perfectlyOrdered p \<longrightarrow> directsOwnMind p"
    "\<forall> p. directsOwnMind p \<longrightarrow> rightlyLovesSelf p"
  shows "rightlyLovesSelf blessed"
  using assms by blast

lemma an_order_in_the_good_wished_leaves_the_order_in_intensity_open:
  fixes greaterGood greaterIntensity :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and better self :: "'p"
  assumes "greaterGood better self"
    "greaterIntensity self better"
    "\<forall> x y. greaterIntensity x y \<longrightarrow> \<not> greaterIntensity y x"
  shows "\<not> (\<forall> x y. greaterGood x y \<longrightarrow> greaterIntensity x y)"
  using assms by (rule comparisons_from_the_object_and_from_the_lover_can_run_in_different_directions)

lemma the_counterpossible_about_gods_goodness_for_the_person_makes_the_relation_to_the_agent_explicit:
  fixes godIsGoodFor godIsEntireReason :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "godIsEntireReason person"
    "\<forall> p. \<not> godIsGoodFor p \<longrightarrow> \<not> godIsEntireReason p"
  shows "\<not> \<not> godIsGoodFor person"
  using assms by blast

end
