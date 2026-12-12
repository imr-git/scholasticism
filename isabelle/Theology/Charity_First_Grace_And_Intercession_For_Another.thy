theory Charity_First_Grace_And_Intercession_For_Another
  imports The_Witness_Of_The_Innocents_And_The_Virtues_Of_Testimony_Disputed The_Divine_Order_Adoption_And_The_Ground_Of_Merit
begin

lemma each_virtues_production_of_an_act_would_give_all_virtues_equal_priority_only_if_productivity_set_their_whole_order:
  fixes love courage :: "'v"
    and productive :: "'v \<Rightarrow> bool"
    and equalInMerit :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "productive love \<and> productive courage"
    "\<forall> x y. productive x \<longrightarrow> productive y \<longrightarrow> equalInMerit x y"
  shows "equalInMerit love courage"
  using assms by blast

lemma a_virtue_that_acts_about_a_means_can_receive_its_direction_from_the_virtue_of_the_end:
  fixes love courage :: "'v"
    and deed :: "'a"
    and commands :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and elicits orders :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "commands love courage"
    "elicits courage deed"
    "\<forall> x y a. commands x y \<longrightarrow> elicits y a \<longrightarrow> orders x a"
  shows "elicits courage deed \<and> orders love deed"
  using assms by blast

lemma the_ease_that_comes_from_love_would_reduce_reward_if_every_kind_of_difficulty_were_its_measure:
  fixes deed :: "'a"
    and madeEasier lessLabor lessMerit :: "'a \<Rightarrow> bool"
  assumes "madeEasier deed"
    "\<forall> a. madeEasier a \<longrightarrow> lessLabor a"
    "\<forall> a. lessLabor a \<longrightarrow> lessMerit a"
  shows "lessMerit deed"
  using assms by blast

lemma love_can_remove_reluctant_toil_while_enabling_a_greater_undertaking:
  fixes deed :: "'a"
    and doneInLove greatAct reluctantToil :: "'a \<Rightarrow> bool"
  assumes "doneInLove deed"
    "greatAct deed"
    "\<forall> a. doneInLove a \<longrightarrow> \<not> reluctantToil a"
  shows "(greatAct deed \<and> \<not> reluctantToil deed) \<and> \<not> (\<forall> a. greatAct a \<longrightarrow> reluctantToil a)"
  using assms by blast

lemma the_action_of_the_martyr_would_make_fortitude_the_principal_source_if_eliciting_the_act_were_the_sole_criterion:
  fixes courage :: "'v"
    and witness :: "'a"
    and exemplary :: "'a \<Rightarrow> bool"
    and elicits :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and principal :: "'v \<Rightarrow> bool"
  assumes "exemplary witness \<and> elicits courage witness"
    "\<forall> v a. exemplary a \<longrightarrow> elicits v a \<longrightarrow> principal v"
  shows "principal courage"
  using assms by blast

lemma the_martyrs_act_can_be_elicited_by_fortitude_while_charity_orders_it_to_a_reward:
  fixes witness :: "'a"
    and courageous loved directed meritorious :: "'a \<Rightarrow> bool"
  assumes "courageous witness"
    "loved witness"
    "\<forall> a. loved a \<longrightarrow> directed a"
    "\<forall> a. loved a \<longrightarrow> directed a \<longrightarrow> meritorious a"
  shows "(courageous witness \<and> meritorious witness) \<and> directed witness"
proof -
  note martyr = an_act_elicited_by_fortitude_can_receive_its_meritorious_order_from_charity[where witness=witness and elicitedByFortitude=courageous and commandedByCharity=loved and directedToGlory=directed and meritorious=meritorious, OF assms]
  from martyr assms(2,3) show ?thesis by blast
qed

lemma joining_the_two_johannine_sayings_connects_love_divine_manifestation_and_eternal_life:
  fixes disciple :: "'p"
    and loves receivesManifestation knowsGod orderedToLife :: "'p \<Rightarrow> bool"
  assumes "loves disciple"
    "\<forall> p. loves p \<longrightarrow> receivesManifestation p"
    "\<forall> p. receivesManifestation p \<longrightarrow> knowsGod p"
    "\<forall> p. knowsGod p \<longrightarrow> orderedToLife p"
  shows "receivesManifestation disciple \<and> orderedToLife disciple"
  using assms by blast

lemma charity_orders_other_virtues_to_the_end_of_merit_and_intensifies_the_voluntary_character_required_for_merit:
  fixes deed :: "'a"
    and commanded directed meritorious ready :: "'a \<Rightarrow> bool"
  assumes "commanded deed"
    "\<forall> a. commanded a \<longrightarrow> directed a"
    "\<forall> a. commanded a \<longrightarrow> directed a \<longrightarrow> meritorious a"
    "\<forall> a. commanded a \<longrightarrow> ready a"
  shows "(directed deed \<and> meritorious deed) \<and> ready deed"
proof -
  note directedMerit = charity_orders_acts_of_other_virtues_to_the_merited_end[where act=deed and commandedByCharity=commanded and directedToGlory=directed and meritorious=meritorious, OF assms(1-3)]
  from directedMerit assms(1,2,4) show ?thesis by blast
qed

lemma identifying_the_justifying_gift_with_first_grace_gives_the_objection_only_if_faith_merits_that_gift:
  fixes justification firstGrace :: "'g"
    and earnedByFaith :: "'g \<Rightarrow> bool"
  assumes "earnedByFaith justification"
    "justification = firstGrace"
  shows "earnedByFaith firstGrace"
  using assms by metis

lemma the_beginning_of_faith_received_from_god_cannot_earn_its_own_prior_principle:
  fixes gift assent :: "'e"
    and before earns :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "before gift assent"
    "\<forall> a r. earns a r \<longrightarrow> before a r"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "before gift assent \<and> \<not> earns assent gift"
  using assms by blast

lemma requiring_a_recipient_to_be_worthy_beforehand_would_supply_the_objections_claim_of_condign_merit:
  fixes recipient :: "'p"
    and receives worthyBefore earned :: "'p \<Rightarrow> bool"
  assumes "receives recipient"
    "\<forall> p. receives p \<longrightarrow> worthyBefore p"
    "\<forall> p. worthyBefore p \<longrightarrow> earned p"
  shows "earned recipient"
  using assms by blast

lemma grace_can_make_the_recipient_worthy_whose_worthiness_did_not_precede_the_gift:
  fixes recipient :: "'p"
    and receives worthyAfter worthyBefore :: "'p \<Rightarrow> bool"
  assumes "receives recipient"
    "\<forall> p. receives p \<longrightarrow> worthyAfter p"
    "\<not> worthyBefore recipient"
  shows "worthyAfter recipient \<and> \<not> (\<forall> p. receives p \<longrightarrow> worthyBefore p)"
  using assms by blast

lemma the_horse_example_would_apply_if_a_later_use_could_earn_even_the_gift_that_makes_every_meritorious_use_possible:
  fixes horse grace :: "'g"
    and acceptedThenUsed retrospectivelyEarned :: "'g \<Rightarrow> bool"
  assumes "acceptedThenUsed horse \<and> acceptedThenUsed grace"
    "\<forall> x y. acceptedThenUsed x \<longrightarrow> acceptedThenUsed y \<longrightarrow> retrospectivelyEarned x \<longrightarrow> retrospectivelyEarned y"
    "retrospectivelyEarned horse"
  shows "retrospectivelyEarned grace"
  using assms by blast

lemma service_with_a_received_horse_does_not_make_the_horse_the_principle_of_every_good_act_of_its_rider:
  fixes horse grace :: "'g"
    and otherGood :: "'a"
    and good :: "'a \<Rightarrow> bool"
    and depends :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "good otherGood"
    "\<not> depends otherGood horse"
    "\<forall> a. good a \<longrightarrow> depends a grace"
  shows "(depends otherGood grace \<and> \<not> depends otherGood horse) \<and> horse \<noteq> grace"
  using assms by metis

lemma pauls_difference_between_crediting_as_a_gift_and_crediting_as_wages_excludes_first_grace_as_earned_wages:
  fixes firstGift :: "'g"
    and freeGift dueAsWages merited :: "'g \<Rightarrow> bool"
  assumes "freeGift firstGift"
    "\<forall> g. freeGift g \<longrightarrow> \<not> dueAsWages g"
    "\<forall> g. merited g \<longrightarrow> dueAsWages g"
  shows "\<not> merited firstGift"
  using assms by blast

lemma a_later_reward_can_presuppose_a_grace_but_that_grace_cannot_be_its_own_first_earned_gift:
  fixes firstGift later :: "'g"
    and first merited hasEarlierGrace :: "'g \<Rightarrow> bool"
  assumes "first firstGift"
    "\<forall> g. first g \<longrightarrow> \<not> hasEarlierGrace g"
    "\<forall> g. merited g \<longrightarrow> hasEarlierGrace g"
    "merited later"
  shows "(\<not> merited firstGift \<and> hasEarlierGrace later) \<and> firstGift \<noteq> later"
proof -
  note firstGiftFree = first_grace_cannot_be_the_reward_of_an_earlier_graced_work[where g=firstGift and first=first and merited=merited and hasEarlierGrace=hasEarlierGrace, OF assms(1-3)]
  from firstGiftFree assms(3,4) show ?thesis by metis
qed

lemma the_friends_faith_in_the_paralytics_healing_requires_a_further_step_to_establish_strict_merit_for_another:
  fixes friend patient :: "'p"
    and aids strictClaim :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and forgiven :: "'p \<Rightarrow> bool"
  assumes "aids friend patient \<and> forgiven patient"
    "\<forall> p q. aids p q \<longrightarrow> forgiven q \<longrightarrow> strictClaim p q"
  shows "strictClaim friend patient"
  using assms by blast

lemma the_efficacy_of_anothers_faith_can_be_explained_by_congruity_while_condign_entitlement_requires_a_further_title:
  fixes friend patient :: "'p"
    and helps fitting strictClaim hasTitle :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "helps friend patient"
    "\<forall> p q. helps p q \<longrightarrow> fitting p q"
    "\<not> hasTitle friend patient"
    "\<forall> p q. strictClaim p q \<longrightarrow> hasTitle p q"
  shows "fitting friend patient \<and> \<not> strictClaim friend patient"
  using assms by blast

lemma the_effective_prayer_for_anothers_salvation_in_james_would_yield_strict_merit_under_a_transfer_from_petition_to_title:
  fixes intercessor neighbor :: "'p"
    and prays savingAid strictMerit :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "prays intercessor neighbor"
    "\<forall> p q. prays p q \<longrightarrow> savingAid p q"
    "\<forall> p q. savingAid p q \<longrightarrow> strictMerit p q"
  shows "strictMerit intercessor neighbor"
  using assms by blast

lemma daniels_appeal_to_mercy_gives_a_case_of_a_petition_granted_without_an_entitlement_under_justice:
  fixes requested :: "'g"
    and grantedInMercy entitledInJustice obtained :: "'g \<Rightarrow> bool"
  assumes "grantedInMercy requested \<and> \<not> entitledInJustice requested"
    "\<forall> g. grantedInMercy g \<longrightarrow> obtained g"
  shows "obtained requested \<and> \<not> (\<forall> g. obtained g \<longrightarrow> entitledInJustice g)"
  using assms by blast

lemma the_friends_in_lukes_parable_would_transfer_first_grace_if_every_reception_into_the_dwellings_were_a_strict_claim_for_another:
  fixes poor donor :: "'p"
    and welcomes meritsGrace :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and needsGrace :: "'p \<Rightarrow> bool"
  assumes "welcomes poor donor"
    "\<forall> p q. welcomes p q \<longrightarrow> needsGrace q"
    "\<forall> p q. welcomes p q \<longrightarrow> needsGrace q \<longrightarrow> meritsGrace p q"
  shows "meritsGrace poor donor"
  using assms by blast

lemma prayer_the_fittingness_of_other_works_and_the_donors_own_mercy_supply_three_readings_of_the_poor_receiving_the_giver:
  fixes donor :: "'p"
    and prayer otherWorks ownAlms obtainedByMercy congruity ownMerit :: "'p \<Rightarrow> bool"
  assumes "prayer donor \<or> otherWorks donor \<or> ownAlms donor"
    "\<forall> p. prayer p \<longrightarrow> obtainedByMercy p"
    "\<forall> p. otherWorks p \<longrightarrow> congruity p"
    "\<forall> p. ownAlms p \<longrightarrow> ownMerit p"
  shows "obtainedByMercy donor \<or> congruity donor \<or> ownMerit donor"
  using assms by blast

lemma jeremiahs_counterfactual_about_moses_and_samuel_qualifies_an_unrestricted_guarantee_for_creaturely_intercession:
  fixes moses samuel :: "'p"
    and stands granted :: "'p \<Rightarrow> bool"
  assumes "stands moses \<and> stands samuel"
    "\<not> granted moses \<and> \<not> granted samuel"
  shows "(stands moses \<and> \<not> granted moses) \<and> \<not> (\<forall> p. stands p \<longrightarrow> granted p)"
  using assms by blast

lemma the_heads_mission_to_lead_many_to_glory_exceeds_the_ordinary_scope_of_personal_merit_and_leaves_room_for_intercession:
  fixes friend christ :: "'p"
    and prayer fitting entitled headTitle leadsOthers :: "'p \<Rightarrow> bool"
  assumes "prayer friend"
    "\<forall> p. prayer p \<longrightarrow> fitting p"
    "\<not> headTitle friend"
    "\<forall> p. entitled p \<longrightarrow> headTitle p"
    "leadsOthers christ"
    "\<forall> p. leadsOthers p \<longrightarrow> entitled p"
  shows "(fitting friend \<and> \<not> entitled friend) \<and> entitled christ \<and> friend \<noteq> christ"
proof -
  note f = a_friends_intercession_gives_congruity_without_an_enforceable_claim[where a=friend and praysAsFriend=prayer and fitting=fitting and entitledToOthersFirstGrace=entitled and hasStrictTitle=headTitle, OF assms(1-4)]
  from f assms(5,6) show ?thesis by metis
qed

end
