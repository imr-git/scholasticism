theory Merit_Mercy_And_The_Order_Of_Thanksgiving_Disputed
  imports Voices_Attention_And_The_Duration_Of_Desire_Disputed Moral_Merit
begin

lemma requesting_grace_in_luke_makes_prayer_precede_the_gift_requested_but_does_not_exclude_every_prior_gift:
  fixes hasPriorGrace merits :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "\<not> hasPriorGrace petition"
    "\<forall> a. merits a \<longrightarrow> hasPriorGrace a"
  shows "\<not> merits petition"
  using assms by blast

lemma pauls_unremoved_thorn_challenges_guaranteed_reception_of_the_exact_thing_asked_for:
  fixes prayer specificRequestObtained :: "'a \<Rightarrow> bool"
    and paulsPrayer :: "'a"
  assumes "prayer paulsPrayer"
    "\<not> specificRequestObtained paulsPrayer"
  shows "\<not> (\<forall> a. prayer a \<longrightarrow> specificRequestObtained a)"
  using assms by blast

lemma unformed_faith_supplies_a_case_that_blocks_the_sufficiency_of_faith_alone_for_merit:
  fixes hasFaith hasCharitableForm meritsUnderThisAct :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasFaith person"
    "\<not> hasCharitableForm person"
    "\<forall> p. meritsUnderThisAct p \<longrightarrow> hasCharitableForm p"
  shows "hasFaith person \<and> \<not> meritsUnderThisAct person"
  using assms by blast

lemma the_psalm_gloss_distinguishes_the_petitioners_reward_from_the_requested_benefit_to_others:
  fixes hasReward benefitsOthers meritorious :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "hasReward prayer"
    "\<not> benefitsOthers prayer"
    "\<forall> a. hasReward a \<longrightarrow> meritorious a"
  shows "meritorious prayer \<and> \<not> benefitsOthers prayer"
  using assms by blast

lemma a_first_sanctifying_grace_sought_in_prayer_cannot_itself_be_the_reward_of_an_earlier_work_in_that_grace:
  fixes first merited hasEarlierGrace :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "first g"
    "\<forall> x. first x \<longrightarrow> \<not> hasEarlierGrace x"
    "\<forall> x. merited x \<longrightarrow> hasEarlierGrace x"
  shows "\<not> merited g"
  using assms by (rule first_grace_cannot_be_the_reward_of_an_earlier_graced_work)

lemma a_friends_fitting_intercession_does_not_create_a_strict_title_to_anothers_first_grace:
  fixes praysAsFriend fitting entitledToOthersFirstGrace hasStrictTitle :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "praysAsFriend a"
    "\<forall> x. praysAsFriend x \<longrightarrow> fitting x"
    "\<not> hasStrictTitle a"
    "\<forall> x. entitledToOthersFirstGrace x \<longrightarrow> hasStrictTitle x"
  shows "fitting a \<and> \<not> entitledToOthersFirstGrace a"
  using assms by (rule a_friends_intercession_gives_congruity_without_an_enforceable_claim)

lemma the_faith_with_which_one_asks_can_have_a_different_role_from_the_charity_grounding_merit:
  fixes commandedByCharity directedToGlory meritorious :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "commandedByCharity prayer"
    "\<forall> a. commandedByCharity a \<longrightarrow> directedToGlory a"
    "\<forall> a. commandedByCharity a \<longrightarrow> directedToGlory a \<longrightarrow> meritorious a"
  shows "meritorious prayer"
  using assms by (rule charity_orders_acts_of_other_virtues_to_the_merited_end)

lemma the_objection_from_john_treats_the_speakers_unqualified_statement_as_a_universal_premise:
  fixes sinner heard :: "'p \<Rightarrow> bool"
    and petitioner :: "'p"
  assumes "sinner petitioner"
    "\<forall> p. sinner p \<longrightarrow> \<not> heard p"
  shows "\<not> heard petitioner"
  using assms by blast

lemma the_merit_objection_requires_every_grant_of_a_petition_to_be_an_earned_reward:
  fixes merits obtainedThroughPrayer :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "\<not> merits request"
    "\<forall> a. obtainedThroughPrayer a \<longrightarrow> merits a"
  shows "\<not> obtainedThroughPrayer request"
  using assms by blast

lemma the_debts_clause_creates_the_objectors_dilemma_only_under_an_exclusively_individual_reading:
  fixes forgives speaksSolelyForSelf honestlyAffirmsForgiveness :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> forgives person"
    "speaksSolelyForSelf person"
    "\<forall> p. speaksSolelyForSelf p \<longrightarrow> honestlyAffirmsForgiveness p \<longrightarrow> forgives p"
  shows "\<not> honestlyAffirmsForgiveness person"
  using assms by blast

lemma the_publicans_prayer_is_the_counterinstance_augustine_offers_to_a_universal_refusal_to_hear_sinners:
  fixes sinner heardInMercy :: "'p \<Rightarrow> bool"
    and publican :: "'p"
  assumes "sinner publican"
    "heardInMercy publican"
  shows "\<not> (\<forall> p. sinner p \<longrightarrow> \<not> heardInMercy p)"
  using assms by blast

lemma the_reported_saying_can_be_restricted_to_a_request_proceeding_from_the_desire_of_sin:
  fixes fromDesireOfSin heardInMercy :: "'a \<Rightarrow> bool"
    and repentance :: "'a"
  assumes "\<forall> a. fromDesireOfSin a \<longrightarrow> \<not> heardInMercy a"
    "heardInMercy repentance"
  shows "\<not> fromDesireOfSin repentance"
  using assms by blast

lemma a_petition_can_take_a_pious_object_even_where_the_person_lacks_the_habit_of_piety:
  fixes performs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and hasPiousHabit :: "'p \<Rightarrow> bool"
    and piousObject :: "'a \<Rightarrow> bool"
    and petitioner :: "'p"
    and request :: "'a"
  assumes "performs petitioner request"
    "piousObject request"
    "\<not> hasPiousHabit petitioner"
  shows "\<not> (\<forall> p a. performs p a \<longrightarrow> piousObject a \<longrightarrow> hasPiousHabit p)"
  using assms by blast

lemma the_collective_subject_of_the_churchs_prayer_can_differ_from_the_individual_speakers_disposition:
  fixes forgives :: "'p \<Rightarrow> bool"
    and church speaker :: "'p"
  assumes "forgives church"
    "\<not> forgives speaker"
  shows "church \<noteq> speaker"
  using assms by metis

lemma the_objection_from_origen_assumes_every_obsecration_is_a_compelling_adjuration:
  fixes obsecration compels permitted :: "'a \<Rightarrow> bool"
    and appeal :: "'a"
  assumes "obsecration appeal"
    "\<forall> a. obsecration a \<longrightarrow> compels a"
    "\<forall> a. compels a \<longrightarrow> \<not> permitted a"
  shows "\<not> permitted appeal"
  using assms by blast

lemma damascenes_broad_definition_of_prayer_includes_the_petitions_then_listed_under_it:
  fixes asksFittingGood broadPrayer :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "asksFittingGood petition"
    "\<forall> a. asksFittingGood a \<longrightarrow> broadPrayer a"
  shows "\<exists> a. asksFittingGood a \<and> broadPrayer a"
  using assms by blast

lemma thanksgiving_for_an_earlier_benefit_can_precede_a_petition_for_a_later_one:
  fixes giftTime :: "'g \<Rightarrow> nat"
    and earlierGift laterGift :: "'g"
  assumes "giftTime earlierGift < giftTime laterGift"
  shows "earlierGift \<noteq> laterGift"
  using assms by auto

lemma the_fourfold_vocabulary_is_attributed_to_the_apostolic_injunction_in_first_timothy:
  fixes namedByPaul warrantedByCitation :: "'a \<Rightarrow> bool"
    and thanksgiving :: "'a"
  assumes "namedByPaul thanksgiving"
    "\<forall> a. namedByPaul a \<longrightarrow> warrantedByCitation a"
  shows "warrantedByCitation thanksgiving"
  using assms by blast

lemma an_appeal_to_mercy_can_invoke_a_sacred_ground_without_compelling_the_addressee:
  fixes invokesSacredGround compels :: "'a \<Rightarrow> bool"
    and supplication :: "'a"
  assumes "invokesSacredGround supplication"
    "\<not> compels supplication"
  shows "\<not> (\<forall> a. invokesSacredGround a \<longrightarrow> compels a)"
  using assms by blast

lemma the_broader_term_prayer_can_include_a_petition_even_when_the_narrower_term_names_mental_ascent:
  fixes broadPrayer ascentComponent petitionComponent :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "broadPrayer request"
    "petitionComponent request"
    "\<not> ascentComponent request"
  shows "\<exists> a. broadPrayer a \<and> petitionComponent a \<and> \<not> ascentComponent a"
  using assms by blast

lemma thanksgiving_for_one_gift_can_precede_the_petition_for_another_while_following_its_own_petition:
  "\<exists>requestFirst thanksFirst requestSecond thanksSecond :: nat.
     requestFirst < thanksFirst \<and> thanksFirst < requestSecond \<and> requestSecond < thanksSecond"
  by (rule exI[of _ 0], rule exI[of _ 1], rule exI[of _ 2], rule exI[of _ 3], simp)

end
