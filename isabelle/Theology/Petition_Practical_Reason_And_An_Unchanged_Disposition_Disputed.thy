theory Petition_Practical_Reason_And_An_Unchanged_Disposition_Disputed
  imports Accessible_Objects_Of_Meditation_And_The_Tears_Of_Reunion_Disputed Petition_And_Prayer
begin

lemma the_psalms_heard_desire_yields_identity_with_prayer_only_if_being_heard_identifies_one_act:
  fixes heard :: "'a \<Rightarrow> bool"
    and desire prayer :: "'a"
  assumes "heard desire"
    "heard prayer"
    "\<forall> a b. heard a \<longrightarrow> heard b \<longrightarrow> a = b"
  shows "desire = prayer"
  using assms by blast

lemma an_end_of_union_identifies_the_appetitive_power_only_if_every_act_tending_to_union_is_immediately_appetitive:
  fixes directedToUnion appetitive :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "directedToUnion prayer"
    "\<forall> a. directedToUnion a \<longrightarrow> appetitive a"
  shows "appetitive prayer"
  using assms by blast

lemma the_aristotelian_division_excludes_prayer_from_intellect_only_if_the_three_speculative_operations_exhaust_it:
  fixes intellectual simpleApprehension mentalJudgment reasoningStep :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "\<forall> a. intellectual a \<longrightarrow> simpleApprehension a \<or> mentalJudgment a \<or> reasoningStep a"
    "\<not> simpleApprehension petition"
    "\<not> mentalJudgment petition"
    "\<not> reasoningStep petition"
  shows "\<not> intellectual petition"
  using assms by blast

lemma isidores_equation_of_praying_and_saying_supports_the_intellectual_classification_of_a_petition:
  fixes prayer meaningfulSpeech intellectualWork :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "prayer petition"
    "\<forall> a. prayer a \<longrightarrow> meaningfulSpeech a"
    "\<forall> a. meaningfulSpeech a \<longrightarrow> intellectualWork a"
  shows "intellectualWork petition"
  using assms by blast

lemma isaiahs_reply_before_the_cry_distinguishes_being_heard_from_having_already_voiced_a_petition:
  fixes desireHeard cryAlreadyVoiced :: "'t \<Rightarrow> bool"
    and priorMoment :: "'t"
  assumes "desireHeard priorMoment"
    "\<not> cryAlreadyVoiced priorMoment"
  shows "\<not> (\<forall> t. desireHeard t \<longrightarrow> cryAlreadyVoiced t)"
  using assms by blast

lemma union_with_god_can_enter_prayer_through_what_is_asked_and_through_the_petitioners_approach:
  fixes asksForUnion approachesGodInMind movedByCharity :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "asksForUnion petition"
    "approachesGodInMind petition"
    "movedByCharity petition"
  shows "\<exists> a. movedByCharity a \<and> asksForUnion a \<and> approachesGodInMind a"
  using assms by blast

lemma the_three_speculative_acts_do_not_exhaust_the_practical_directing_of_another_by_request:
  fixes petition ordersAnAct exerciseOfReason imposesNecessity :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "petition prayer"
    "\<forall> a. petition a \<longrightarrow> ordersAnAct a"
    "\<forall> a. ordersAnAct a \<longrightarrow> exerciseOfReason a"
    "\<not> imposesNecessity prayer"
  shows "exerciseOfReason prayer \<and> \<not> imposesNecessity prayer"
  using assms by (rule a_petition_orders_an_act_without_commanding_the_recipient)

lemma matthews_omniscience_premise_rules_out_informing_god_of_an_unknown_need:
  fixes need knownToGod :: "'n \<Rightarrow> bool"
    and petitionsSupplyNewInformation :: "'n \<Rightarrow> bool"
    and lack :: "'n"
  assumes "need lack"
    "\<forall> n. need n \<longrightarrow> knownToGod n"
    "\<forall> n. petitionsSupplyNewInformation n \<longrightarrow> \<not> knownToGod n"
  shows "\<not> petitionsSupplyNewInformation lack"
  using assms by blast

lemma the_immutability_objection_turns_on_making_a_changed_disposition_necessary_for_an_effective_prayer:
  fixes before after :: "'d"
    and obtainsGift :: "bool"
  assumes "before = after"
    "obtainsGift \<longrightarrow> before \<noteq> after"
  shows "\<not> obtainsGift"
  using assms by blast

lemma the_senecan_objection_applies_a_preference_for_unsolicited_gifts_to_every_instance_of_liberality:
  fixes awaitsRequest fittingGiftOfGenerosity :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "awaitsRequest gift"
    "\<forall> g. awaitsRequest g \<longrightarrow> \<not> fittingGiftOfGenerosity g"
  shows "\<not> fittingGiftOfGenerosity gift"
  using assms by blast

lemma lukes_injunction_to_pray_supplies_a_counterexample_to_a_blanket_prohibition_of_prayer:
  fixes commanded fitting :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "commanded prayer"
    "\<forall> a. commanded a \<longrightarrow> fitting a"
  shows "\<exists> a. commanded a \<and> fitting a"
  using assms by blast

lemma the_petition_can_draw_the_worshippers_attention_to_a_need_already_known_to_god:
  fixes needs :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and knowsBefore recognizesInPrayer :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and worshipper god :: "'p"
    and aid :: "'n"
  assumes "needs worshipper aid"
    "knowsBefore god aid"
    "\<forall> p n. needs p n \<longrightarrow> recognizesInPrayer p n"
  shows "knowsBefore god aid \<and> recognizesInPrayer worshipper aid"
  using assms by blast

lemma receiving_an_ordained_gift_by_prayer_can_fulfill_an_unchanged_divine_disposition:
  fixes arranges :: "'d \<Rightarrow> 'c \<Rightarrow> 'g \<Rightarrow> bool"
    and occurs :: "'c \<Rightarrow> bool"
    and obtained :: "'g \<Rightarrow> bool"
    and before after :: "'d"
    and request :: "'c"
    and gift :: "'g"
  assumes "arranges before request gift"
    "before = after"
    "occurs request"
    "\<forall> d c g. arranges d c g \<longrightarrow> occurs c \<longrightarrow> obtained g"
  shows "arranges after request gift \<and> obtained gift"
  using assms by (rule a_stable_providential_order_can_include_petition_among_its_causes)

lemma an_unsolicited_gift_and_a_gift_received_by_asking_can_coexist_within_the_same_givers_liberality:
  fixes freelyGiven requested :: "'g \<Rightarrow> bool"
    and unsolicited sought :: "'g"
  assumes "freelyGiven unsolicited"
    "\<not> requested unsolicited"
    "freelyGiven sought"
    "requested sought"
  shows "(\<exists> g. freelyGiven g \<and> \<not> requested g) \<and> (\<exists> g. freelyGiven g \<and> requested g)"
  using assms by blast

lemma the_faculty_objection_assumes_that_a_virtue_can_direct_only_acts_immanent_in_its_own_power:
  fixes actOfReligion immanentInWill :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "\<not> immanentInWill prayer"
    "\<forall> a. actOfReligion a \<longrightarrow> immanentInWill a"
  shows "\<not> actOfReligion prayer"
  using assms by blast

lemma the_voluntariness_objection_requires_that_a_petition_for_what_is_willed_cannot_be_prescribed:
  fixes merelyOptional prescribed actOfWorship :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "merelyOptional prayer"
    "\<forall> a. merelyOptional a \<longrightarrow> \<not> prescribed a"
    "\<forall> a. actOfWorship a \<longrightarrow> prescribed a"
  shows "\<not> actOfWorship prayer"
  using assms by blast

lemma the_objection_from_receiving_and_offering_assumes_prayer_cannot_do_both:
  fixes asksToReceive rendersHonor actOfReligion :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "asksToReceive prayer"
    "\<forall> a. asksToReceive a \<longrightarrow> \<not> rendersHonor a"
    "\<forall> a. actOfReligion a \<longrightarrow> rendersHonor a"
  shows "\<not> actOfReligion prayer"
  using assms by blast

lemma the_gloss_reads_the_incense_of_the_old_law_as_a_figure_of_prayer:
  fixes figures :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and offeredInWorship expressesWorship :: "'a \<Rightarrow> bool"
    and incense prayer :: "'a"
  assumes "offeredInWorship incense"
    "figures incense prayer"
    "\<forall> a b. offeredInWorship a \<longrightarrow> figures a b \<longrightarrow> expressesWorship b"
  shows "expressesWorship prayer"
  using assms by blast

lemma religion_can_direct_an_intellectual_act_through_the_will_that_moves_other_powers:
  fixes commanded participatesInReligiousDirection :: "'p \<Rightarrow> bool"
    and intellect will :: "'p"
  assumes "intellect \<noteq> will"
    "commanded intellect"
    "\<forall> p. commanded p \<longrightarrow> participatesInReligiousDirection p"
  shows "\<exists> p. p \<noteq> will \<and> participatesInReligiousDirection p"
  using assms by (rule command_extends_voluntariness_to_other_powers)

lemma the_precept_of_charity_can_govern_right_desire_and_the_precept_of_religion_its_expression_as_request:
  fixes underCharity underReligion :: "'a \<Rightarrow> bool"
    and desire petition :: "'a"
  assumes "underCharity desire"
    "underReligion petition"
    "desire \<noteq> petition"
  shows "\<exists> a b. underCharity a \<and> underReligion b \<and> a \<noteq> b"
  using assms by blast

lemma the_petitioner_can_offer_the_mind_itself_while_requesting_a_gift:
  fixes requestsGift submitsMind offersMind :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "requestsGift prayer"
    "submitsMind prayer"
    "\<forall> a. submitsMind a \<longrightarrow> offersMind a"
  shows "\<exists> a. requestsGift a \<and> offersMind a"
  using assms by blast

end
