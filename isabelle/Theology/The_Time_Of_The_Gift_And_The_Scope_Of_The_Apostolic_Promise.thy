theory The_Time_Of_The_Gift_And_The_Scope_Of_The_Apostolic_Promise
  imports The_Gift_Written_On_The_Heart_And_The_Letter_Of_The_Gospel
begin

lemma universal_need_and_impartiality_imply_immediate_promulgation_only_if_every_need_must_receive_the_same_help_at_its_first_moment:
  fixes earlier later :: "'p"
    and first :: "'t"
    and needs :: "'p \<Rightarrow> bool"
    and mustReceive :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "needs earlier \<and> needs later"
    "\<forall> p. needs p \<longrightarrow> mustReceive p first"
  shows "mustReceive earlier first \<and> mustReceive later first"
  using assms by blast

lemma a_gratuitous_restoration_to_one_and_the_absence_of_an_entitlement_in_another_do_not_imply_an_infringement_of_what_was_owed:
  fixes recipient other :: "'p"
    and fallen restored owedRestoration deniedWhatIsDue :: "'p \<Rightarrow> bool"
  assumes "fallen recipient \<and> fallen other"
    "restored recipient"
    "\<forall> p. fallen p \<longrightarrow> \<not> owedRestoration p"
    "\<forall> p. deniedWhatIsDue p \<longrightarrow> owedRestoration p"
  shows "(restored recipient \<and> \<not> owedRestoration recipient) \<and> \<not> deniedWhatIsDue other"
  using assms by blast

lemma a_commission_to_every_place_does_not_range_over_every_time_without_a_rule_linking_the_two_quantifiers:
  fixes now earlier :: "'t"
    and initialPlace :: "'p"
    and proclaimed :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "\<forall> p. proclaimed p now"
    "\<forall> p t. proclaimed p now \<longrightarrow> proclaimed p t"
  shows "proclaimed initialPlace earlier"
  using assms by blast

lemma the_mission_can_reach_every_place_in_a_later_period_and_an_earlier_believer_can_belong_to_the_covenant_without_an_earlier_universal_promulgation:
  fixes prophet :: "'p"
    and village :: "'n"
    and prior receivesSpirit explicitFaith implicitFaith member :: "'p \<Rightarrow> bool"
    and missionNow missionThen :: "'n \<Rightarrow> bool"
  assumes "prior prophet"
    "receivesSpirit prophet"
    "\<forall> p. receivesSpirit p \<longrightarrow> explicitFaith p \<or> implicitFaith p"
    "\<forall> p. explicitFaith p \<or> implicitFaith p \<longrightarrow> member p"
    "\<not> explicitFaith prophet"
    "\<forall> n. missionNow n"
    "\<not> missionThen village"
  shows "(prior prophet \<and> member prophet) \<and> (missionNow village \<and> \<not> missionThen village) \<and> \<not> (\<forall> n. missionNow n \<longrightarrow> missionThen n)"
proof -
  note earlier = an_earlier_recipient_of_grace_can_belong_to_the_new_covenant_through_implicit_faith_before_its_historical_promulgation[where earlierBeliever=prophet and prior=prior and receivesSpirit=receivesSpirit and explicitFaith=explicitFaith and implicitFaith=implicitFaith and member=member, OF assms(1-5)]
  from earlier assms(6,7) show ?thesis by blast
qed

lemma the_order_from_bodily_to_spiritual_provision_requires_a_transfer_from_greater_value_to_identical_timing:
  fixes life salvation :: "'g"
    and providedFromStart :: "'g \<Rightarrow> bool"
    and worthMore :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "providedFromStart life"
    "worthMore salvation life"
    "\<forall> x y. worthMore x y \<longrightarrow> providedFromStart y \<longrightarrow> providedFromStart x"
  shows "providedFromStart salvation"
  using assms by blast

lemma nature_can_survive_a_fault_even_when_the_grace_to_which_the_spiritual_good_belongs_has_been_lost:
  fixes fallen :: "'p"
    and retainsNature retainsGrace needsNaturalSupport needsRestoration :: "'p \<Rightarrow> bool"
  assumes "retainsNature fallen \<and> \<not> retainsGrace fallen"
    "\<forall> p. retainsNature p \<longrightarrow> needsNaturalSupport p"
    "\<forall> p. \<not> retainsGrace p \<longrightarrow> needsRestoration p"
  shows "(needsNaturalSupport fallen \<and> needsRestoration fallen) \<and> \<not> (\<forall> p. retainsNature p \<longrightarrow> retainsGrace p)"
  using assms by blast

lemma the_pauline_order_of_what_is_natural_and_spiritual_reaches_the_new_law_only_under_its_classification_as_spiritual:
  fixes gospel :: "'l"
    and spiritual firstGiven :: "'l \<Rightarrow> bool"
  assumes "spiritual gospel"
    "\<forall> x. spiritual x \<longrightarrow> \<not> firstGiven x"
  shows "\<not> firstGiven gospel"
  using assms by blast

lemma redemption_maturation_and_learned_need_supply_distinct_aspects_of_the_order_in_which_the_law_of_grace_is_given:
  fixes people :: "'p"
    and giftTime :: "'t"
    and experiences recognizes disposed :: "'p \<Rightarrow> bool"
    and abundant redemptionComplete pedagogyPrecedes :: "'t \<Rightarrow> bool"
  assumes "experiences people"
    "\<forall> p. experiences p \<longrightarrow> recognizes p"
    "\<forall> p. recognizes p \<longrightarrow> disposed p"
    "abundant giftTime"
    "\<forall> t. abundant t \<longrightarrow> redemptionComplete t"
    "\<forall> t. abundant t \<longrightarrow> pedagogyPrecedes t"
  shows "disposed people \<and> (redemptionComplete giftTime \<and> pedagogyPrecedes giftTime)"
proof -
  note ready = the_earlier_law_prepares_recognition_of_the_need_for_grace[where experiencesWeakness=experiences and recognizesNeed=recognizes and disposedToReceive=disposed and people=people, OF assms(1-3)]
  from ready assms(4-6) show ?thesis by blast
qed

lemma pauls_promise_that_the_partial_will_pass_implies_a_successor_during_history_only_if_the_perfect_state_is_itself_historical:
  fixes current perfect :: "'s"
    and incomplete perfected duringHistory :: "'s \<Rightarrow> bool"
    and supersedes :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "incomplete current"
    "perfected perfect"
    "\<forall> x y. incomplete x \<longrightarrow> perfected y \<longrightarrow> supersedes y x"
    "duringHistory perfect"
  shows "\<exists> s. supersedes s current \<and> duringHistory s"
  using assms by blast

lemma the_perfect_state_that_removes_the_mirror_of_faith_is_the_heavenly_homeland_and_so_is_not_a_third_earthly_dispensation:
  fixes homeland :: "'s"
    and faceToFace duringHistory surpassesFaith :: "'s \<Rightarrow> bool"
  assumes "faceToFace homeland"
    "\<forall> s. faceToFace s \<longrightarrow> surpassesFaith s"
    "\<forall> s. faceToFace s \<longrightarrow> \<not> duringHistory s"
  shows "(surpassesFaith homeland \<and> \<not> duringHistory homeland) \<and> \<not> (\<forall> s. surpassesFaith s \<longrightarrow> duringHistory s)"
  using assms by blast

lemma the_promise_of_all_truth_would_entail_a_future_dispensation_only_if_fulfillment_required_knowledge_of_every_future_event:
  fixes date :: "'f"
    and known :: "'f \<Rightarrow> bool"
    and fulfilled :: "bool"
  assumes "\<not> known date"
    "fulfilled \<longrightarrow> (\<forall> f. known f)"
  shows "\<not> fulfilled"
  using assms by blast

lemma the_spirits_teaching_about_salvation_can_be_complete_while_the_times_reserved_in_acts_one_remain_unknown:
  fixes day :: "'f"
    and necessary taught known :: "'f \<Rightarrow> bool"
    and promisedGiftGiven :: "bool"
  assumes "promisedGiftGiven"
    "\<forall> f. necessary f \<longrightarrow> taught f"
    "\<forall> f. taught f \<longrightarrow> known f"
    "\<not> known day"
  shows "(promisedGiftGiven \<and> (\<forall> f. necessary f \<longrightarrow> known f)) \<and> \<not> necessary day \<and> \<not> (\<forall> f. known f)"
  using assms by blast

lemma a_new_prophecy_advocate_can_appeal_to_the_spirit_given_to_cornelius_without_postponing_every_reception_of_the_spirit_to_a_later_teacher:
  fixes tertullian :: "'p"
    and defendsNewProphecy usesActsOnCornelius refusesEveryActsWitness :: "'p \<Rightarrow> bool"
  assumes "defendsNewProphecy tertullian"
    "usesActsOnCornelius tertullian"
    "\<forall> p. refusesEveryActsWitness p \<longrightarrow> \<not> usesActsOnCornelius p"
  shows "(defendsNewProphecy tertullian \<and> \<not> refusesEveryActsWitness tertullian) \<and> \<not> (\<forall> p. defendsNewProphecy p \<longrightarrow> refusesEveryActsWitness p)"
  using assms by blast

lemma the_distinction_of_three_divine_persons_yields_three_laws_only_if_each_person_has_an_exclusively_own_legal_dispensation:
  fixes father son spirit :: "'p"
    and lawOf :: "'p \<Rightarrow> 'l"
  assumes "spirit \<noteq> father \<and> spirit \<noteq> son"
    "\<forall> x y. lawOf x = lawOf y \<longrightarrow> x = y"
  shows "lawOf spirit \<noteq> lawOf father \<and> lawOf spirit \<noteq> lawOf son"
  using assms by blast

lemma moses_writing_about_christ_and_the_pauline_law_of_the_spirit_exclude_an_exclusive_assignment_of_a_dispensation_to_each_divine_person:
  fixes son spirit :: "'p"
    and earlier gospel :: "'l"
    and bearsWitnessTo :: "'l \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "bearsWitnessTo earlier son"
    "bearsWitnessTo gospel son \<and> bearsWitnessTo gospel spirit"
    "son \<noteq> spirit"
  shows "(bearsWitnessTo earlier son \<and> bearsWitnessTo gospel spirit) \<and> \<not> (\<forall> l x y. bearsWitnessTo l x \<longrightarrow> bearsWitnessTo l y \<longrightarrow> x = y)"
  using assms by blast

lemma the_delay_of_the_end_after_wide_preaching_challenges_identity_with_the_kingdom_gospel_only_on_an_unqualified_fulfillment_reading:
  fixes gospel :: "'g"
    and universallyPreached kingdomGospel :: "'g \<Rightarrow> bool"
    and lastEnd :: "bool"
  assumes "universallyPreached gospel"
    "\<forall> g. kingdomGospel g \<longrightarrow> universallyPreached g \<longrightarrow> lastEnd"
    "\<not> lastEnd"
  shows "\<not> kingdomGospel gospel"
  using assms by blast

lemma knowledge_of_the_proclamation_and_the_establishment_of_a_church_in_each_nation_are_two_different_universal_conditions:
  fixes distant :: "'n"
    and news localChurch :: "'n \<Rightarrow> bool"
    and jerusalemEnded finalEnd :: "bool"
  assumes "\<forall> n. news n"
    "\<not> localChurch distant"
    "jerusalemEnded"
    "\<not> finalEnd"
  shows "((\<forall> n. news n) \<and> \<not> (\<forall> n. localChurch n)) \<and> (jerusalemEnded \<and> \<not> finalEnd) \<and> \<not> (\<forall> n. news n \<longrightarrow> localChurch n)"
  using assms by blast

lemma chrysostoms_reading_of_generation_as_the_faithful_makes_a_promise_about_continuity_of_faith_compatible_with_the_death_of_an_individual_generation:
  fixes earlier later :: "'t"
    and believers contemporaries :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. believers t"
    "contemporaries earlier \<and> \<not> contemporaries later"
  shows "(believers earlier \<and> believers later \<and> \<not> contemporaries later) \<and> \<not> (\<forall> t. believers t \<longrightarrow> contemporaries t)"
  using assms by blast

lemma the_immediate_way_to_the_final_end_and_the_different_degrees_of_participating_in_it_answer_two_meanings_of_a_successor_state:
  fixes first later :: "'s"
    and gospel :: "'l"
    and lawOf :: "'s \<Rightarrow> 'l"
    and degree :: "'s \<Rightarrow> 'd"
    and immediate :: "'l \<Rightarrow> bool"
    and closer :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "lawOf first = gospel"
    "lawOf later = gospel"
    "degree first \<noteq> degree later"
    "immediate gospel"
    "\<forall> l x. immediate l \<longrightarrow> \<not> closer x l"
  shows "\<not> (\<forall> x y. degree x \<noteq> degree y \<longrightarrow> lawOf x \<noteq> lawOf y) \<and> \<not> (\<exists> x. closer x gospel)"
proof -
  have same: "lawOf first = lawOf later" using assms(1,2) by simp
  note variation = variation_in_participation_does_not_imply_a_successor_law[where lawOf=lawOf and degree=degree and a=first and b=later, OF same assms(3)]
  from variation assms(4,5) show ?thesis by blast
qed

end
