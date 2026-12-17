theory The_Divine_Order_Adoption_And_The_Ground_Of_Merit
  imports Moral_Merit The_Comparative_Greatness_And_Miraculous_Mode_Of_Conversion
begin

lemma if_every_performance_of_a_debt_excluded_reward_then_the_servants_obedience_in_luke_would_exclude_merit:
  fixes service :: "'a"
    and commanded owed meritorious :: "'a \<Rightarrow> bool"
  assumes "commanded service"
    "\<forall> a. commanded a \<longrightarrow> owed a"
    "\<forall> a. owed a \<longrightarrow> \<not> meritorious a"
  shows "owed service \<and> \<not> meritorious service"
  using assms by blast

lemma a_voluntary_act_of_justice_in_paying_a_debt_can_also_be_meritorious:
  fixes repayment :: "'a"
    and owed voluntary justAct meritorious :: "'a \<Rightarrow> bool"
  assumes "owed repayment"
    "voluntary repayment"
    "\<forall> a. voluntary a \<longrightarrow> owed a \<longrightarrow> justAct a"
    "\<forall> a. voluntary a \<longrightarrow> justAct a \<longrightarrow> meritorious a"
  shows "(justAct repayment \<and> meritorious repayment) \<and> \<not> (\<forall> a. owed a \<longrightarrow> \<not> meritorious a)"
  using assms by blast

lemma jobs_denial_of_a_benefit_added_to_god_excludes_merit_only_on_a_benefit_to_the_payer_rule:
  fixes act :: "'a"
    and benefitsHuman addsToGod merits :: "'a \<Rightarrow> bool"
  assumes "benefitsHuman act \<and> \<not> addsToGod act"
    "\<forall> a. merits a \<longrightarrow> addsToGod a"
  shows "benefitsHuman act \<and> \<not> merits act"
  using assms by blast

lemma the_manifestation_of_divine_goodness_can_be_the_end_of_worship_without_an_increment_in_god:
  fixes worship :: "'a"
    and manifests benefitsPerson addsToGod orderedToGlory :: "'a \<Rightarrow> bool"
  assumes "manifests worship \<and> benefitsPerson worship \<and> \<not> addsToGod worship"
    "\<forall> a. manifests a \<longrightarrow> orderedToGlory a"
  shows "(orderedToGlory worship \<and> benefitsPerson worship) \<and> \<not> (\<forall> a. orderedToGlory a \<longrightarrow> addsToGod a)"
  using assms by blast

lemma pauls_question_about_a_prior_giver_excludes_a_merit_that_would_make_god_absolutely_indebted_to_a_creature:
  fixes disciple :: "'p"
    and firstGiver strictCreditor merits :: "'p \<Rightarrow> bool"
  assumes "\<not> firstGiver disciple"
    "\<forall> p. strictCreditor p \<longrightarrow> firstGiver p"
    "\<forall> p. merits p \<longrightarrow> strictCreditor p"
  shows "\<not> merits disciple"
  using assms by blast

lemma fidelity_to_a_freely_established_order_and_absolute_indebtedness_to_the_worker_have_different_grounds:
  fixes reward :: "'w"
    and promised dueByOrder priorContribution debtToCreature :: "'w \<Rightarrow> bool"
  assumes "promised reward"
    "\<forall> w. promised w \<longrightarrow> dueByOrder w"
    "\<not> priorContribution reward"
    "\<forall> w. debtToCreature w \<longrightarrow> priorContribution w"
  shows "(dueByOrder reward \<and> \<not> debtToCreature reward) \<and> \<not> (\<forall> w. dueByOrder w \<longrightarrow> debtToCreature w)"
  using assms by blast

lemma the_promise_to_rachels_labor_supplies_a_scriptural_case_of_reward_for_an_act:
  fixes labor :: "'a"
    and returnGift :: "'r"
    and rewarded merited :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "rewarded labor returnGift"
    "\<forall> a r. rewarded a r \<longrightarrow> merited a r"
  shows "\<exists> a r. merited a r"
  using assms by blast

lemma a_rational_work_can_have_a_reward_under_divine_ordination_while_an_assigned_natural_end_alone_is_insufficient_for_merit:
  fixes voluntaryAct naturalProcess :: "'a"
    and reward :: "'r"
    and freeWork :: "'a \<Rightarrow> bool"
    and assigned merit :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "freeWork voluntaryAct"
    "assigned voluntaryAct reward"
    "\<forall> x y. freeWork x \<longrightarrow> assigned x y \<longrightarrow> merit x y"
    "assigned naturalProcess reward \<and> \<not> freeWork naturalProcess"
    "\<forall> x y. merit x y \<longrightarrow> freeWork x"
  shows "merit voluntaryAct reward \<and> \<not> (\<forall> x y. assigned x y \<longrightarrow> merit x y)"
proof -
  note work = merit_before_god_presupposes_divine_ordination[where a=voluntaryAct and r=reward and freeWork=freeWork and assigned=assigned and merit=merit, OF assms(1-3)]
  from work assms(4,5) show ?thesis by blast
qed

lemma an_innate_desire_for_happiness_would_establish_natural_sufficiency_only_if_desiring_an_end_supplied_the_power_to_merit_it:
  fixes person :: "'p"
    and desires ordained meritsUnaided :: "'p \<Rightarrow> bool"
  assumes "desires person"
    "\<forall> p. desires p \<longrightarrow> ordained p"
    "\<forall> p. ordained p \<longrightarrow> meritsUnaided p"
  shows "meritsUnaided person"
  using assms by blast

lemma ordination_to_eternal_life_through_help_need_not_give_the_unaided_power_to_merit_it:
  fixes disciple :: "'p"
    and ordained needsHelp sufficientAlone :: "'p \<Rightarrow> bool"
  assumes "ordained disciple"
    "\<forall> p. ordained p \<longrightarrow> needsHelp p"
    "\<forall> p. sufficientAlone p \<longrightarrow> \<not> needsHelp p"
  shows "(ordained disciple \<and> needsHelp disciple) \<and> \<not> sufficientAlone disciple"
  using assms by blast

lemma the_objection_from_smaller_prior_benefits_needs_a_comparison_of_the_same_work_on_both_sides:
  fixes natural graced :: "'p"
    and fewer owesLess greaterMerit sameWork :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "fewer natural graced"
    "\<forall> x y. fewer x y \<longrightarrow> owesLess x y"
    "sameWork natural graced"
    "\<forall> x y. owesLess x y \<longrightarrow> sameWork x y \<longrightarrow> greaterMerit x y"
  shows "greaterMerit natural graced"
  using assms by blast

lemma a_difference_in_the_perfection_of_the_principle_can_defeat_the_equal_work_premise:
  fixes natural graced :: "'p"
    and work :: "'p \<Rightarrow> 'a"
    and greaterPrinciple :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and greaterAct :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "greaterPrinciple graced natural"
    "\<forall> x y. greaterPrinciple x y \<longrightarrow> greaterAct (work x) (work y)"
    "\<forall> a. \<not> greaterAct a a"
  shows "greaterAct (work graced) (work natural) \<and> work graced \<noteq> work natural"
  using assms by metis

lemma greater_divine_liberality_yields_the_analogy_only_if_the_human_example_and_the_divine_gift_have_the_same_presuppositions:
  fixes human divine :: "'r"
    and rewardsBeforeFavor moreLiberal :: "'r \<Rightarrow> bool"
  assumes "rewardsBeforeFavor human"
    "moreLiberal divine"
    "\<forall> x y. rewardsBeforeFavor x \<longrightarrow> moreLiberal y \<longrightarrow> rewardsBeforeFavor y"
  shows "rewardsBeforeFavor divine"
  using assms by blast

lemma receiving_the_power_to_act_from_god_leaves_room_for_a_human_beneficiary_who_did_not_give_that_power:
  fixes patron giver :: "'p"
    and suppliedPower canRewardWithoutPriorGift offended requiresReconciliation :: "'p \<Rightarrow> bool"
  assumes "suppliedPower giver \<and> \<not> suppliedPower patron"
    "canRewardWithoutPriorGift patron"
    "\<forall> p. suppliedPower p \<longrightarrow> \<not> canRewardWithoutPriorGift p"
    "offended patron"
    "\<forall> p. offended p \<longrightarrow> requiresReconciliation p"
  shows "(canRewardWithoutPriorGift patron \<and> \<not> canRewardWithoutPriorGift giver) \<and> requiresReconciliation patron \<and> patron \<noteq> giver"
  using assms by metis

lemma the_rendition_of_eternal_life_as_gods_gift_in_romans_situates_it_on_the_grace_side_of_pauls_comparison:
  fixes eternalLife :: "'g"
    and freelyBestowed naturalDue :: "'g \<Rightarrow> bool"
  assumes "freelyBestowed eternalLife"
    "\<forall> g. freelyBestowed g \<longrightarrow> \<not> naturalDue g"
  shows "freelyBestowed eternalLife \<and> \<not> naturalDue eternalLife"
  using assms by blast

lemma unassisted_works_in_integral_and_fallen_nature_share_one_limit_while_unremitted_offense_adds_a_second:
  fixes unfallen fallen :: "'a"
    and natural proportioned merits reconciled offense :: "'a \<Rightarrow> bool"
  assumes "natural unfallen \<and> natural fallen"
    "\<forall> a. natural a \<longrightarrow> \<not> proportioned a"
    "\<forall> a. merits a \<longrightarrow> proportioned a"
    "offense fallen"
    "\<forall> a. offense a \<longrightarrow> \<not> reconciled a"
  shows "(\<not> merits unfallen \<and> \<not> merits fallen) \<and> \<not> reconciled fallen"
proof -
  have u: "natural unfallen" and f: "natural fallen" using assms(1) by auto
  note first = a_merely_natural_act_cannot_merit_eternal_life[where act=unfallen and merelyNatural=natural and proportionateToGlory=proportioned and meritsGlory=merits, OF u assms(2,3)]
  note second = a_merely_natural_act_cannot_merit_eternal_life[where act=fallen and merelyNatural=natural and proportionateToGlory=proportioned and meritsGlory=merits, OF f assms(2,3)]
  from first second assms(4,5) show ?thesis by blast
qed

lemma if_the_greatest_sufferings_fall_short_no_lesser_human_work_can_equal_glory_on_the_same_measure:
  fixes suffering :: "'a"
    and equalsGlory :: "'a \<Rightarrow> bool"
    and atMost :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<not> equalsGlory suffering"
    "\<forall> a. atMost a suffering"
    "\<forall> x y. atMost x y \<longrightarrow> equalsGlory x \<longrightarrow> equalsGlory y"
  shows "\<forall> a. \<not> equalsGlory a"
  using assms by blast

lemma pauls_comparison_can_be_true_of_sufferings_in_themselves_while_their_source_in_the_spirit_has_another_measure:
  fixes suffering :: "'a"
    and equalInItself fromSpirit sufficientBySpirit :: "'a \<Rightarrow> bool"
  assumes "\<not> equalInItself suffering"
    "fromSpirit suffering"
    "\<forall> a. fromSpirit a \<longrightarrow> sufficientBySpirit a"
  shows "(\<not> equalInItself suffering \<and> sufficientBySpirit suffering) \<and> \<not> (\<forall> a. sufficientBySpirit a \<longrightarrow> equalInItself a)"
  using assms by blast

lemma a_reading_that_makes_mercy_and_merit_exclusive_would_exclude_condign_reward_from_pauls_language_of_grace:
  fixes life :: "'g"
    and byMercy condignReward :: "'g \<Rightarrow> bool"
  assumes "byMercy life"
    "\<forall> g. byMercy g \<longrightarrow> \<not> condignReward g"
  shows "\<not> condignReward life"
  using assms by blast

lemma divine_mercy_as_first_cause_and_wrought_merit_as_subsequent_cause_can_both_bear_on_eternal_life:
  fixes mercy merit :: "'c"
    and causeOfLife :: "'c \<Rightarrow> bool"
    and before :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "causeOfLife mercy"
    "causeOfLife merit"
    "before mercy merit"
    "\<forall> c. \<not> before c c"
  shows "(causeOfLife mercy \<and> causeOfLife merit) \<and> mercy \<noteq> merit"
  using assms by metis

lemma strict_equality_in_present_size_would_exclude_every_current_act_from_condignity:
  fixes equalsGlory condign :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. \<not> equalsGlory a"
    "\<forall> a. condign a \<longrightarrow> equalsGlory a"
  shows "\<forall> a. \<not> condign a"
  using assms by blast

lemma a_seed_can_lack_the_actual_size_of_the_tree_while_having_the_power_to_grow_to_that_size:
  fixes seed grace :: "'g"
    and equalInAct sufficientInPower :: "'g \<Rightarrow> bool"
  assumes "\<not> equalInAct seed \<and> sufficientInPower seed"
    "sufficientInPower grace \<and> \<not> equalInAct grace"
  shows "(sufficientInPower grace \<and> \<not> equalInAct grace) \<and> \<not> (\<forall> g. sufficientInPower g \<longrightarrow> equalInAct g)"
  using assms by blast

lemma the_just_judges_crown_in_second_timothy_supplies_a_case_of_reward_under_justice:
  fixes crown :: "'r"
    and awardedByJustJudge dueByJustice :: "'r \<Rightarrow> bool"
  assumes "awardedByJustJudge crown"
    "\<forall> r. awardedByJustJudge r \<longrightarrow> dueByJustice r"
  shows "\<exists> r. awardedByJustJudge r \<and> dueByJustice r"
  using assms by blast

lemma the_dignity_of_adoption_and_the_power_of_the_moving_spirit_give_two_grounds_for_the_gift_of_glory:
  fixes believer :: "'p"
    and graced adopted heir movedBySpirit orderedToLife :: "'p \<Rightarrow> bool"
  assumes "graced believer"
    "\<forall> p. graced p \<longrightarrow> adopted p"
    "\<forall> p. adopted p \<longrightarrow> heir p"
    "movedBySpirit believer"
    "\<forall> p. movedBySpirit p \<longrightarrow> orderedToLife p"
  shows "(adopted believer \<and> heir believer) \<and> orderedToLife believer"
proof -
  note title = adoption_supplies_a_title_to_the_inheritance[where a=believer and grace=graced and adopted=adopted and heir=heir, OF assms(1-3)]
  from title assms(1,2,4,5) show ?thesis by blast
qed

end
