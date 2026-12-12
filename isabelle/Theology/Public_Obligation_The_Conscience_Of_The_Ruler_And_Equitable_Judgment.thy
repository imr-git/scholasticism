theory Public_Obligation_The_Conscience_Of_The_Ruler_And_Equitable_Judgment
  imports General_Rules_Particular_Judgments_And_The_Sources_Of_Civil_Law Conscience_Justice_The_Ruler_And_The_Limits_Of_Literal_Application
begin

lemma pomponius_and_celsus_together_exclude_making_the_exceptional_instance_the_measure_of_what_ordinarily_recurs:
  fixes ordinary isolated :: "'c"
    and recurs feature inScope :: "'c \<Rightarrow> bool"
  assumes "recurs ordinary"
    "feature isolated \<and> \<not> recurs isolated"
    "\<not> feature ordinary"
    "\<forall> c. inScope c \<longleftrightarrow> recurs c"
  shows "(inScope ordinary \<and> \<not> inScope isolated) \<and> \<not> (\<forall> c. feature c \<longleftrightarrow> inScope c)"
  using assms by blast

lemma a_city_can_continue_with_successive_citizens_even_though_none_of_its_first_generation_remains_at_the_later_time:
  fixes former later :: "'t"
    and first successor :: "'p"
    and citizen :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "citizen first former \<and> citizen successor later"
    "\<forall> p. citizen p former \<longrightarrow> \<not> citizen p later"
  shows "((\<exists> p. citizen p former) \<and> (\<exists> p. citizen p later)) \<and> \<not> (\<exists> p. citizen p former \<and> citizen p later) \<and> first \<noteq> successor"
  using assms by blast

lemma the_ransom_is_determinate_in_price_and_general_in_the_number_of_cases_to_which_the_same_price_applies:
  fixes mina alternative :: "'a"
    and one another :: "'c"
    and allowed selected binding :: "'a \<Rightarrow> bool"
    and eligible :: "'c \<Rightarrow> bool"
    and amount :: "'c \<Rightarrow> 'a"
  assumes "allowed mina \<and> allowed alternative"
    "selected mina \<and> \<not> selected alternative"
    "\<forall> a. binding a \<longleftrightarrow> selected a"
    "eligible one \<and> eligible another \<and> one \<noteq> another"
    "\<forall> c. eligible c \<longrightarrow> amount c = mina"
  shows "(amount one = amount another \<and> one \<noteq> another) \<and> binding (amount one) \<and> \<not> binding alternative"
proof -
 note h = aristotles_fixed_ransom_can_be_binding_after_enactment_while_the_unchosen_amount_was_initially_admissible[where mina=mina and alternative=alternative and allowed=allowed and selected=selected and binding=binding, OF assms(1-3)]
 from h assms(4-5) show ?thesis by metis
qed

lemma evodiuss_judgment_about_public_peace_and_human_capacity_leaves_the_personal_motive_subject_to_a_different_judgment:
  fixes peace motive :: "'d"
    and humanlyGovernable concernsPublicPeace addressed culpable judged :: "'d \<Rightarrow> bool"
  assumes "humanlyGovernable peace \<and> concernsPublicPeace peace"
    "\<forall> d. addressed d \<longleftrightarrow> humanlyGovernable d \<and> concernsPublicPeace d"
    "\<not> humanlyGovernable motive \<and> culpable motive"
    "\<forall> d. culpable d \<longrightarrow> judged d"
  shows "(addressed peace \<and> judged motive \<and> \<not> addressed motive) \<and> \<not> (\<forall> d. judged d \<longrightarrow> addressed d)"
  using assms by blast

lemma a_deed_that_an_adult_can_be_required_to_avoid_may_be_tolerated_in_a_child_under_a_rule_measured_by_different_capacities:
  fixes child adult :: "'p"
    and deed :: "'d"
    and canBear mustAvoid :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "canBear adult deed \<and> \<not> canBear child deed"
    "mustAvoid adult deed"
    "\<forall> p d. mustAvoid p d \<longrightarrow> canBear p d"
  shows "(mustAvoid adult deed \<and> \<not> mustAvoid child deed) \<and> child \<noteq> adult \<and> \<not> (\<forall> p q d. mustAvoid p d \<longrightarrow> mustAvoid q d)"
  using assms by blast

lemma the_wineskin_comparison_distinguishes_the_loss_of_the_precept_and_the_loss_to_the_learner_from_the_preservation_of_both:
  fixes illMatched fitted :: "'c"
    and holdsWine vesselIntact :: "'c \<Rightarrow> bool"
  assumes "\<not> vesselIntact illMatched"
    "\<forall> c. \<not> vesselIntact c \<longrightarrow> \<not> holdsWine c"
    "holdsWine fitted \<and> vesselIntact fitted"
  shows "(\<not> holdsWine illMatched \<and> \<not> vesselIntact illMatched) \<and> (holdsWine fitted \<and> vesselIntact fitted) \<and> fitted \<noteq> illMatched"
  using assms by blast

lemma a_good_above_the_civic_community_can_be_contemplated_in_an_act_that_contributes_to_the_community_through_its_effects:
  fixes object :: "'o"
    and study :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and above civicEnd :: "'o \<Rightarrow> bool"
    and formsJudgment servesCommunity :: "'a \<Rightarrow> bool"
  assumes "objectOf study = object"
    "above object"
    "\<forall> item. above item \<longrightarrow> \<not> civicEnd item"
    "formsJudgment study"
    "\<forall> a. formsJudgment a \<longrightarrow> servesCommunity a"
  shows "(\<not> civicEnd (objectOf study) \<and> servesCommunity study) \<and> \<not> (\<forall> a. servesCommunity a \<longrightarrow> civicEnd (objectOf a))"
  using assms by blast

lemma a_learner_and_a_just_person_can_perform_the_same_prescribed_deed_and_differ_in_the_manner_from_which_it_proceeds:
  fixes beginner perfected :: "'a"
    and what :: "'a \<Rightarrow> 'd"
    and rightDeed commanded perfectedManner :: "'a \<Rightarrow> bool"
  assumes "rightDeed beginner"
    "\<forall> a. rightDeed a \<longrightarrow> commanded a"
    "\<not> perfectedManner beginner"
    "rightDeed perfected \<and> perfectedManner perfected"
    "what beginner = what perfected"
  shows "(what beginner = what perfected \<and> commanded beginner \<and> commanded perfected) \<and> \<not> (\<forall> a. commanded a \<longrightarrow> perfectedManner a) \<and> beginner \<noteq> perfected"
proof -
 note h = a_righteous_deed_can_fall_under_a_precept_before_the_agent_has_the_complete_manner_of_a_virtuous_person[where beginner=beginner and rightDeed=rightDeed and commanded=commanded and perfectedManner=perfectedManner, OF assms(1-3)]
 from h assms(2-5) show ?thesis by metis
qed

lemma the_tradition_in_matthew_cannot_release_the_speaker_from_honoring_a_parent_if_its_proclaimed_gift_blocks_the_support_owed:
  fixes speaker :: "'p"
    and invokesGift supportsParent honorsParent followsTradition :: "'p \<Rightarrow> bool"
  assumes "invokesGift speaker \<and> followsTradition speaker"
    "\<forall> p. invokesGift p \<longrightarrow> followsTradition p \<longrightarrow> \<not> supportsParent p"
    "\<forall> p. honorsParent p \<longrightarrow> supportsParent p"
  shows "(followsTradition speaker \<and> \<not> honorsParent speaker) \<and> \<not> (\<forall> p. followsTradition p \<longrightarrow> honorsParent p)"
  using assms by blast

lemma a_greater_harm_can_supply_a_reason_to_yield_ones_right_under_an_unjust_burden_without_creating_a_license_to_obey_a_command_against_divine_good:
  fixes safe risky idolatrous :: "'n"
    and unjust dutyFromStatute createsFurtherHarm dutyForOthers contrary lawful :: "'n \<Rightarrow> bool"
  assumes "unjust safe \<and> unjust risky"
    "\<forall> n. unjust n \<longrightarrow> \<not> dutyFromStatute n"
    "\<not> createsFurtherHarm safe \<and> createsFurtherHarm risky"
    "\<forall> n. dutyForOthers n \<longleftrightarrow> createsFurtherHarm n"
    "contrary idolatrous"
    "\<forall> n. contrary n \<longrightarrow> \<not> lawful n"
  shows "(\<not> dutyFromStatute risky \<and> dutyForOthers risky) \<and> \<not> lawful idolatrous \<and> \<not> (\<forall> n. contrary n \<longrightarrow> lawful n)"
proof -
 note h = absence_of_a_duty_from_an_unjust_burden_can_coexist_with_an_independent_reason_to_prevent_a_graver_wrong[where safe=safe and risky=risky and unjust=unjust and dutyFromStatute=dutyFromStatute and createsFurtherHarm=createsFurtherHarm and dutyForOthers=dutyForOthers, OF assms(1-4)]
 from h assms(5-6) show ?thesis by blast
qed

lemma first_peters_contrast_between_suffering_for_wrongdoing_and_suffering_while_doing_good_leaves_the_cause_of_the_suffering_decisive:
  fixes innocent culpable :: "'c"
    and hardship endures doesGood commended :: "'c \<Rightarrow> bool"
  assumes "hardship innocent \<and> hardship culpable \<and> endures innocent \<and> endures culpable"
    "doesGood innocent \<and> \<not> doesGood culpable"
    "\<forall> c. commended c \<longleftrightarrow> endures c \<and> doesGood c"
  shows "(commended innocent \<and> \<not> commended culpable) \<and> \<not> (\<forall> c. hardship c \<longrightarrow> endures c \<longrightarrow> commended c)"
  using assms by blast

lemma the_prince_and_the_augusta_can_enjoy_the_same_privilege_without_the_augusta_sharing_the_princes_legal_exemption:
  fixes prince augusta :: "'p"
    and exempt granted enjoys :: "'p \<Rightarrow> bool"
  assumes "exempt prince \<and> \<not> exempt augusta"
    "granted augusta"
    "\<forall> p. exempt p \<or> granted p \<longrightarrow> enjoys p"
  shows "(enjoys prince \<and> enjoys augusta \<and> \<not> exempt augusta) \<and> \<not> (\<forall> p. enjoys p \<longrightarrow> exempt p)"
  using assms by blast

lemma an_imperial_dispensation_in_one_matter_leaves_the_subject_under_the_proconsuls_direction_in_another:
  fixes dispensed ordinary :: "'m"
    and inferior grants lowerBinds :: "'m \<Rightarrow> bool"
  assumes "inferior dispensed \<and> inferior ordinary"
    "grants dispensed \<and> \<not> grants ordinary"
    "\<forall> m. lowerBinds m \<longleftrightarrow> inferior m \<and> \<not> grants m"
  shows "(inferior dispensed \<and> \<not> lowerBinds dispensed \<and> lowerBinds ordinary) \<and> \<not> (\<forall> m. inferior m \<longrightarrow> lowerBinds m)"
  using assms by blast

lemma the_decretal_on_troyes_requires_equal_treatment_of_older_and_newer_canons_under_the_rule_concerning_absent_recipients:
  fixes older newer :: "'p"
    and absent entitled receives :: "'p \<Rightarrow> bool"
  assumes "absent older \<and> absent newer \<and> (entitled older \<longleftrightarrow> entitled newer)"
    "\<forall> p. absent p \<longrightarrow> (receives p \<longleftrightarrow> entitled p)"
  shows "(receives older \<longleftrightarrow> receives newer) \<and> \<not> (receives older \<and> \<not> receives newer)"
  using assms by blast

lemma hilarys_exclusion_of_additional_gods_does_not_by_itself_exclude_the_son_from_the_one_divinity_confessed_by_moses:
  fixes rival son :: "'b"
    and otherGod sharesDivinity excluded :: "'b \<Rightarrow> bool"
  assumes "otherGod rival"
    "sharesDivinity son"
    "\<forall> b. sharesDivinity b \<longrightarrow> \<not> otherGod b"
    "\<forall> b. excluded b \<longleftrightarrow> otherGod b"
  shows "(excluded rival \<and> \<not> excluded son) \<and> \<not> (\<forall> b. sharesDivinity b \<longrightarrow> excluded b)"
  using assms by blast

lemma cajetans_distinction_of_cases_ambiguous_at_first_and_cases_still_ambiguous_preserves_the_difference_between_urgency_and_manifest_intention:
  fixes apparent doubtfulCase :: "'c"
    and initialDoubt manifest doubtful requiresInterpretation followsWordsOrConsults :: "'c \<Rightarrow> bool"
  assumes "initialDoubt apparent \<and> initialDoubt doubtfulCase"
    "manifest apparent"
    "\<forall> c. manifest c \<longrightarrow> \<not> doubtful c"
    "\<forall> c. requiresInterpretation c \<longrightarrow> doubtful c"
    "doubtful doubtfulCase"
    "\<forall> c. doubtful c \<longrightarrow> followsWordsOrConsults c"
  shows "(initialDoubt apparent \<and> \<not> requiresInterpretation apparent \<and> followsWordsOrConsults doubtfulCase) \<and> \<not> (\<forall> c. initialDoubt c \<longrightarrow> doubtful c)"
proof -
 note h = a_manifest_exception_and_a_doubtful_case_give_different_conditions_for_private_judgment_and_consultation[where apparent=apparent and doubtfulCase=doubtfulCase and manifest=manifest and doubtful=doubtful and requiresInterpretation=requiresInterpretation and followsWordsOrConsults=followsWordsOrConsults, OF assms(2-6)]
 from h assms(1-3) show ?thesis by blast
qed

lemma a_general_measure_can_be_practically_certain_while_an_exception_defeats_a_harsh_interpretation_destructive_of_its_beneficiaries_good:
  fixes rule :: "'r"
    and exception :: "'c"
    and strict :: "'i"
    and forMost sufficientlyCertain :: "'r \<Rightarrow> bool"
    and fits :: "'r \<Rightarrow> 'c \<Rightarrow> bool"
    and harms admissible :: "'i \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "forMost rule"
    "\<forall> r. forMost r \<longrightarrow> sufficientlyCertain r"
    "\<not> fits rule exception"
    "harms strict exception"
    "\<forall> i c. admissible i c \<longrightarrow> \<not> harms i c"
  shows "(sufficientlyCertain rule \<and> \<not> (\<forall> c. fits rule c)) \<and> \<not> admissible strict exception"
proof -
 note h = the_certainty_appropriate_to_a_contingent_subject_can_ground_a_general_rule_despite_a_genuine_exception[where rule=rule and exception=exception and forMost=forMost and sufficientlyCertain=sufficientlyCertain and fits=fits, OF assms(1-3)]
 from h assms(4-5) show ?thesis by blast
qed

lemma equal_rates_can_distribute_a_common_burden_proportionately_even_when_the_two_contributions_are_unequal_in_amount:
  fixes rate :: "nat"
  assumes "0 < rate"
  shows "(rate + rate = 2 * rate \<and> rate < 2 * rate) \<and> \<not> (rate = 2 * rate)"
  using assms by arith

end
