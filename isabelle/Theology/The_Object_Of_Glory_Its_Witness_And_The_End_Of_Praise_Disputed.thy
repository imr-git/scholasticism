theory The_Object_Of_Glory_Its_Witness_And_The_End_Of_Praise_Disputed
  imports The_Desert_Of_Honor_Office_And_The_End_Of_Recognition_Disputed
begin

lemma imitation_of_divine_self_manifestation_requires_a_relevant_likeness_in_the_end_sought:
  fixes sameEnd imitation commendable :: "'a \<Rightarrow> bool"
    and selfDisclosure :: "'a"
  assumes "sameEnd selfDisclosure"
    "\<forall> a. sameEnd a \<longrightarrow> imitation a"
    "\<forall> a. imitation a \<longrightarrow> commendable a"
  shows "commendable selfDisclosure"
  using assms by blast

lemma ciceros_incentive_and_pauls_promised_glory_require_an_identification_of_what_is_sought_to_yield_one_evaluation:
  fixes aHumanAudience divineJudgment :: "'g"
    and promised :: "'g \<Rightarrow> bool"
  assumes "promised divineJudgment"
    "aHumanAudience = divineJudgment"
  shows "promised aHumanAudience"
  using assms by blast

lemma a_good_name_commended_in_sirach_can_be_maintained_for_a_reason_other_than_resting_in_the_praise:
  fixes caresForName restsInPraise :: "'a \<Rightarrow> bool"
    and caseAct :: "'a"
  assumes "caresForName caseAct"
    "\<not> restsInPraise caseAct"
  shows "\<not> (\<forall> a. caresForName a \<longrightarrow> restsInPraise a)"
  using assms by blast

lemma augustines_diagnosis_of_love_of_praise_excludes_a_blanket_approval_of_every_such_desire:
  fixes seeksPraise disordered commendable :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "seeksPraise desire"
    "disordered desire"
    "\<forall> a. disordered a \<longrightarrow> \<not> commendable a"
  shows "\<not> (\<forall> a. seeksPraise a \<longrightarrow> commendable a)"
  using assms by blast

lemma the_divine_manifestation_can_benefit_the_one_who_comes_to_know_while_the_knower_who_manifests_himself_needs_no_gain:
  fixes benefits :: "'p \<Rightarrow> bool"
    and requiresDisclosure learnsFromDisclosure :: "'p \<Rightarrow> bool"
    and God hearer :: "'p"
  assumes "\<not> benefits God"
    "requiresDisclosure hearer"
    "\<forall> p. requiresDisclosure p \<longrightarrow> learnsFromDisclosure p"
    "\<forall> p. learnsFromDisclosure p \<longrightarrow> benefits p"
  shows "benefits hearer \<and> hearer \<noteq> God"
  using assms by blast

lemma praise_as_an_external_incentive_can_explain_an_outward_work_while_its_agent_lacks_the_due_end_of_virtue:
  fixes outwardWork choosesDueEnd fromVirtue :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "outwardWork deed"
    "\<not> choosesDueEnd deed"
    "\<forall> a. fromVirtue a \<longrightarrow> choosesDueEnd a"
  shows "\<exists> a. outwardWork a \<and> \<not> fromVirtue a"
  by (rule the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue[where act=deed and choosesDueEnd=choosesDueEnd]) (use assms in auto)+

lemma a_witnesses_praise_can_help_perseverance_by_making_the_recipient_aware_of_a_good:
  fixes attested known encouragedToPreserve :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and recipient :: "'p"
    and good :: "'g"
  assumes "attested recipient good"
    "\<forall> p g. attested p g \<longrightarrow> known p g"
    "\<forall> p g. known p g \<longrightarrow> encouragedToPreserve p g"
  shows "known recipient good \<and> encouragedToPreserve recipient good"
  using assms by blast

lemma false_boasting_challenges_magnanimity_as_well_as_truth_if_an_absent_good_is_treated_as_a_great_one:
  fixes recognized possessed soundObjectOfGlory :: "'g \<Rightarrow> bool"
    and excellence :: "'g"
  assumes "recognized excellence"
    "\<not> possessed excellence"
    "\<forall> g. soundObjectOfGlory g \<longrightarrow> possessed g"
  shows "\<exists> g. recognized g \<and> \<not> soundObjectOfGlory g"
  by (rule seeking_recognition_of_a_nonexistent_good_fails_even_if_recognition_occurs[where excellence=excellence and possessed=possessed]) (use assms in auto)+

lemma existing_excesses_exclude_vainglory_only_if_their_list_exhausts_every_excess:
  fixes excess :: "'v \<Rightarrow> bool"
    and presumption ambition vainglory :: "'v"
  assumes "vainglory \<noteq> presumption"
    "vainglory \<noteq> ambition"
    "\<forall> v. excess v \<longrightarrow> v = presumption \<or> v = ambition"
  shows "\<not> excess vainglory"
  using assms by blast

lemma the_glosss_account_of_contention_as_an_effect_cannot_locate_vainglory_by_itself:
  fixes causes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and opposesMagnanimity :: "'v \<Rightarrow> bool"
    and vainglory contention :: "'v"
  assumes "causes vainglory contention"
    "\<not> opposesMagnanimity contention"
    "\<forall> a b. causes a b \<longrightarrow> opposesMagnanimity a \<longrightarrow> opposesMagnanimity b"
  shows "\<not> opposesMagnanimity vainglory"
  using assms by blast

lemma ciceros_loss_of_liberty_of_mind_excludes_the_freedom_required_by_magnanimity:
  fixes cravesGlory freeInMind magnanimous :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "cravesGlory appetite"
    "\<forall> a. cravesGlory a \<longrightarrow> \<not> freeInMind a"
    "\<forall> a. magnanimous a \<longrightarrow> freeInMind a"
  shows "\<not> magnanimous appetite"
  using assms by blast

lemma overvaluing_a_small_good_can_add_a_defect_in_magnanimity_to_an_independent_fault_of_falsehood:
  fixes overvaluesSmall defectiveInTruth againstMagnanimity :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "overvaluesSmall boast"
    "defectiveInTruth boast"
    "\<forall> a. overvaluesSmall a \<longrightarrow> againstMagnanimity a"
  shows "againstMagnanimity boast \<and> defectiveInTruth boast"
  using assms by blast

lemma a_claim_for_small_glory_can_be_below_the_true_standard_and_above_the_claimants_desert: "\<exists>actual great estimated desert::nat. actual < great \<and> great \<le> estimated \<and> desert < estimated"
  by (rule exI[of _ 1], rule exI[of _ 4], rule exI[of _ 5], rule exI[of _ 2], simp)

lemma seeking_to_win_a_contention_can_also_exhibit_a_defect_in_the_value_assigned_to_the_issue:
  fixes overvaluesSmall provokesContention againstMagnanimity :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "overvaluesSmall desire"
    "provokesContention desire"
    "\<forall> a. overvaluesSmall a \<longrightarrow> againstMagnanimity a"
  shows "againstMagnanimity desire \<and> provokesContention desire"
  by (rule an_injurious_effect_can_coexist_with_a_distinct_formal_defect_in_daring_itself[where rashAct=desire and exceedsDaring=overvaluesSmall]) (use assms in auto)+

lemma matthews_warning_about_losing_reward_establishes_grave_fault_under_the_reading_that_all_reward_is_lost:
  fixes forPublicDisplay excludesEveryReward mortal :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "forPublicDisplay deed"
    "\<forall> a. forPublicDisplay a \<longrightarrow> excludesEveryReward a"
    "\<forall> a. excludesEveryReward a \<longrightarrow> mortal a"
  shows "mortal deed"
  using assms by blast

lemma isaiahs_prohibition_would_reach_every_vain_claim_only_if_the_glory_claimed_were_always_exclusively_divine:
  fixes seeksVainGlory appropriatesDivineAlone mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. seeksVainGlory a \<longrightarrow> appropriatesDivineAlone a"
    "\<forall> a. appropriatesDivineAlone a \<longrightarrow> mortal a"
  shows "\<forall> a. seeksVainGlory a \<longrightarrow> mortal a"
  using assms by blast

lemma the_warning_about_praises_subtle_danger_yields_gravity_only_if_every_danger_measures_a_present_fault:
  fixes subtleDanger presentlyGrave :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "subtleDanger appetite"
    "\<forall> a. subtleDanger a \<longrightarrow> presentlyGrave a"
  shows "presentlyGrave appetite"
  using assms by blast

lemma chrysostoms_case_of_vainglory_among_christs_servants_blocks_its_classification_as_always_mortal:
  fixes vainGlory inServant mortal :: "'a \<Rightarrow> bool"
    and caseAct :: "'a"
  assumes "vainGlory caseAct \<and> inServant caseAct"
    "\<forall> a. inServant a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. vainGlory a \<longrightarrow> mortal a)"
  using assms by blast

lemma loss_of_merit_for_a_work_done_for_display_leaves_open_the_merit_of_another_work:
  fixes meritorious :: "'a \<Rightarrow> bool"
    and display other :: "'a"
  assumes "\<not> meritorious display"
    "meritorious other"
  shows "display \<noteq> other \<and> \<not> (\<forall> a. \<not> meritorious a)"
  using assms by blast

lemma seeking_a_recognition_due_to_a_human_being_need_not_usurp_a_glory_reserved_to_god:
  fixes vainlySought humanlyDue reservedToGod :: "'a \<Rightarrow> bool"
    and recognition :: "'a"
  assumes "vainlySought recognition"
    "humanlyDue recognition"
    "\<forall> a. humanlyDue a \<longrightarrow> \<not> reservedToGod a"
  shows "\<not> (\<forall> a. vainlySought a \<longrightarrow> reservedToGod a)"
  using assms by blast

lemma a_venial_love_of_recognition_can_be_dangerous_by_disposing_to_presumption:
  fixes predisposesToPresumption dangerous presentlyMortal :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "predisposesToPresumption appetite"
    "\<forall> a. predisposesToPresumption a \<longrightarrow> dangerous a"
    "\<not> presentlyMortal appetite"
  shows "\<exists> a. dangerous a \<and> \<not> presentlyMortal a"
  using assms by blast

end
