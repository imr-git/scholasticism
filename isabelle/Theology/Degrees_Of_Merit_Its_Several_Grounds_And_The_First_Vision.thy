theory Degrees_Of_Merit_Its_Several_Grounds_And_The_First_Vision
  imports Lombard_Two_Wills_And_Merit_Arguments First_Sanctification_And_The_Exercise_Of_Choice
begin

lemma a_symmetry_between_the_first_use_of_freedom_for_good_and_for_evil_would_transfer_the_angelic_impossibility:
  fixes angel christ :: "'s"
    and firstSin firstMerit :: "'s \<Rightarrow> bool"
  assumes "\<not> firstSin angel"
    "firstMerit christ \<longrightarrow> firstSin angel"
  shows "\<not> firstMerit christ"
  using assms by blast

lemma an_intact_will_can_turn_to_good_at_its_beginning_though_a_defect_presupposes_the_good_from_which_it_departs:
  fixes first :: "'t"
    and gracedTurn merits deviation sins :: "'t \<Rightarrow> bool"
  assumes "gracedTurn first"
    "\<forall> t. gracedTurn t \<longrightarrow> merits t"
    "\<not> deviation first"
    "\<forall> t. sins t \<longrightarrow> deviation t"
  shows "(merits first \<and> \<not> sins first) \<and> \<not> (\<forall> t. merits t \<longrightarrow> sins t)"
  using assms by blast

lemma the_universal_identification_of_initial_gifts_with_natural_endowments_would_exclude_merit_by_them:
  fixes act :: "'a"
    and initiallyPresent merelyNatural meritorious :: "'a \<Rightarrow> bool"
  assumes "initiallyPresent act"
    "\<forall> x. initiallyPresent x \<longrightarrow> merelyNatural x"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> meritorious x"
  shows "\<not> meritorious act"
  using assms by blast

lemma a_graced_gift_present_at_the_origin_excludes_the_rule_that_every_initial_endowment_arises_from_common_nature:
  fixes christicGift :: "'g"
    and initial givenByGrace fromCommonNature enablesMerit :: "'g \<Rightarrow> bool"
  assumes "initial christicGift \<and> givenByGrace christicGift"
    "\<forall> x. givenByGrace x \<longrightarrow> \<not> fromCommonNature x \<and> enablesMerit x"
  shows "enablesMerit christicGift \<and> \<not> (\<forall> x. initial x \<longrightarrow> fromCommonNature x)"
  using assms by blast

lemma if_already_having_a_title_precludes_meriting_again_any_later_merit_for_the_same_good_rules_out_the_first_title:
  fixes glory :: "'g"
    and firstMerit alreadyTitled laterMerit :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. firstMerit g \<longrightarrow> alreadyTitled g"
    "\<forall> g. alreadyTitled g \<longrightarrow> \<not> laterMerit g"
    "laterMerit glory"
  shows "\<not> firstMerit glory"
  using assms by blast

lemma one_reward_can_have_distinct_meritorious_grounds_without_an_increase_in_the_charity_of_the_agent:
  fixes first passion :: "'t"
    and immortality :: "'g"
    and acts charity :: "'t \<Rightarrow> nat"
    and grounds :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "acts first < acts passion"
    "charity first = charity passion"
    "grounds first immortality"
    "grounds passion immortality"
  shows "(\<exists> a b. a \<noteq> b \<and> grounds a immortality \<and> grounds b immortality) \<and> \<not> (\<forall> a b. acts a < acts b \<longrightarrow> charity a < charity b)"
proof -
  have degrees: "acts first < acts passion \<and> \<not> (\<forall>a b. acts a < acts b \<longrightarrow> charity a < charity b)" by (rule a_greater_number_of_meritorious_acts_does_not_require_a_greater_degree_of_charity[OF assms(1,2)])
  from assms(1) have "first \<noteq> passion" by auto
  with assms(3,4) degrees show ?thesis by blast
qed

lemma the_claim_that_christs_soul_has_no_room_for_progress_excludes_a_gap_before_its_first_merit_under_the_posited_test:
  fixes first :: "'t"
    and merits :: "'t \<Rightarrow> bool"
    and couldAdvance :: "bool"
  assumes "\<not> couldAdvance"
    "\<not> merits first \<longrightarrow> couldAdvance"
  shows "merits first"
  using assms by blast

lemma the_perfection_of_the_sanctified_agent_supplies_a_personal_act_as_the_ground_of_initial_merit:
  fixes first :: "'t"
    and perfect dependentOnly graced turns merits :: "'t \<Rightarrow> bool"
  assumes "perfect first"
    "\<forall> t. perfect t \<longrightarrow> \<not> dependentOnly t"
    "\<forall> t. perfect t \<longrightarrow> dependentOnly t \<or> turns t"
    "graced first"
    "\<forall> t. graced t \<longrightarrow> turns t \<longrightarrow> merits t"
  shows "turns first \<and> merits first"
proof -
  from assms(1-3) have turn: "turns first" by blast
  have merit: "merits first" by (rule graced_free_choice_contributes_the_principle_of_merit[OF assms(4) turn assms(5)])
  from turn merit show ?thesis by blast
qed

lemma taking_the_first_merit_to_be_the_ground_of_beatific_vision_would_require_an_earlier_instant_if_merit_precedes_reward:
  fixes first :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and earnsVision sees :: "'t \<Rightarrow> bool"
  assumes "\<not> (\<exists> t. earlier t first)"
    "\<forall> t. sees t \<longrightarrow> (\<exists> s. earlier s t \<and> earnsVision s)"
  shows "\<not> sees first"
  using assms by blast

lemma the_priority_of_merit_for_bodily_glory_supplies_no_priority_requirement_for_the_already_possessed_vision:
  fixes soul body :: "'g"
    and possessedInitially acquiredThroughPassion :: "'g \<Rightarrow> bool"
  assumes "possessedInitially soul"
    "\<not> acquiredThroughPassion soul"
    "acquiredThroughPassion body"
  shows "(possessedInitially soul \<and> soul \<noteq> body) \<and> \<not> (\<forall> g. possessedInitially g \<longrightarrow> acquiredThroughPassion g)"
  using assms by auto

lemma applying_lukes_sequence_of_passion_and_glory_to_every_form_of_glory_would_exclude_an_earlier_vision:
  fixes first :: "'t"
    and sees glorified hasSuffered :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. sees t \<longrightarrow> glorified t"
    "\<forall> t. glorified t \<longrightarrow> hasSuffered t"
    "\<not> hasSuffered first"
  shows "\<not> sees first"
  using assms by blast

lemma the_existence_of_a_fallen_creature_rules_out_universal_initial_beatitude_under_the_assumption_of_its_stability:
  fixes fallen :: "'p"
    and blessedInitially laterSins :: "'p \<Rightarrow> bool"
  assumes "laterSins fallen"
    "\<forall> p. blessedInitially p \<longrightarrow> \<not> laterSins p"
  shows "\<not> blessedInitially fallen \<and> \<not> (\<forall> p. blessedInitially p)"
  using assms by blast

lemma a_prerogative_of_the_assumed_humanity_can_distinguish_it_from_other_creatures_without_denial_of_its_humanity:
  fixes christ other :: "'p"
    and human united blessedInitially :: "'p \<Rightarrow> bool"
  assumes "human christ \<and> united christ"
    "\<forall> p. united p \<longrightarrow> blessedInitially p"
    "human other \<and> \<not> blessedInitially other"
  shows "(human christ \<and> blessedInitially christ) \<and> \<not> (\<forall> p q. human p \<longrightarrow> human q \<longrightarrow> (blessedInitially p \<longleftrightarrow> blessedInitially q))"
  using assms by blast

lemma the_psalms_blessed_recipient_can_be_the_assumed_humanity_without_positing_an_independently_subsisting_human_person:
  fixes first :: "'t"
    and alive united independent antecedent blessed :: "'t \<Rightarrow> bool"
  assumes "alive first"
    "\<forall> t. alive t \<longrightarrow> united t"
    "\<forall> t. antecedent t \<longrightarrow> independent t"
    "\<forall> t. united t \<longrightarrow> \<not> independent t"
    "\<forall> t. united t \<longrightarrow> blessed t"
  shows "blessed first \<and> \<not> (\<exists> t. alive t \<and> antecedent t)"
proof -
  have noOther: "\<not>(\<exists>t. alive t \<and> antecedent t)" by (rule a_rational_soul_always_united_to_another_does_not_supply_an_antecedent_human_person[OF assms(2,3,4)])
  from noOther assms(1,2,5) show ?thesis by blast
qed

end
