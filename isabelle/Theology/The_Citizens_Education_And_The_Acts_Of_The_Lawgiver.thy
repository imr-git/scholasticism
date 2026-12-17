theory The_Citizens_Education_And_The_Acts_Of_The_Lawgiver
  imports Lombard_Cardinal_Virtues_And_Fear_Arguments What_The_Augustinian_Definition_Includes Learning_Virtue_Under_Law_And_The_Acts_Proper_To_A_Lawgiver
begin

lemma a_virtue_formed_in_repeated_acts_is_a_counterexample_to_extending_the_efficient_cause_clause_to_every_good_habit:
  fixes acquired infused good gift :: "'h \<Rightarrow> bool"
    and practiceVirtue givenVirtue :: "'h"
  assumes "acquired practiceVirtue"
    "infused givenVirtue"
    "\<forall> h. acquired h \<longrightarrow> good h \<and> \<not> gift h"
    "\<forall> h. infused h \<longrightarrow> good h \<and> gift h"
  shows "(\<exists> h. good h \<and> gift h) \<and> (\<exists> h. good h \<and> \<not> gift h) \<and> practiceVirtue \<noteq> givenVirtue \<and> \<not> (\<forall> h. good h \<longrightarrow> gift h)"
proof -
 note pair = adding_the_efficient_cause_clause_restricts_the_definition_to_a_proper_subclass[where a=practiceVirtue and i=givenVirtue and acquired=acquired and infused=infused and good=good and gift=gift, OF assms(1-4)]
 from pair show ?thesis by blast
qed

lemma lawgivers_who_aim_to_habituate_citizens_can_differ_in_whether_the_training_succeeds_and_in_whom_it_reaches:
  fixes successful failing :: "'l"
    and pupil outsider :: "'p"
    and intendsEducation succeeds :: "'l \<Rightarrow> bool"
    and citizen reaches :: "'l \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> l. intendsEducation l"
    "succeeds successful \<and> \<not> succeeds failing"
    "\<forall> l p. reaches l p \<longrightarrow> citizen l p"
    "reaches successful pupil"
    "\<not> citizen successful outsider"
  shows "(intendsEducation failing \<and> \<not> succeeds failing) \<and> (citizen successful pupil \<and> \<not> reaches successful outsider) \<and> successful \<noteq> failing \<and> \<not> (\<forall> l. intendsEducation l \<longrightarrow> succeeds l)"
  using assms by blast

lemma a_practice_entered_after_infusion_can_preserve_and_further_what_it_could_not_have_been_the_first_to_give:
  fixes giftTime exerciseTime :: "'t"
    and holds trains sustains furthers firstGives :: "'t \<Rightarrow> bool"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "holds giftTime \<and> before giftTime exerciseTime"
    "trains exerciseTime"
    "\<forall> t u. holds t \<longrightarrow> before t u \<longrightarrow> trains u \<longrightarrow> sustains u \<and> furthers u"
    "\<forall> t u. holds t \<longrightarrow> before t u \<longrightarrow> \<not> firstGives u"
  shows "(sustains exerciseTime \<and> furthers exerciseTime \<and> \<not> firstGives exerciseTime) \<and> \<not> (\<forall> t. sustains t \<longrightarrow> firstGives t)"
  using assms by blast

lemma aristotles_rower_and_pilot_can_share_the_safety_of_the_voyage_as_their_end_without_sharing_their_distinctive_tasks:
  fixes rower pilot :: "'p"
    and rowing steering :: "'a"
    and safety :: "'e"
    and task :: "'p \<Rightarrow> 'a"
    and serves :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "task rower = rowing \<and> task pilot = steering"
    "rowing \<noteq> steering"
    "serves rowing safety \<and> serves steering safety"
  shows "(serves (task rower) safety \<and> serves (task pilot) safety) \<and> rower \<noteq> pilot \<and> \<not> (\<forall> p q e. serves (task p) e \<longrightarrow> serves (task q) e \<longrightarrow> task p = task q)"
  using assms by blast

lemma augustines_new_royal_command_can_depart_from_a_local_custom_while_obedience_preserves_the_bond_of_the_community:
  fixes novel usual :: "'a"
    and established commanded withinPower owed honorsPact :: "'a \<Rightarrow> bool"
  assumes "established usual"
    "\<not> established novel"
    "commanded novel \<and> withinPower novel"
    "\<forall> a. commanded a \<longrightarrow> withinPower a \<longrightarrow> owed a"
    "\<forall> a. owed a \<longrightarrow> honorsPact a"
  shows "(owed novel \<and> honorsPact novel \<and> \<not> established novel) \<and> usual \<noteq> novel \<and> \<not> (\<forall> a. honorsPact a \<longrightarrow> established a)"
  using assms by blast

lemma fitness_for_a_regime_advancing_the_private_end_of_its_ruler_is_consistent_with_failure_of_the_measure_of_just_civic_goodness:
  fixes subject :: "'p"
    and aim :: "'e"
    and serves :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and merelyPrivate common :: "'e \<Rightarrow> bool"
    and usefulToRegime justByThisEnd :: "'p \<Rightarrow> bool"
  assumes "serves subject aim"
    "merelyPrivate aim"
    "\<forall> e. merelyPrivate e \<longrightarrow> \<not> common e"
    "\<forall> p. serves p aim \<longrightarrow> usefulToRegime p"
    "\<forall> p. justByThisEnd p \<longrightarrow> common aim"
  shows "(usefulToRegime subject \<and> \<not> justByThisEnd subject) \<and> \<not> (\<forall> p. usefulToRegime p \<longrightarrow> justByThisEnd p)"
  using assms by blast

lemma modestinuss_explicit_four_functions_leave_three_after_command_is_removed_from_the_list:
  fixes command forbid permit punish :: "'x"
    and operations :: "'x list"
  assumes "operations = [command, forbid, permit, punish]"
  shows "length operations = 4 \<and> drop 1 operations = [forbid, permit, punish] \<and> length (drop 1 operations) = 3 \<and> length (drop 1 operations) \<noteq> 4"
using assms by simp

lemma permission_to_request_a_reward_in_isidore_does_not_guarantee_that_the_request_will_be_granted:
  fixes first second :: "'p"
    and brave mayRequest requests granted :: "'p \<Rightarrow> bool"
  assumes "brave first \<and> brave second"
    "\<forall> p. brave p \<longrightarrow> mayRequest p"
    "requests first \<and> requests second"
    "granted first \<and> \<not> granted second"
  shows "(mayRequest first \<and> requests first \<and> granted first) \<and> (mayRequest second \<and> requests second \<and> \<not> granted second) \<and> \<not> (\<forall> p. mayRequest p \<longrightarrow> requests p \<longrightarrow> granted p)"
  using assms by blast

lemma the_apostles_counsel_to_a_convert_with_a_willing_unbelieving_spouse_can_have_divine_authority_without_being_a_dominical_precept_spoken_in_person:
  fixes marriage virginity :: "'a"
    and advises fromLord directPrecept concernsMarriage concernsVirginity :: "'a \<Rightarrow> bool"
  assumes "advises marriage \<and> fromLord marriage"
    "\<not> directPrecept marriage"
    "concernsMarriage marriage \<and> concernsVirginity virginity"
    "\<forall> a. concernsVirginity a \<longrightarrow> \<not> concernsMarriage a"
  shows "(advises marriage \<and> fromLord marriage \<and> \<not> directPrecept marriage) \<and> marriage \<noteq> virginity \<and> \<not> (\<forall> a. fromLord a \<longrightarrow> directPrecept a)"
  using assms by blast

lemma the_unwilling_agent_who_would_omit_the_good_with_impunity_does_not_supply_the_love_of_justice_exercised_in_initial_charity:
  fixes beginner servant :: "'p"
    and hasCharity purelyServile assents trusts doesGood doesWell wouldOmitIfSafe :: "'p \<Rightarrow> bool"
  assumes "hasCharity beginner"
    "purelyServile servant"
    "assents servant \<and> doesGood servant"
    "\<forall> p. hasCharity p \<longrightarrow> trusts p \<and> doesWell p"
    "\<forall> p. purelyServile p \<longrightarrow> \<not> trusts p \<and> \<not> doesWell p"
    "wouldOmitIfSafe servant"
  shows "(doesWell beginner \<and> \<not> purelyServile beginner) \<and> (doesGood servant \<and> wouldOmitIfSafe servant \<and> \<not> doesWell servant) \<and> \<not> (\<forall> p. doesGood p \<longrightarrow> doesWell p)"
proof -
 note pair = the_masters_test_of_believing_into_god_and_doing_good_well_excludes_merely_servile_fear_even_from_inchoate_charity[where beginner=beginner and servant=servant and hasCharity=hasCharity and purelyServile=purelyServile and assents=assents and trusts=trusts and doesGood=doesGood and doesWell=doesWell, OF assms(1-5)]
 from pair assms(6) show ?thesis by blast
qed

lemma cajetans_private_bystander_who_merely_stays_silent_exercises_a_different_act_from_a_superior_giving_authoritative_permission:
  fixes holder bystander :: "'p"
    and leavesUnopposed office authorizes :: "'p \<Rightarrow> bool"
  assumes "leavesUnopposed holder \<and> leavesUnopposed bystander"
    "authorizes holder"
    "\<not> office bystander"
    "\<forall> p. authorizes p \<longrightarrow> office p"
  shows "(leavesUnopposed holder \<and> authorizes holder) \<and> (leavesUnopposed bystander \<and> \<not> authorizes bystander) \<and> holder \<noteq> bystander \<and> \<not> (\<forall> p. leavesUnopposed p \<longrightarrow> authorizes p)"
  using assms by blast

lemma a_minor_fault_left_unprohibited_by_the_civil_rule_need_not_be_morally_indifferent_in_its_object:
  fixes neutral slight :: "'a"
    and indifferentByKind minorFault leftOpen :: "'a \<Rightarrow> bool"
  assumes "indifferentByKind neutral"
    "minorFault slight"
    "\<forall> a. minorFault a \<longrightarrow> \<not> indifferentByKind a"
    "\<forall> a. indifferentByKind a \<or> minorFault a \<longrightarrow> leftOpen a"
  shows "(leftOpen neutral \<and> indifferentByKind neutral) \<and> (leftOpen slight \<and> \<not> indifferentByKind slight) \<and> neutral \<noteq> slight \<and> \<not> (\<forall> a. leftOpen a \<longrightarrow> indifferentByKind a)"
  using assms by blast

lemma the_lawgiver_can_use_a_reward_in_education_even_when_the_power_to_offer_a_reward_is_shared_with_a_private_person:
  fixes legislator neighbor :: "'p"
    and inOffice rewards educates usesInTraining :: "'p \<Rightarrow> bool"
  assumes "inOffice legislator \<and> usesInTraining legislator"
    "\<forall> p. usesInTraining p \<longrightarrow> rewards p \<and> educates p"
    "rewards neighbor \<and> \<not> inOffice neighbor"
  shows "(inOffice legislator \<and> rewards legislator \<and> educates legislator) \<and> (rewards neighbor \<and> \<not> inOffice neighbor) \<and> \<not> (\<forall> p. rewards p \<longrightarrow> inOffice p)"
  using assms by blast

lemma a_person_becoming_accustomed_and_a_person_accustoming_another_can_belong_to_one_episode_without_being_the_same_person:
  fixes guide pupil :: "'p"
    and trains :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and takesPart becomesAccustomed :: "'p \<Rightarrow> bool"
  assumes "trains guide pupil"
    "\<forall> p q. trains p q \<longrightarrow> becomesAccustomed q"
    "\<forall> p q. trains p q \<longrightarrow> takesPart p"
    "\<not> becomesAccustomed guide"
  shows "(takesPart guide \<and> becomesAccustomed pupil) \<and> guide \<noteq> pupil \<and> \<not> (\<forall> p q. trains p q \<longrightarrow> becomesAccustomed p)"
  using assms by blast

end
