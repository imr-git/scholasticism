theory Common_Roots_And_The_Distinct_Purposes_Of_The_Chief_Vices
  imports Culpable_Ignorance_And_The_Governance_Of_Delight The_Rational_Principle_And_The_Species_Of_The_Act The_Seven_Motives_And_Gregorys_Ordering_Of_The_Vices
begin

datatype historical_chief_name84 = NGluttony84 | NLust84 | NAvarice84 | NAnger84 | NSadness84 | NAcedia84 | NVainglory84 | NPride84 | NEnvy84
definition cassian_order84 :: "historical_chief_name84 list" where
 "cassian_order84 = [NGluttony84,NLust84,NAvarice84,NAnger84,NSadness84,NAcedia84,NVainglory84,NPride84]"
definition gregory_order84 :: "historical_chief_name84 list" where
 "gregory_order84 = [NVainglory84,NEnvy84,NAnger84,NSadness84,NAvarice84,NGluttony84,NLust84]"
datatype happiness_aspect84 = Perfection84 | Sufficiency84 | Pleasure84
fun promised_aspect84 :: "motive84 \<Rightarrow> happiness_aspect84 option" where
 "promised_aspect84 Acclaim84 = Some Perfection84" | "promised_aspect84 Possessions84 = Some Sufficiency84"
| "promised_aspect84 Sustenance84 = Some Pleasure84" | "promised_aspect84 Propagation84 = Some Pleasure84"
| "promised_aspect84 OwnBurden84 = None" | "promised_aspect84 RivalGood84 = None" | "promised_aspect84 Retaliation84 = None"

lemma pauls_instruction_to_the_rich_to_share_their_goods_distinguishes_possession_of_riches_from_the_covetous_desire_which_he_rebukes:
  fixes giver seeker :: "'p"
    and owns desiresRiches readyToShare mayAssist fallsIntoSnare :: "'p \<Rightarrow> bool"
  assumes "owns giver \<and> readyToShare giver \<and> \<not> desiresRiches giver"
    "\<forall> p. owns p \<longrightarrow> readyToShare p \<longrightarrow> mayAssist p"
    "desiresRiches seeker"
    "\<forall> p. desiresRiches p \<longrightarrow> fallsIntoSnare p"
  shows "(owns giver \<and> mayAssist giver \<and> \<not> desiresRiches giver) \<and> fallsIntoSnare seeker \<and> \<not> (\<forall> p. owns p \<longrightarrow> desiresRiches p)"
  using assms by blast

lemma the_planting_and_building_images_in_ephesians_distinguish_the_nourishment_of_fruit_from_the_foundation_of_a_dwelling:
  fixes believer :: "'p"
    and rooted founded drawsNourishment bearsFruit dwelling :: "'p \<Rightarrow> bool"
  assumes "rooted believer \<and> founded believer"
    "\<forall> p. rooted p \<longrightarrow> drawsNourishment p"
    "\<forall> p. drawsNourishment p \<longrightarrow> bearsFruit p"
    "\<forall> p. founded p \<longrightarrow> dwelling p"
  shows "(drawsNourishment believer \<and> bearsFruit believer) \<and> dwelling believer"
  using assms by blast

lemma the_general_desire_for_ones_own_good_and_the_special_desire_for_excellence_supply_different_claims_about_the_beginning_of_sin:
  fixes fault :: "'a"
    and inordinate turnsToMutable turnsFromRule makesRankProximate makesRichesProximate :: "'a \<Rightarrow> bool"
  assumes "inordinate fault"
    "\<forall> a. inordinate a \<longrightarrow> turnsToMutable a"
    "\<forall> a. inordinate a \<longrightarrow> turnsFromRule a"
    "\<not> makesRankProximate fault \<and> \<not> makesRichesProximate fault"
  shows "(turnsToMutable fault \<and> turnsFromRule fault) \<and> \<not> (\<forall> a. inordinate a \<longrightarrow> makesRankProximate a \<or> makesRichesProximate a)"
  using assms by blast

lemma acts_of_distinct_exterior_kinds_can_remain_distinct_under_the_one_purpose_that_gives_a_capital_vice_its_directive_role:
  fixes first second :: "'a"
    and exterior interior :: "'a \<Rightarrow> 'k"
    and intended :: "'a \<Rightarrow> 'g"
    and byEnd :: "'g \<Rightarrow> 'k"
    and glory :: "'g"
    and directs :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "exterior first \<noteq> exterior second"
    "intended first = glory \<and> intended second = glory"
    "\<forall> a. interior a = byEnd (intended a)"
    "\<forall> a. intended a = glory \<longrightarrow> directs glory a"
  shows "(directs glory first \<and> directs glory second) \<and> (interior first = interior second \<and> exterior first \<noteq> exterior second)"
proof -
  have same: "intended first = intended second" using assms(2) by simp
  note h = several_exterior_kinds_can_be_ordered_to_one_end_of_vainglory[where a=first and b=second and exterior=exterior and interior=interior and intended=intended and byEnd=byEnd, OF assms(1) same assms(3)]
  from h assms(2,4) show ?thesis by blast
qed

lemma gregorys_order_from_vainglory_to_envy_to_anger_has_two_proximate_links_even_while_he_calls_pride_the_common_root:
  fixes pride glory envy anger :: "'v"
    and immediate origin :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "immediate pride glory \<and> immediate glory envy \<and> immediate envy anger"
    "\<forall> a b. immediate a b \<longrightarrow> origin a b"
    "\<forall> a b c. origin a b \<longrightarrow> origin b c \<longrightarrow> origin a c"
  shows "(origin pride anger \<and> origin glory anger) \<and> (immediate glory envy \<and> immediate envy anger)"
  using assms by blast

lemma the_lists_of_cassian_and_gregory_differ_in_membership_as_well_as_in_their_number_of_principal_names:
  "length cassian_order84 = 8 \<and> length gregory_order84 = 7 \<and> filter (\<lambda>v. v \<notin> set gregory_order84) cassian_order84 = [NAcedia84,NPride84] \<and> filter (\<lambda>v. v \<notin> set cassian_order84) gregory_order84 = [NEnvy84]"
  by (simp add: cassian_order84_def gregory_order84_def)

lemma perfection_sufficiency_and_pleasure_can_explain_four_direct_motives_because_two_different_bodily_goods_promise_pleasure:
  "promised_aspect84 Acclaim84 = Some Perfection84 \<and> promised_aspect84 Possessions84 = Some Sufficiency84 \<and> (promised_aspect84 Sustenance84 = Some Pleasure84 \<and> promised_aspect84 Propagation84 = Some Pleasure84) \<and> by_motive84 Sustenance84 \<noteq> by_motive84 Propagation84"
  by simp

lemma failure_to_learn_a_binding_and_accessible_rule_can_be_related_to_sloth_without_relating_every_absence_of_knowledge_to_sloth:
  fixes inaccessible neglected :: "'a"
    and misses canKnow oughtKnow imputable shirksLearning fromSloth :: "'a \<Rightarrow> bool"
  assumes "misses inaccessible \<and> \<not> canKnow inaccessible"
    "\<forall> a. imputable a \<longrightarrow> canKnow a"
    "misses neglected \<and> canKnow neglected \<and> oughtKnow neglected"
    "\<forall> a. misses a \<longrightarrow> canKnow a \<longrightarrow> oughtKnow a \<longrightarrow> imputable a"
    "shirksLearning neglected"
    "\<forall> a. imputable a \<longrightarrow> shirksLearning a \<longrightarrow> fromSloth a"
    "\<forall> a. fromSloth a \<longrightarrow> imputable a"
  shows "(imputable neglected \<and> fromSloth neglected) \<and> (misses inaccessible \<and> \<not> fromSloth inaccessible) \<and> \<not> (\<forall> a. misses a \<longrightarrow> fromSloth a)"
proof -
  note h = ignorance_of_something_beyond_ones_capacity_and_neglect_of_an_accessible_duty_of_knowledge_need_different_assessments[where inaccessible=inaccessible and neglected=neglected and misses=misses and canKnow=canKnow and oughtKnow=oughtKnow and imputable=imputable, OF assms(1-4)]
  from h assms(1,5-7) show ?thesis by blast
qed

end
