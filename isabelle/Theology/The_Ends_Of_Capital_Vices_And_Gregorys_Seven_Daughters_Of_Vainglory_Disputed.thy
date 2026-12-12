theory The_Ends_Of_Capital_Vices_And_Gregorys_Seven_Daughters_Of_Vainglory_Disputed
  imports The_Object_Of_Glory_Its_Witness_And_The_End_Of_Praise_Disputed
begin

lemma an_origin_in_pride_excludes_capital_status_only_if_capital_causes_must_themselves_have_no_origin:
  fixes arisesFrom :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and vainglory pride :: "'v"
  assumes "arisesFrom vainglory pride"
    "\<forall> v w. capital v \<longrightarrow> \<not> arisesFrom v w"
  shows "\<not> capital vainglory"
  using assms by blast

lemma the_temporal_priority_of_honor_to_glory_excludes_the_latter_as_capital_only_if_it_also_fixes_the_order_of_motives:
  fixes givesRiseTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and capitalMotive :: "'v \<Rightarrow> bool"
    and desireForHonor desireForGlory :: "'v"
  assumes "givesRiseTo desireForHonor desireForGlory"
    "\<not> capitalMotive desireForHonor"
    "\<forall> a b. givesRiseTo a b \<longrightarrow> capitalMotive b \<longrightarrow> capitalMotive a"
  shows "\<not> capitalMotive desireForGlory"
  using assms by blast

lemma fragility_of_glory_and_the_possibility_of_venial_fault_challenge_capital_status_under_two_restricted_measures_of_priority:
  fixes capital alwaysGrave intrinsicPriority :: "'v \<Rightarrow> bool"
    and vainglory :: "'v"
  assumes "\<not> alwaysGrave vainglory"
    "\<not> intrinsicPriority vainglory"
    "\<forall> v. capital v \<longrightarrow> alwaysGrave v \<or> intrinsicPriority v"
  shows "\<not> capital vainglory"
  using assms by blast

lemma gregorys_enumeration_allows_a_boast_to_be_directed_by_vainglory_when_display_is_its_chosen_end:
  fixes forEndOf guidedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and vainglory :: "'v"
    and boast :: "'a"
  assumes "capital vainglory"
    "forEndOf boast vainglory"
    "\<forall> a v. capital v \<longrightarrow> forEndOf a v \<longrightarrow> guidedBy a v"
  shows "guidedBy boast vainglory"
  by (rule gregorys_listing_of_avarice_as_capital_can_be_used_with_the_earlier_rule_of_direction_by_an_end[where avarice=vainglory and act=boast and forEndOf=forEndOf and guidedBy=guidedBy and capital=capital]) (use assms in auto)+

lemma the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one:
  fixes motivates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and pride vainglory boast :: "'v"
  assumes "motivates pride vainglory"
    "motivates vainglory boast"
  shows "\<exists> v. (\<exists> prior. motivates prior v) \<and> (\<exists> later. motivates v later)"
  by (rule a_vice_can_be_motivated_by_another_and_in_turn_motivate_a_further_fault[where fear=pride and avarice=vainglory and secondary=boast and motivates=motivates]) (use assms in auto)+

lemma honor_can_cause_recognition_while_the_desire_for_recognition_explains_why_the_honor_is_sought:
  fixes praise makesKnown occasionsGlory soughtAsMeans :: "'a \<Rightarrow> bool"
    and acclaim :: "'a"
  assumes "praise acclaim"
    "\<forall> a. praise a \<longrightarrow> makesKnown a"
    "\<forall> a. makesKnown a \<longrightarrow> occasionsGlory a"
    "\<forall> a. occasionsGlory a \<longrightarrow> soughtAsMeans a"
  shows "occasionsGlory acclaim \<and> soughtAsMeans acclaim"
proof -
  have g: "occasionsGlory acclaim" by (rule magnanimity_has_a_relation_to_glory_through_honor_and_praise[where honorOrPraise=praise and makesExcellenceKnown=makesKnown and occasionsGlory=occasionsGlory and acclaim=acclaim, OF assms(1-3)])
  from g assms(4) show ?thesis by blast
qed

lemma a_venial_faults_attraction_can_explain_other_choices_even_when_the_original_choice_is_not_mortal:
  fixes disposesTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and mortal :: "'a \<Rightarrow> bool"
    and firstAct later :: "'a"
  assumes "\<not> mortal firstAct"
    "mortal later"
    "disposesTo firstAct later"
  shows "\<exists> a. \<not> mortal a \<and> (\<exists> b. mortal b \<and> disposesTo a b)"
  using assms by blast

lemma describing_a_boast_as_a_species_of_pride_does_not_by_itself_identify_its_end:
  fixes prideAsSource gloryAsEnd :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "prideAsSource boast"
    "\<forall> a. prideAsSource a \<longrightarrow> \<not> gloryAsEnd a"
  shows "\<not> gloryAsEnd boast"
  using assms by blast

lemma classifying_anger_separately_from_vainglory_does_not_entail_a_unique_motive_for_a_quarrel:
  fixes moves :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and anger vainglory :: "'v"
    and quarrel :: "'a"
  assumes "moves anger quarrel"
    "anger \<noteq> vainglory"
    "\<forall> v w a. moves v a \<longrightarrow> moves w a \<longrightarrow> v = w"
  shows "\<not> moves vainglory quarrel"
  using assms by blast

lemma a_familiar_act_of_mercy_can_be_an_occasion_of_vainglory_without_an_undertaking_that_seeks_novelty:
  fixes occasionOfVainglory unusual :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "occasionOfVainglory alms"
    "\<not> unusual alms"
  shows "\<not> (\<forall> a. occasionOfVainglory a \<longrightarrow> unusual a)"
  using assms by blast

datatype vainglory_daughter = Vainglory_Boasting | Vainglory_Novelty | Vainglory_Hypocrisy | Vainglory_Obstinacy | Vainglory_Discord | Vainglory_Contention | Vainglory_Disobedience
datatype mode_of_display = Direct_Speech | Direct_Real_Deed | Direct_Feigned_Deed | Resists_In_Intellect | Resists_In_Will | Resists_In_Speech | Resists_In_Deed

fun daughter_at :: "mode_of_display \<Rightarrow> vainglory_daughter" where
  "daughter_at Direct_Speech = Vainglory_Boasting"
| "daughter_at Direct_Real_Deed = Vainglory_Novelty"
| "daughter_at Direct_Feigned_Deed = Vainglory_Hypocrisy"
| "daughter_at Resists_In_Intellect = Vainglory_Obstinacy"
| "daughter_at Resists_In_Will = Vainglory_Discord"
| "daughter_at Resists_In_Speech = Vainglory_Contention"
| "daughter_at Resists_In_Deed = Vainglory_Disobedience"

lemma gregorys_seven_daughters_are_classified_by_three_forms_of_direct_display_and_four_forms_of_refusal_to_yield:
  "(\<forall>d::vainglory_daughter. \<exists>m. daughter_at m = d) \<and> (\<forall>a b. daughter_at a = daughter_at b \<longrightarrow> a = b)"
proof (intro conjI allI)
  fix d :: vainglory_daughter
  show "\<exists>m. daughter_at m = d" by (cases d; metis daughter_at.simps)
next
  fix a b :: mode_of_display
  show "daughter_at a = daughter_at b \<longrightarrow> a = b" by (cases a; cases b; simp)
qed

lemma the_inward_source_of_a_boast_is_compatible_with_its_being_ordered_outwardly_to_recognition:
  fixes proudSource seeksGlory seeksGain :: "'a \<Rightarrow> bool"
    and display bargaining :: "'a"
  assumes "proudSource display"
    "seeksGlory display"
    "seeksGain bargaining \<and> \<not> seeksGlory bargaining"
  shows "(\<exists> a. proudSource a \<and> seeksGlory a) \<and> \<not> (\<forall> a. seeksGain a \<longrightarrow> seeksGlory a)"
  using assms by blast

lemma the_explanation_by_anger_also_calls_for_the_glory_attached_to_not_yielding:
  fixes angry prizesNotYielding angerWithVainglory :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "angry response"
    "\<not> prizesNotYielding response"
    "\<forall> a. angerWithVainglory a \<longrightarrow> prizesNotYielding a"
  shows "angry response \<and> \<not> angerWithVainglory response"
  using assms by blast

lemma giving_customary_alms_for_display_can_fail_the_order_of_charity_without_seeking_a_novel_deed:
  fixes givesAlms hasCharity seeksNovelty :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "givesAlms giver"
    "\<not> hasCharity giver"
    "\<not> seeksNovelty giver"
  shows "\<not> (\<forall> p. givesAlms p \<longrightarrow> hasCharity p) \<and> \<not> seeksNovelty giver"
proof
  show "\<not> (\<forall>p. givesAlms p \<longrightarrow> hasCharity p)" by (rule pauls_distribution_of_all_ones_goods_is_a_possible_outward_act_without_charity[where giver=giver and distributesToPoor=givesAlms and hasCharity=hasCharity, OF assms(1,2)])
  show "\<not> seeksNovelty giver" by (rule assms(3))
qed

end
