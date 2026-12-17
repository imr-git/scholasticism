theory The_Order_Of_Suggestion_Desire_Belief_And_Action_In_Genesis_Disputed
  imports Lombard_Pride_And_Initial_Knowledge_Arguments Aquinas_ImageAndInnocence First_In_Aversion_Last_In_Return_And_Gregorys_Queen_Of_Vices_Disputed
begin

lemma pauls_identification_of_disobedience_does_not_establish_that_the_exterior_disobedience_was_the_first_disorder:
  fixes exceeding pride beforeBreach :: "'a \<Rightarrow> bool"
    and motive :: "'a"
  assumes "exceeding motive"
    "\<forall> a. exceeding a \<longrightarrow> pride a"
    "beforeBreach motive"
  shows "\<exists> a. pride a \<and> beforeBreach a"
  by (rule an_inward_disorder_can_precede_the_outward_act_of_disobedience[where inordinateAspiration=exceeding and pride=pride and precedes=beforeBreach and interiorMotion=motive, OF assms])

lemma the_first_external_temptation_does_not_by_itself_supply_a_first_culpable_assent:
  fixes hearer :: "'p"
    and hears consents guilty :: "'p \<Rightarrow> bool"
  assumes "hears hearer"
    "\<not> consents hearer"
    "\<forall> p. guilty p \<longrightarrow> consents p"
  shows "(\<not> guilty hearer) \<and> \<not> (\<forall> p. hears p \<longrightarrow> guilty p)"
  by (rule an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=hearer and suggested=hears and consents=consents and guiltyOfAssent=guilty, OF assms])

lemma promising_knowledge_does_not_settle_whether_knowing_or_superiority_was_the_ultimate_end:
  fixes offered desired :: "'g \<Rightarrow> bool"
    and soughtFor :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and knowledge excellence :: "'g"
  assumes "offered knowledge"
    "desired excellence"
    "soughtFor knowledge excellence"
    "knowledge \<noteq> excellence"
  shows "\<exists> x y. offered x \<and> desired y \<and> soughtFor x y \<and> x \<noteq> y"
  using assms by blast

lemma a_false_belief_reported_in_the_reading_of_first_timothy_does_not_prove_there_was_no_earlier_desire:
  fixes earlier :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and wronglyBelieved disorderedDesire :: "'e \<Rightarrow> bool"
    and belief appetite :: "'e"
  assumes "wronglyBelieved belief"
    "disorderedDesire appetite"
    "earlier appetite belief"
  shows "\<exists> b m. wronglyBelieved b \<and> disorderedDesire m \<and> earlier m b"
  using assms by blast

lemma the_combination_of_sirach_and_romans_needs_a_ground_for_applying_formal_priority_to_this_first_act:
  fixes firstByForm firstInTime :: "'a \<Rightarrow> bool"
    and pride :: "'a"
  assumes "firstByForm pride"
    "\<not> firstInTime pride"
  shows "\<not> (\<forall> a. firstByForm a \<longrightarrow> firstInTime a)"
  by (rule priority_in_the_order_of_aversion_is_distinct_from_priority_in_time[where firstByForm=firstByForm and firstInTime=firstInTime and cause=pride, OF assms])

lemma when_disobedience_is_chosen_for_an_inordinate_end_its_exterior_description_does_not_give_it_priority_over_the_end:
  fixes chosenFor earlier :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and disobedience excellence :: "'a"
  assumes "chosenFor disobedience excellence"
    "\<forall> a b. chosenFor a b \<longrightarrow> earlier b a"
    "\<forall> a b. earlier a b \<longrightarrow> \<not> earlier b a"
  shows "earlier excellence disobedience \<and> \<not> earlier disobedience excellence"
  using assms by blast

lemma the_good_appearance_of_food_in_genesis_can_supply_a_later_motive_for_eating:
  fixes encourages earlier :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and promise appetite eating :: "'e"
  assumes "encourages appetite eating"
    "earlier promise appetite"
    "\<forall> a b. earlier a b \<longrightarrow> \<not> earlier b a"
  shows "encourages appetite eating \<and> \<not> earlier appetite promise"
  using assms by blast

lemma a_promised_knowledge_can_be_desired_as_a_means_to_superiority:
  fixes clauseBefore pursuedFor :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and likeness knowledge :: "'g"
  assumes "clauseBefore likeness knowledge"
    "pursuedFor knowledge likeness"
    "\<forall> g. \<not> pursuedFor g g"
  shows "clauseBefore likeness knowledge \<and> knowledge \<noteq> likeness"
  using assms by metis

lemma a_proud_choice_can_follow_the_suggestion_and_precede_belief_and_the_outward_deed:
  fixes suggestion pride belief deed :: nat
  assumes occasion: "suggestion < pride" and assent: "pride < belief" and action: "belief < deed"
  shows "(suggestion < deed \<and> \<not> pride < suggestion) \<and> suggestion < belief \<and> pride < deed"
proof -
  have motive: "pride < deed" by (rule less_trans[OF assent action])
  have earlier: "suggestion < deed \<and> \<not> pride < suggestion" by (rule pride_can_precede_the_outward_act_without_preceding_the_suggestion[OF occasion motive])
  have "suggestion < belief" by (rule less_trans[OF occasion assent])
  with earlier motive show ?thesis by blast
qed

lemma the_natural_image_in_genesis_does_not_confer_every_later_perfection_of_likeness:
  fixes human capable image perfectLove gloriousImage :: "'p \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> capable x"
    "\<forall> x. capable x \<longrightarrow> image x"
    "\<forall> x. gloriousImage x \<longrightarrow> perfectLove x"
    "\<exists> x. human x \<and> \<not> perfectLove x"
  shows "(\<forall> x. human x \<longrightarrow> image x) \<and> \<not> (\<forall> x. human x \<longrightarrow> gloriousImage x)"
  by (rule the_natural_image_is_universal_while_glory_is_a_further_perfection[where human=human and capableOfGod=capable and naturalImage=image and perfectLove=perfectLove and gloriousImage=gloriousImage, OF assms])

lemma a_natural_desire_to_know_does_not_order_every_manner_of_seeking_knowledge:
  fixes naturalObject excess proportionate ordered :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "naturalObject desire"
    "excess desire"
    "\<forall> a. excess a \<longrightarrow> \<not> proportionate a"
    "\<forall> a. ordered a \<longrightarrow> proportionate a"
  shows "\<not> (\<forall> a. naturalObject a \<longrightarrow> ordered a)"
  by (rule natural_hunger_illustrates_how_a_good_object_and_an_excessive_desire_can_coincide[where naturalObject=naturalObject and exceeds=excess and proportional=proportionate and reasonable=ordered and appetite=desire, OF assms])

lemma wisdom_excludes_deliberate_choice_of_known_impossibility_without_excluding_every_participated_likeness:
  fixes knownImpossible chosen :: "'g \<Rightarrow> bool"
    and equality likeness :: "'g"
  assumes "knownImpossible equality"
    "\<forall> g. chosen g \<longrightarrow> \<not> knownImpossible g"
    "\<not> knownImpossible likeness"
  shows "(\<not> chosen equality) \<and> equality \<noteq> likeness"
  using assms by metis

lemma augustines_reading_of_the_psalm_connects_an_attempt_at_divine_likeness_to_a_loss_of_prior_happiness:
  fixes sought attained lost :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and choice :: "'a"
    and divineLikeness felicity :: "'g"
  assumes "sought choice divineLikeness"
    "\<not> attained choice divineLikeness"
    "lost choice felicity"
  shows "\<exists> a g h. sought a g \<and> \<not> attained a g \<and> lost a h"
  using assms by blast

lemma the_goodness_of_the_created_likeness_leaves_open_the_manner_of_seeking_a_further_likeness:
  fixes alreadyGiven soughtUnaided :: "'g \<Rightarrow> bool"
    and nature further :: "'g"
  assumes "alreadyGiven nature"
    "\<not> alreadyGiven further"
    "soughtUnaided further"
  shows "\<exists> x y. x \<noteq> y \<and> alreadyGiven x \<and> soughtUnaided y"
  using assms by metis

lemma seeking_knowledge_above_the_measure_of_reason_can_fail_while_its_object_remains_a_good:
  fixes wantsKnowledge exceedsDue proportional right :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "wantsKnowledge desire"
    "exceedsDue desire"
    "\<forall> a. exceedsDue a \<longrightarrow> \<not> proportional a"
    "\<forall> a. right a \<longrightarrow> proportional a"
  shows "wantsKnowledge desire \<and> \<not> right desire"
proof -
 have "\<not> right desire" by (rule aspiration_above_ones_due_measure_conflicts_with_right_reason[where exceedsDueExcellence=exceedsDue and proportionate=proportional, OF assms(2-4)])
 with assms(1) show ?thesis by blast
qed

lemma the_impossibility_of_equality_does_not_exclude_the_aspiration_to_imitate_under_a_limited_likeness:
  fixes seeksLikeness demandsEquality :: "'a \<Rightarrow> bool"
    and aspiration :: "'a"
  assumes "seeksLikeness aspiration"
    "\<not> demandsEquality aspiration"
  shows "\<not> (\<forall> a. seeksLikeness a \<longrightarrow> demandsEquality a)"
  by (rule imitation_of_god_and_equality_with_god_are_different_senses_of_likeness[where seeksParticipatedLikeness=seeksLikeness and demandsAbsoluteEquality=demandsEquality and aspiration=aspiration, OF assms])

end
