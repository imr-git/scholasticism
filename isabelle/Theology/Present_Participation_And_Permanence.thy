theory Present_Participation_And_Permanence
  imports Capacity_And_Degrees_Of_Happiness
begin

lemma the_psalms_predicate_can_apply_to_the_traveler_in_either_of_two_senses:
  fixes p :: "'p" and walks hopes shares calledBlessed alreadyPerfect :: "'p \<Rightarrow> bool"
  assumes "walks p" "\<And>x. walks x \<Longrightarrow> hopes x \<or> shares x" "\<And>x. hopes x \<Longrightarrow> calledBlessed x"
    "\<And>x. shares x \<Longrightarrow> calledBlessed x" "\<not> alreadyPerfect p"
  shows "calledBlessed p \<and> \<not> (\<forall>x. calledBlessed x \<longrightarrow> alreadyPerfect x)" using assms by blast

lemma two_finite_participants_can_differ_in_the_species_of_their_operations:
  fixes wayfarer saint :: "'p" and finiteShare knowsByEssence complete :: "'p \<Rightarrow> bool"
  assumes "finiteShare wayfarer" "finiteShare saint" "\<not> knowsByEssence wayfarer" "knowsByEssence saint"
    "\<And>x. complete x \<longleftrightarrow> knowsByEssence x"
  shows "finiteShare wayfarer \<and> finiteShare saint \<and> \<not> complete wayfarer \<and> complete saint \<and>
    \<not> (\<forall>x. finiteShare x \<longrightarrow> \<not> complete x)" using assms by blast

lemma popular_judgment_can_have_a_true_basis_while_mistaking_likeness_for_the_end:
  fixes present final :: "'g" and resembles :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and accepted :: "'g \<Rightarrow> bool"
  assumes "accepted present" "resembles present final" "present \<noteq> final"
  shows "(\<exists>g. accepted g \<and> resembles g final) \<and> \<not> (\<forall>g. accepted g \<longrightarrow> g = final)" using assms by blast

lemma present_misery_and_unfulfilled_desire_each_exclude_perfect_happiness:
  fixes p :: "'p" and life :: "'g" and present perfect :: "'p \<Rightarrow> bool"
    and wants keeps :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and suffers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes here: "present p" and job: "\<And>x. present x \<Longrightarrow> \<exists>e. suffers x e"
    and good: "\<And>x e. perfect x \<Longrightarrow> \<not> suffers x e" and mortal: "\<forall>x. present x \<longrightarrow> \<not> keeps x life"
    and desire: "wants p life" and satiety: "\<forall>x g. perfect x \<longrightarrow> wants x g \<longrightarrow> keeps x g"
  shows "((\<exists>e. suffers p e) \<and> \<not> perfect p) \<and> ((wants p life \<and> \<not> keeps p life) \<and> \<not> perfect p)"
proof -
  have evil: "\<not> perfect p" using job[OF here] good by blast
  have desireProof: "\<not> perfect p" using mortality_leaves_desire_unfulfilled[OF mortal desire satiety here] .
  show ?thesis by (intro conjI, rule job[OF here], rule evil, rule desire, use mortal here in blast, rule desireProof)
qed

lemma ordinary_embodied_cognition_precludes_the_vision_required_for_complete_happiness:
  fixes ordinary sees blessed :: "'p \<Rightarrow> bool" and uses :: "'p \<Rightarrow> 'f \<Rightarrow> bool" and material adequate :: "'f \<Rightarrow> bool"
  assumes embodied: "\<forall>x. ordinary x \<longrightarrow> sees x \<longrightarrow> (\<exists>f. material f \<and> uses x f \<and> adequate f)"
    and disparity: "\<forall>f. material f \<longrightarrow> \<not> adequate f" and endOfMan: "\<And>x. blessed x \<Longrightarrow> sees x"
  shows "\<forall>p. ordinary p \<longrightarrow> \<not> blessed p"
  using ordinary_embodied_mode_excludes_vision[OF embodied disparity] endOfMan by blast

lemma adversity_can_limit_virtuous_activity_without_removing_every_act:
  fixes s :: "'s" and blocked endures :: "'a" and performs virtuous :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and obstructed bearsWell :: "'s \<Rightarrow> bool"
  assumes "obstructed s" "\<And>x. obstructed x \<Longrightarrow> \<not> performs x blocked"
    "bearsWell s" "\<And>x. bearsWell x \<Longrightarrow> performs x endures \<and> virtuous x endures"
  shows "\<not> performs s blocked \<and> (\<exists>a. performs s a \<and> virtuous s a) \<and> endures \<noteq> blocked"
  using assms by blast

lemma loss_of_knowledge_or_attention_interrupts_contemplation_while_vice_removes_virtuous_action:
  fixes contemplates knows attends actsVirtuously vicious :: "'s \<Rightarrow> bool"
  assumes "\<And>s. contemplates s \<Longrightarrow> knows s \<and> attends s" "\<And>s. vicious s \<Longrightarrow> \<not> actsVirtuously s"
  shows "(\<forall>s. (\<not> knows s \<or> \<not> attends s) \<longrightarrow> \<not> contemplates s) \<and> (\<forall>s. vicious s \<longrightarrow> \<not> actsVirtuously s)"
  using assms by blast

lemma perfect_happiness_excludes_both_fear_and_a_falsely_assured_future_loss:
  fixes p :: "'p" and happy assured loss err afraid :: "'p \<Rightarrow> bool"
  assumes h: "happy p" and peace: "\<And>x. happy x \<Longrightarrow> \<not> afraid x"
    and insecurity: "\<And>x. happy x \<Longrightarrow> \<not> assured x \<Longrightarrow> afraid x"
    and falsity: "\<forall>x. assured x \<longrightarrow> loss x \<longrightarrow> err x" and truth: "\<forall>x. happy x \<longrightarrow> \<not> err x"
  shows "assured p \<and> \<not> afraid p \<and> \<not> loss p"
proof -
  have secure: "\<forall>x. happy x \<longrightarrow> assured x" using peace insecurity by blast
  show ?thesis using security_of_perfect_happiness[OF secure falsity truth h] peace h secure by blast
qed

lemma sufficiency_and_the_absence_of_bitterness_exclude_voluntary_abandonment:
  fixes p :: "'p" and sees lacks bitter abandons :: "'p \<Rightarrow> bool"
  assumes "sees p" "\<And>x. sees x \<Longrightarrow> \<not> lacks x" "\<And>x. sees x \<Longrightarrow> \<not> bitter x"
    "\<And>x. abandons x \<Longrightarrow> lacks x \<or> bitter x"
  shows "\<not> abandons p" using assms by blast

lemma rectitude_and_the_superiority_of_union_close_the_other_two_routes_to_loss:
  fixes p :: "'p" and happy sees upright fault penalty selfLoss outsideLoss loss :: "'p \<Rightarrow> bool"
    and loves ordered :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes h: "happy p" and vision: "\<forall>x. happy x \<longrightarrow> sees x"
    and ord: "\<forall>x g. sees x \<longrightarrow> loves x g \<longrightarrow> ordered x g"
    and rectitude: "\<forall>x. (\<forall>g. loves x g \<longrightarrow> ordered x g) \<longrightarrow> upright x"
    and innocence: "\<And>x. upright x \<Longrightarrow> \<not> fault x" and justice: "\<And>x. penalty x \<Longrightarrow> fault x"
    and volition: "\<not> selfLoss p" and union: "\<And>x. sees x \<Longrightarrow> \<not> outsideLoss x"
    and routes: "\<And>x. loss x \<Longrightarrow> selfLoss x \<or> penalty x \<or> outsideLoss x"
  shows "\<not> penalty p \<and> \<not> outsideLoss p \<and> \<not> loss p"
  using vision_orders_the_will[OF vision ord rectitude h] assms by blast

lemma mutability_in_a_natural_respect_does_not_force_the_loss_of_a_divine_gift:
  shows "\<exists>naturalState :: nat \<Rightarrow> nat. \<exists>participates :: nat \<Rightarrow> bool.
    naturalState 0 \<noteq> naturalState 1 \<and> (\<forall>t. participates t) \<and> \<not> (\<exists>t. \<not> participates t)"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>t. True"], simp)

lemma alternative_willing_of_means_can_coexist_with_invariable_willing_of_the_end:
  shows "\<exists>willsMeans willsEnd :: bool \<Rightarrow> bool.
    willsMeans True \<and> \<not> willsMeans False \<and> (\<forall>s. willsEnd s) \<and> \<not> (\<exists>s. \<not> willsEnd s)"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>s. True"], simp)

lemma an_acquired_participation_with_a_first_stage_can_have_no_last_stage:
  shows "\<exists>receives :: nat \<Rightarrow> bool. \<not> receives 0 \<and> receives 1 \<and>
    (\<forall>t. receives t \<longrightarrow> receives (t+1)) \<and> \<not> (\<exists>t. receives t \<and> \<not> receives (t+1))"
  by (rule exI[of _ "\<lambda>t. 0 < t"], simp)

lemma the_promised_continuance_excludes_an_alternating_return_to_misery:
  fixes p :: "'p" and entered :: nat and life blessed miserable :: "'p \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<And>t. entered \<le> t \<Longrightarrow> life p t" "\<And>x t. life x t \<Longrightarrow> blessed x t"
    "\<And>x t. blessed x t \<Longrightarrow> \<not> miserable x t"
  shows "blessed p entered \<and> \<not> (\<exists>t. entered \<le> t \<and> miserable p t)" using assms by force

end
