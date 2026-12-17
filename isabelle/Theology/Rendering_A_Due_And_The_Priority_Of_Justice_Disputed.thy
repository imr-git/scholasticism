theory Rendering_A_Due_And_The_Priority_Of_Justice_Disputed
  imports Passion_External_Operation_And_Equality_Disputed
begin

lemma relieving_misery_from_ones_own_possessions_challenges_the_claim_that_every_work_associated_with_justice_returns_an_existing_claim:
  fixes associatedWithJustice returnsDue :: "'a \<Rightarrow> bool"
    and relief :: "'a"
  assumes "associatedWithJustice relief"
    "\<not> returnsDue relief"
  shows "\<not> (\<forall> a. associatedWithJustice a \<longrightarrow> returnsDue a)"
  using assms by blast

lemma ciceros_association_of_beneficence_with_justice_gives_another_instance_outside_strict_repayment_under_the_objectors_reading:
  fixes liberalGift associatedWithJustice strictRepayment :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "liberalGift gift \<and> \<not> strictRepayment gift"
    "\<forall> a. liberalGift a \<longrightarrow> associatedWithJustice a"
  shows "\<exists> a. associatedWithJustice a \<and> \<not> strictRepayment a"
  using assms by blast

lemma restricting_rendering_a_due_to_transfers_of_goods_would_omit_the_duty_to_refrain_from_injuring_another:
  fixes requiredByJustice transfersGoods :: "'a \<Rightarrow> bool"
    and restraint :: "'a"
  assumes "requiredByJustice restraint"
    "\<not> transfersGoods restraint"
  shows "\<not> (\<forall> a. requiredByJustice a \<longrightarrow> transfersGoods a)"
  using assms by blast

lemma ambroses_requirement_of_guarding_common_equity_excludes_appropriating_anothers_due_for_personal_gain:
  fixes appropriatesAnother preservesEquity ambrosianJustice :: "'a \<Rightarrow> bool"
    and claim :: "'a"
  assumes "appropriatesAnother claim"
    "\<forall> a. appropriatesAnother a \<longrightarrow> \<not> preservesEquity a"
    "\<forall> a. ambrosianJustice a \<longrightarrow> preservesEquity a"
  shows "\<not> ambrosianJustice claim"
  using assms by blast

lemma a_work_moved_by_mercy_can_be_referred_to_justice_through_a_further_ordering:
  fixes elicitedBy commandedBy :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and directedTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and commandsEnd :: "'h \<Rightarrow> 'e \<Rightarrow> bool"
    and alms :: "'a"
    and mercy justice :: "'h"
    and satisfaction :: "'e"
  assumes "elicitedBy alms mercy"
    "directedTo alms satisfaction"
    "commandsEnd justice satisfaction"
    "\<forall> a v e. directedTo a e \<longrightarrow> commandsEnd v e \<longrightarrow> commandedBy a v"
  shows "elicitedBy alms mercy \<and> commandedBy alms justice"
  using assms by (rule an_act_elicited_by_mercy_can_be_directed_to_satisfaction_by_another_virtue)

lemma referring_liberality_to_justice_as_its_principal_virtue_leaves_liberality_with_its_own_act:
  fixes properTo ascribedTo :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and affiliatedTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and gift :: "'a"
    and liberality justice :: "'v"
  assumes "properTo gift liberality"
    "affiliatedTo liberality justice"
    "\<forall> a v w. properTo a v \<longrightarrow> affiliatedTo v w \<longrightarrow> ascribedTo a w"
  shows "properTo gift liberality \<and> ascribedTo gift justice"
  using assms by blast

lemma a_term_first_used_in_exchange_can_extend_by_the_same_relation_of_excess_to_a_different_kind_of_injury:
  fixes exchange excess calledGain :: "'a \<Rightarrow> bool"
    and injury :: "'a"
  assumes "\<not> exchange injury"
    "excess injury"
    "\<forall> a. excess a \<longrightarrow> calledGain a"
  shows "calledGain injury \<and> \<not> exchange injury"
  using assms by blast

lemma ranking_virtues_only_by_whether_the_giver_donates_personal_goods_yields_the_objectors_preference_for_liberality:
  fixes givesOwn strictlyRenders ranksAbove :: "'v \<Rightarrow> bool"
    and liberality justice :: "'v"
  assumes "givesOwn liberality"
    "strictlyRenders justice"
    "\<forall> v. givesOwn v \<longrightarrow> ranksAbove v"
    "\<forall> v. strictlyRenders v \<longrightarrow> \<not> ranksAbove v"
  shows "ranksAbove liberality \<and> \<not> ranksAbove justice"
  using assms by blast

lemma the_claim_that_every_ornament_is_nobler_than_what_it_adorns_would_rank_magnanimity_above_justice:
  fixes adorns ranksAbove :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and magnanimity justice :: "'v"
  assumes "adorns magnanimity justice"
    "\<forall> v w. adorns v w \<longrightarrow> ranksAbove v w"
  shows "ranksAbove magnanimity justice"
  using assms by blast

lemma using_difficulty_as_the_sole_ranking_measure_would_place_fortitude_above_justice_on_the_objectors_comparison:
  fixes harder nobler :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and fortitude justice :: "'v"
  assumes "harder fortitude justice"
    "\<forall> v w. harder v w \<longrightarrow> nobler v w"
  shows "nobler fortitude justice"
  using assms by blast

lemma ciceros_description_of_good_people_by_justice_connects_the_virtues_excellence_with_their_dealings_with_others:
  fixes just calledGood :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "just person"
    "\<forall> p. just p \<longrightarrow> calledGood p"
  shows "just person \<and> calledGood person"
  using assms by blast

lemma a_debt_of_restitution_limits_what_a_person_can_offer_as_a_gratuitous_gift_of_their_own:
  fixes owedInRestitution disposableAsOwn ownAlms :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "owedInRestitution goods"
    "\<forall> g. owedInRestitution g \<longrightarrow> \<not> disposableAsOwn g"
    "\<forall> g. ownAlms g \<longrightarrow> disposableAsOwn g"
  shows "\<not> ownAlms goods"
  using assms by (rule a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms)

lemma an_ornament_that_presupposes_justice_as_a_condition_of_virtue_cannot_establish_its_independence_from_justice:
  fixes magnanimousAsVirtue just :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<forall> a. magnanimousAsVirtue a \<longrightarrow> just a"
    "\<not> just deed"
  shows "\<not> magnanimousAsVirtue deed"
  using assms by blast

lemma greater_difficulty_in_one_setting_does_not_entail_the_same_range_of_usefulness_to_others:
  fixes justiceUseful fortitudeUsefulInComparison :: "'s \<Rightarrow> bool"
    and peace war :: "'s"
  assumes "justiceUseful peace \<and> justiceUseful war"
    "\<not> fortitudeUsefulInComparison peace"
  shows "justiceUseful war \<and> \<not> (\<forall> s. justiceUseful s \<longrightarrow> fortitudeUsefulInComparison s)"
  using assms by blast

end
