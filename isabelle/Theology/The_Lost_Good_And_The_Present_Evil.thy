theory The_Lost_Good_And_The_Present_Evil
  imports Moral_Sorrow_Causes Lombard_Mixed_Worship_Affinity_And_Sponsorship_Arguments Aquinas_PossibilityPrivationAndTheirProperMeasure
begin

lemma the_loss_of_wealth_can_hurt_without_destroying_the_foundation_that_survives_it:
  assumes riches: "good wealth \<and> attached wealth \<and> removed wealth" and relief: "evil injury \<and> removed injury"
    and faith: foundation and grief: "\<And>g. good g \<Longrightarrow> attached g \<Longrightarrow> removed g \<Longrightarrow> lossAsEvil g"
    and recovery: "\<And>g. evil g \<Longrightarrow> removed g \<Longrightarrow> lossAsGood g" and aspects: "\<And>g. lossAsGood g \<Longrightarrow> \<not> lossAsEvil g"
  shows "(foundation \<and> lossAsEvil wealth) \<and> (lossAsGood injury \<and> \<not> lossAsEvil injury) \<and> \<not> (\<forall>g. removed g \<longrightarrow> lossAsEvil g)"
  using assms by blast

lemma a_privation_known_through_a_good_can_be_thought_without_an_independent_positive_account:
  assumes lack: "privation evil" and dependence: "\<forall>g. privation g \<longrightarrow> \<not> independent g"
    and positive: "\<forall>g. knownAlone g \<longrightarrow> independent g" and seen: "conceived evil"
  shows "(conceived evil \<and> \<not> knownAlone evil) \<and> \<not> (\<forall>g. conceived g \<longrightarrow> independent g)"
  using having_a_good_in_the_definition_of_a_privation_excludes_an_independent_positive_account[where evil=evil and isPrivation=privation and hasIndependentAccount=independent and knowableByItself=knownAlone, OF lack dependence positive] seen lack dependence by blast

lemma the_good_presupposed_by_grief_need_not_be_the_object_it_rejects:
  fixes grieves fitting :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and deprives :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes actual: "grieves p injury" and basis: "\<forall>x e. grieves x e \<longrightarrow> (\<exists>g. fitting x g \<and> deprives e g)"
    and aspect: "\<And>g. fitting p g \<Longrightarrow> \<not> grieves p g"
  shows "\<exists>g. fitting p g \<and> deprives injury g \<and> grieves p injury \<and> \<not> grieves p g \<and> injury \<noteq> g"
  using present_evil_as_object_lost_good_as_its_basis[where grievesAt=grieves and suitable=fitting and deprives=deprives and p=p and evil=injury, OF actual basis] aspect by metis

lemma contrary_presentations_of_one_good_can_specify_joy_and_grief:
  fixes target :: "'a \<Rightarrow> ('g \<times> bool)" and opposed :: "('g \<times> bool) \<Rightarrow> ('g \<times> bool) \<Rightarrow> bool"
    and contrary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes absence: "target grief = (g,False)" and possession: "target joy = (g,True)"
    and h_terms: "\<And>x. opposed (x,False) (x,True)" and specifies: "\<forall>x y. opposed (target x) (target y) \<longrightarrow> contrary x y"
  shows "fst (target grief) = fst (target joy) \<and> snd (target grief) \<noteq> snd (target joy) \<and> contrary grief joy"
proof -
  have pair: "contrary grief joy" by (rule pain_and_delight_have_opposed_termini[where terminus=target and opposites=opposed and contrary=contrary and pain=grief and pleasure=joy and good="(g,True)" and evil="(g,False)", OF absence possession h_terms specifies])
  from pair absence possession show ?thesis by simp
qed

lemma a_common_source_of_approach_and_withdrawal_does_not_transmit_its_primary_object_to_every_effect:
  assumes first: "arisesFrom approach source \<and> primary approach = fitting"
    and later: "arisesFrom withdrawal source \<and> primary withdrawal = opposed"
    and aim: "primary source = fitting" and different: "fitting \<noteq> opposed"
  shows "(primary approach = primary source \<and> primary withdrawal \<noteq> primary source) \<and>
    \<not> (\<forall>a. arisesFrom a source \<longrightarrow> primary a = primary source)"
  using assms by auto

lemma an_expected_evil_and_a_present_apparent_evil_can_move_fear_and_sorrow_differently:
  assumes "expected threat \<and> takenAsEvil threat" "present appearance \<and> takenAsEvil appearance" "\<not> realEvil appearance"
    "\<And>g. expected g \<Longrightarrow> takenAsEvil g \<Longrightarrow> feared g" "\<And>g. present g \<Longrightarrow> takenAsEvil g \<Longrightarrow> grieved g"
  shows "(feared threat \<and> grieved appearance) \<and> \<not> (\<forall>g. grieved g \<longrightarrow> realEvil g)"
  using assms by blast

lemma the_formal_object_of_withdrawal_follows_the_presented_evil_even_when_love_tends_first_to_good:
  fixes approaches withdraws arisesFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and primary :: "'a \<Rightarrow> 'g"
  assumes bond: "primary love = good" and opposed: "good ~= evil"
    and movements: "approaches joy love \<and> withdraws grief love"
    and approach: "\<And>a. approaches a love \<Longrightarrow> primary a = good"
    and retreat: "\<And>a. withdraws a love \<Longrightarrow> primary a = evil"
    and fromLove: "\<And>a. approaches a love \<or> withdraws a love \<Longrightarrow> arisesFrom a love"
  shows "(primary grief = evil \<and> primary joy = good) \<and> \<not> (\<forall>a. arisesFrom a love \<longrightarrow> primary a = primary love)"
proof -
  have attained: "arisesFrom joy love \<and> primary joy = good" using fromLove movements approach by blast
  have recoil: "arisesFrom grief love \<and> primary grief = evil" using fromLove movements retreat by blast
  from a_common_source_of_approach_and_withdrawal_does_not_transmit_its_primary_object_to_every_effect[where arisesFrom=arisesFrom and primary=primary and approach=joy and withdrawal=grief and source=love and fitting=good and opposed=evil, OF attained recoil bond opposed] recoil attained show ?thesis by blast
qed


lemma blameless_separation_for_faith_can_still_cost_the_believer_a_good_that_was_loved:
  assumes marriage: "legitimate refusal" and h_cause: "refuses refusal" and departure: "\<forall>u. refuses u \<longrightarrow> blameless u"
    and history: "beforeConversion peace" and advice: "counseled peace" and criterion: "\<forall>u. counseled u \<longrightarrow> legitimate u"
    and affection: "attached refusal" and loss: "\<And>u. attached u \<Longrightarrow> refuses u \<Longrightarrow> grieves u"
  shows "(legitimate refusal \<and> blameless refusal \<and> grieves refusal) \<and> \<not> (\<forall>u. blameless u \<longrightarrow> \<not> grieves u)"
  using the_marriage_called_legitimate_in_augustines_desertion_case_precedes_the_justification_of_separation[where refusal=refusal and peace=peace and legitimate=legitimate and previouslyUnbelieving=beforeConversion and counseled=counseled and refusesForFaith=refuses and blamelessSeparation=blameless, OF marriage h_cause departure history advice criterion] affection loss h_cause by blast


end
