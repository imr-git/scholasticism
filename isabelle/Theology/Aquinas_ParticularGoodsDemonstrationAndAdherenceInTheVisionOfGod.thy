theory Aquinas_ParticularGoodsDemonstrationAndAdherenceInTheVisionOfGod
  imports Aquinas_TheKindsOfNecessityAndTheNaturalDesireForHappiness The_Exterior_Deed_As_Object_As_Effect_And_As_Fruit Lombard_Avoidability_And_Original_Virtue_Arguments
begin

lemma willing_only_under_an_aspect_of_good_does_not_compel_the_selection_of_every_particular_thing_that_appears_good:
  fixes selected forgone :: "'kind"
    and appearsGood wills :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. wills k \<longrightarrow> appearsGood k"
    "wills selected"
    "appearsGood forgone \<and> \<not> wills forgone"
  shows "(appearsGood selected \<and> appearsGood forgone \<and> selected \<noteq> forgone) \<and> \<not> (\<forall> k. appearsGood k \<longrightarrow> wills k)"
  using assms by metis

lemma a_mover_which_prompts_an_act_on_one_occasion_need_not_necessitate_it_on_every_occasion:
  fixes first second :: "'person"
    and advantage :: "'kind"
    and presentTo selected :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presentTo first advantage \<and> selected first advantage"
    "presentTo second advantage \<and> \<not> selected second advantage"
  shows "(\<exists> p. presentTo p advantage \<and> selected p advantage) \<and> \<not> (\<forall> p. presentTo p advantage \<longrightarrow> selected p advantage)"
  using assms by blast

lemma augustines_claim_that_appearances_move_every_living_soul_leaves_the_rational_power_of_withholding_assent_intact:
  fixes animal human :: "'person"
    and appearance :: "'kind"
    and affected assents :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and canJudge :: "'person \<Rightarrow> bool"
  assumes "affected animal appearance \<and> affected human appearance"
    "canJudge human \<and> \<not> canJudge animal"
    "\<not> assents human appearance"
  shows "(affected human appearance \<and> canJudge human \<and> \<not> assents human appearance) \<and> \<not> (\<forall> x k. affected x k \<longrightarrow> assents x k) \<and> human \<noteq> animal"
  using assms by metis

lemma the_wills_role_in_both_sinning_and_living_rightly_leaves_room_for_the_requisite_assistance_in_its_good_use:
  fixes just sinner :: "'person"
    and livesRightly willsRightly aided sins :: "'person \<Rightarrow> bool"
  assumes "livesRightly just"
    "\<forall> p. livesRightly p \<longrightarrow> willsRightly p"
    "\<forall> p. livesRightly p \<longrightarrow> aided p"
    "sins sinner \<and> \<not> willsRightly sinner"
  shows "(willsRightly just \<and> aided just) \<and> (sins sinner \<and> just \<noteq> sinner) \<and> \<not> (\<exists> p. livesRightly p \<and> \<not> aided p)"
  proof -
  note h = augustines_claim_about_living_rightly_allows_the_need_of_grace_in_the_will[where agent=just and livesRightly=livesRightly and willsRightly=willsRightly and aided=aided, OF assms(1-3)]
  show ?thesis using h assms by metis
qed

lemma the_two_courses_transmitted_by_lombard_exclude_any_uniform_moral_outcome_of_willing_as_such:
  fixes wrong good :: "'kind"
    and possible sins upright voluntary freed helped :: "'kind \<Rightarrow> bool"
  assumes "sins wrong \<and> upright good"
    "\<forall> x. sins x \<longrightarrow> \<not> upright x"
    "\<forall> x. sins x \<or> upright x \<longrightarrow> voluntary x"
    "possible good"
    "\<forall> x. upright x \<longrightarrow> freed x"
    "\<forall> x. upright x \<longrightarrow> helped x"
  shows "(voluntary wrong \<and> voluntary good \<and> wrong \<noteq> good) \<and> (freed good \<and> helped good) \<and> \<not> (\<forall> x. voluntary x \<longrightarrow> upright x) \<and> \<not> (\<forall> x. voluntary x \<longrightarrow> sins x)"
  proof -
  note h = the_will_by_which_one_can_sin_or_live_rightly_needs_liberation_and_help_to_live_rightly[where wrong=wrong and good=good and possible=possible and sins=sins and upright=upright and voluntary=voluntary and freed=freed and helped=helped, OF assms]
  show ?thesis using h assms(1,2) by blast
qed

lemma a_contingent_proposition_can_be_denied_with_the_first_principles_standing_but_a_demonstrated_conclusion_cannot:
  fixes witnessCase :: "'kind"
    and principles contingent conclusion :: "'kind \<Rightarrow> bool"
  assumes "principles witnessCase \<and> \<not> contingent witnessCase"
    "\<forall> w. principles w \<longrightarrow> conclusion w"
  shows "(conclusion witnessCase \<and> \<not> contingent witnessCase) \<and> (\<forall> w. \<not> conclusion w \<longrightarrow> \<not> principles w) \<and> \<not> (\<forall> w. principles w \<longrightarrow> contingent w)"
  using assms by blast

lemma the_objective_connection_of_a_demonstrable_truth_with_its_principles_can_precede_a_persons_assent_to_it:
  fixes before after :: "'kind"
    and acceptsPrinciples knowsConnection assents :: "'kind \<Rightarrow> bool"
  assumes "acceptsPrinciples before \<and> acceptsPrinciples after"
    "\<not> assents before"
    "knowsConnection after"
    "\<forall> t. acceptsPrinciples t \<longrightarrow> knowsConnection t \<longrightarrow> assents t"
  shows "(\<not> knowsConnection before \<and> assents after) \<and> before \<noteq> after \<and> \<not> (\<forall> t. acceptsPrinciples t \<longrightarrow> assents t)"
  using assms by metis

lemma the_possibility_of_happiness_without_a_given_particular_good_excludes_that_goods_necessity_for_happiness:
  fixes witnessCase :: "'person"
    and gift :: "'kind"
    and happy :: "'person \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and required :: "'kind \<Rightarrow> bool"
  assumes "happy witnessCase \<and> \<not> possesses witnessCase gift"
    "\<forall> g. required g \<longrightarrow> (\<forall> p. happy p \<longrightarrow> possesses p g)"
  shows "(happy witnessCase \<and> \<not> possesses witnessCase gift) \<and> \<not> required gift"
  proof -
  have other: "\<exists>p. happy p \<and> \<not> possesses p gift" using assms(1) by blast
  note h = an_optional_good_lacks_the_necessity_of_beatitude[where gift=gift and happy=happy and possesses=possesses and necessaryForHappiness=required, OF other assms(2)]
  show ?thesis using h assms by blast
qed

lemma a_wayfarers_ability_to_turn_away_does_not_supply_an_alternative_for_one_who_sees_the_divine_essence:
  fixes wayfarer blessed :: "'person"
    and possibility :: "'kind"
    and sees :: "'person \<Rightarrow> bool"
    and willsHappy knowsUnique adheres :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p w. willsHappy p w"
    "sees blessed"
    "\<forall> p w. sees p \<longrightarrow> knowsUnique p w"
    "\<forall> p w. willsHappy p w \<longrightarrow> knowsUnique p w \<longrightarrow> adheres p w"
    "\<not> adheres wayfarer possibility"
  shows "(\<forall> w. adheres blessed w) \<and> \<not> sees wayfarer \<and> wayfarer \<noteq> blessed"
  using assms by metis

lemma a_will_restricted_to_good_as_its_formal_object_still_admits_different_particular_choices:
  fixes first second :: "'person"
    and good :: "'kind \<Rightarrow> bool"
    and chooses :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p. good (chooses p)"
    "chooses first \<noteq> chooses second"
  shows "(good (chooses first) \<and> good (chooses second)) \<and> \<not> (\<forall> p q. chooses p = chooses q)"
  using assms by blast

lemma an_available_good_which_fails_to_supply_one_sought_perfection_does_not_exhaust_the_wills_range:
  fixes particular unmet :: "'kind"
    and sought sufficient necessitates :: "'kind \<Rightarrow> bool"
    and supplies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sought unmet"
    "\<not> supplies particular unmet"
    "\<forall> g. sufficient g \<longrightarrow> (\<forall> x. sought x \<longrightarrow> supplies g x)"
    "\<forall> g. necessitates g \<longrightarrow> sufficient g"
  shows "\<not> sufficient particular \<and> \<not> necessitates particular"
  using assms by blast

lemma comparing_two_presented_goods_can_reverse_the_preference_fixed_by_the_first_appearance_alone:
  fixes first second :: "'kind"
    and immediate considered :: "'kind \<Rightarrow> nat"
  assumes "immediate second < immediate first"
    "considered first < considered second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y. immediate x < immediate y \<longrightarrow> considered x < considered y)"
  proof -
  have d: "first \<noteq> second" using assms(1) by auto
  have n: "\<not> considered second < considered first" using assms(2) by auto
  show ?thesis using d n assms(1) by blast
qed

end
