theory What_Makes_Danger_Seem_Surmountable
  imports Moral_Daring The_Anchor_And_The_Estimate_Of_Strength The_Limits_Of_Vulnerability
begin

lemma equal_readiness_at_sea_can_arise_from_expertise_or_from_overlooking_weakness:
  fixes trained aided expects interested hopes ready capable :: "'p \<Rightarrow> bool"
  assumes practice: "trained sailor" and skill: "capable sailor" and untried: "\<not> trained novice"
    and weak: "\<not> capable novice" and aim: "interested novice"
    and knowledge: "\<forall>p. trained p \<longrightarrow> expects p" and assistance: "\<forall>p. aided p \<longrightarrow> expects p"
    and mistaken: "\<forall>p. \<not> trained p \<longrightarrow> expects p" and desire: "\<forall>p. expects p \<longrightarrow> hopes p"
    and attempt: "\<forall>p. hopes p \<longrightarrow> ready p"
  shows "(ready sailor \<and> capable sailor) \<and> (ready novice \<and> \<not> capable novice) \<and>
    sailor \<noteq> novice \<and> \<not> (\<forall>p. ready p \<longrightarrow> capable p)"
proof -
  have resource: "trained sailor \<or> aided sailor" using practice by blast
  have expert: "ready sailor" by (rule resources_support_daring_by_expectation[OF resource knowledge assistance desire attempt])
  have move: "\<forall>p. interested p \<longrightarrow> expects p \<longrightarrow> hopes p" using desire by blast
  have ignorant: "(expects novice \<and> hopes novice \<and> \<not> capable novice) \<and> \<not> (\<forall>p. hopes p \<longrightarrow> capable p)"
    using the_inexperienced_persons_firm_estimate_can_coexist_with_actual_weakness[where inexperienced="\<lambda>p. \<not> trained p" and y=novice and interested=interested and hasPower=capable and expects=expects and hopes=hopes] untried aim weak mistaken move by blast
  show ?thesis using expert ignorant skill weak attempt by blast
qed

lemma removal_of_the_danger_and_failure_to_notice_it_can_coincide_in_their_effect_on_fear:
  shows "\<exists>threat seen fears :: bool \<Rightarrow> bool.
    (\<not> threat False \<and> \<not> fears False) \<and> (threat True \<and> \<not> seen True \<and> \<not> fears True) \<and>
    (\<forall>p. fears p \<longrightarrow> seen p) \<and> \<not> (\<forall>p. \<not> fears p \<longrightarrow> \<not> threat p)"
  apply (rule exI[of _ "\<lambda>p :: bool. p"])
  apply (rule exI[of _ "\<lambda>p :: bool. False"])
  apply (rule exI[of _ "\<lambda>p :: bool. False"])
  by auto

lemma the_associated_defect_alone_does_not_explain_the_two_routes_from_wine_to_daring:
  fixes defect dilates magnifies disposed :: "'c \<Rightarrow> bool"
  assumes "defect wine \<and> defect bare" "dilates wine" "magnifies wine"
    "\<forall>c. dilates c \<longrightarrow> disposed c" "\<forall>c. magnifies c \<longrightarrow> disposed c" "\<not> disposed bare"
  shows "(dilates wine \<and> magnifies wine \<and> disposed wine) \<and>
    (defect bare \<and> \<not> dilates bare \<and> \<not> magnifies bare) \<and> \<not> (\<forall>c. defect c \<longrightarrow> disposed c)"
  using assms by blast

lemma the_room_analogy_compares_extent_while_holding_the_supply_fixed:
  shows "\<exists>supply small large minimum :: nat. 0 < small \<and> small < large \<and> 0 < minimum \<and>
    minimum * small \<le> supply \<and> \<not> minimum * large \<le> supply"
  by (rule exI[of _ 6], rule exI[of _ 2], rule exI[of _ 4], rule exI[of _ 2], simp)

lemma confidence_about_help_for_the_wronged_leaves_open_the_outcome_of_the_affair:
  fixes opposed protected confident afraid wins :: "'e \<Rightarrow> bool"
  assumes danger: "opposed e" and aid: "protected e" and trust: "\<forall>e. protected e \<longrightarrow> confident e"
    and steadfast: "\<forall>e. confident e \<longrightarrow> \<not> afraid e" and setback: "\<not> wins e"
  shows "(opposed e \<and> confident e \<and> \<not> afraid e) \<and> \<not> (\<forall>e. confident e \<longrightarrow> wins e)"
proof -
  note psalm = the_psalmists_confidence_in_protection_can_coexist_with_a_continuing_external_danger[where danger=e and opposed=opposed and protected=protected and confident=confident and afraid=afraid, OF danger aid trust steadfast]
  show ?thesis using psalm setback by blast
qed

lemma the_wounded_animals_response_does_not_require_the_wronged_persons_belief_about_divine_aid:
  shows "\<exists>injured expectsHelp stirred advances :: bool \<Rightarrow> bool. (\<forall>p::bool. injured p) \<and>
    (expectsHelp True \<and> advances True) \<and> (stirred False \<and> advances False \<and> \<not> expectsHelp False) \<and>
    \<not> (\<forall>p. advances p \<longrightarrow> expectsHelp p)"
  apply (rule exI[of _ "\<lambda>p :: bool. True"])
  apply (rule exI[of _ "\<lambda>p :: bool. p"])
  apply (rule exI[of _ "\<lambda>p :: bool. \<not>p"])
  apply (rule exI[of _ "\<lambda>p :: bool. True"])
  by auto

end
