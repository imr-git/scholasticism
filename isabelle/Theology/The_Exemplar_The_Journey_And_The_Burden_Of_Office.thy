theory The_Exemplar_The_Journey_And_The_Burden_Of_Office
  imports Moral_Cardinal_Virtues Justice_As_Virtue
begin

lemma exemplar_predication_and_human_transactions_are_distinct_in_the_attribution_of_justice:
  fixes justByExemplar transacts followsRule :: "'s \<Rightarrow> bool"
  assumes pattern: "justByExemplar model" and order: "\<forall>x. justByExemplar x \<longrightarrow> followsRule x" and aboveExchange: "\<not> transacts model"
  shows "(justByExemplar model \<and> followsRule model \<and> \<not> transacts model) \<and> \<not> (\<forall>x. followsRule x \<longrightarrow> transacts x)" using assms by blast

lemma having_one_exemplar_leaves_approach_and_attained_likeness_as_distinct_grades:
  fixes approaching attained imitates :: "'s \<Rightarrow> bool" and model :: "'s \<Rightarrow> 'e"
  assumes journey: "approaching traveler" and incomplete: "\<forall>x. approaching x \<longrightarrow> \<not> attained x" and rest: "attained blessed"
    and imitation: "\<forall>x. attained x \<longrightarrow> imitates x" and same: "model traveler = model blessed"
  shows "(model traveler = model blessed \<and> traveler \<noteq> blessed) \<and> (imitates blessed \<and> \<not> attained traveler)"
proof -
  have grades: "traveler \<noteq> blessed \<and> imitates blessed" by (rule purification_and_attainment_name_different_stages[where approaching=approaching and attained=attained and imitates=imitates and traveler=traveler and blessed=blessed, OF journey incomplete rest imitation])
  show ?thesis using grades same incomplete journey by blast
qed

datatype grade_of_virtue = GCivic | GPurifying | GPurified | GExemplar
datatype affective_treatment = TModerate | TRemove | TForget | TInapplicable
fun affective_comparison :: "grade_of_virtue \<Rightarrow> affective_treatment" where
  "affective_comparison GCivic = TModerate" | "affective_comparison GPurifying = TRemove"
| "affective_comparison GPurified = TForget" | "affective_comparison GExemplar = TInapplicable"

lemma the_four_modes_of_speaking_about_passion_do_not_assign_a_civic_affection_to_the_exemplar:
  "(affective_comparison GCivic = TModerate \<and> affective_comparison GPurifying = TRemove \<and>
    affective_comparison GPurified = TForget \<and> affective_comparison GExemplar = TInapplicable) \<and> \<not> (\<forall>g. affective_comparison g = affective_comparison GCivic)"
proof -
  have witness: "affective_comparison GExemplar \<noteq> affective_comparison GCivic" by simp
  show ?thesis using witness by (metis affective_comparison.simps)
qed

lemma absence_of_disordered_movement_does_not_entail_absence_of_every_ordered_affection:
  fixes affect disordered due :: "'a \<Rightarrow> bool"
  assumes present: "affect joy \<and> due joy" and peace: "\<forall>a. \<not> disordered a"
  shows "(\<forall>a. \<not> disordered a) \<and> (\<exists>a. affect a \<and> due a \<and> \<not> disordered a) \<and> \<not> (\<forall>a. \<not> affect a)" using assms by blast

lemma freedom_for_contemplation_and_a_duty_of_service_depend_on_whether_the_burden_is_imposed:
  fixes necessary justified requiredService :: "'s \<Rightarrow> bool"
  assumes freeToLeave: "\<not> necessary scholar" and charge: "necessary officer" and leisure: "\<forall>x. \<not> necessary x \<longrightarrow> justified x"
    and duty: "\<forall>x. necessary x \<longrightarrow> requiredService x" and limit: "\<forall>x. requiredService x \<longrightarrow> \<not> justified x"
  shows "(justified scholar \<and> requiredService officer \<and> \<not> justified officer) \<and> \<not> (\<forall>x. justified x) \<and> \<not> (\<forall>x. requiredService x)" using assms by blast

lemma civic_action_includes_private_dealings_and_actions_of_other_virtues_directed_to_the_common_good:
  fixes proper :: "'a \<Rightarrow> 'v \<Rightarrow> bool" and common legal household civic :: "'a \<Rightarrow> bool"
  assumes special: "proper publicAct v" and publicEnd: "common publicAct" and command: "\<forall>a. common a \<longrightarrow> legal a"
    and domestic: "household familyAct \<and> \<not> common familyAct" and counts: "\<forall>a. household a \<longrightarrow> civic a"
  shows "(proper publicAct v \<and> legal publicAct) \<and> (civic familyAct \<and> \<not> common familyAct) \<and> \<not> (\<forall>a. civic a \<longrightarrow> common a)"
proof -
  have street: "proper publicAct v \<and> legal publicAct" by (rule legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good[where properTo=proper and servesCommonGood=common and legalJustice=legal and act=publicAct and virtue=v, OF special publicEnd command])
  show ?thesis using street domestic counts by blast
qed

end
