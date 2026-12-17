theory The_Storm_At_Sea_And_The_Senates_Deliberation
  imports Moral_Virtue_Passion Moral_Measured_Passion
begin

lemma an_ordered_movement_can_survive_both_accounts_of_what_virtue_excludes:
  fixes sensitive ordered broad narrow consents :: "'a \<Rightarrow> bool"
  assumes felt: "sensitive emotion" and measure: "ordered emotion" and usage: "\<forall>a. sensitive a \<longrightarrow> broad a"
    and disorder: "\<forall>a. narrow a \<longrightarrow> \<not> ordered a" and without_assent: "\<not> consents emotion"
  shows "(broad emotion \<and> \<not> narrow emotion \<and> \<not> consents emotion) \<and> \<not> (\<forall>a. broad a \<longrightarrow> narrow a)"
proof -
  have pair: "broad emotion \<and> \<not> narrow emotion" by (rule two_senses_of_passion[where sensitive=sensitive and regulated=ordered and peripatetic=broad and stoic=narrow and p=emotion, OF felt measure usage disorder])
  show ?thesis using pair without_assent by auto
qed

lemma the_wise_passengers_pallor_cannot_settle_whether_he_approved_the_appearance:
  fixes wise startled accepts :: "'p \<Rightarrow> bool"
  assumes sage: "wise philosopher" and common: "startled philosopher \<and> startled frightened"
    and withheld: "\<not> accepts philosopher" and endorsed: "accepts frightened"
  shows "(wise philosopher \<and> startled philosopher \<and> \<not> accepts philosopher) \<and> philosopher \<noteq> frightened \<and> \<not> (\<forall>p. startled p \<longrightarrow> accepts p)"
  using assms by auto

lemma the_exclusion_of_sickness_does_not_require_the_absence_of_all_affection:
  fixes sensitive ordered disease :: "'a \<Rightarrow> bool"
  assumes present: "sensitive movement" and right: "ordered movement" and healthy: "\<forall>a. ordered a \<longrightarrow> \<not> disease a"
  shows "(\<exists>a. sensitive a \<and> \<not> disease a) \<and> \<not> (\<forall>a. sensitive a \<longrightarrow> disease a)"
proof -
  have witness: "\<exists>a. sensitive a \<and> \<not> disease a" by (rule ordered_sensitive_movement_remains_a_passion[where sensitive=sensitive and ordered=ordered and disordered=disease and movement=movement, OF present right healthy])
  show ?thesis using witness by blast
qed

lemma a_dialectical_example_of_impassibility_does_not_establish_its_unqualified_endorsement:
  "(True \<and> \<not> (False = True)) \<and> (True \<and> (True = True)) \<and> \<not> (\<forall>c::bool. True \<longrightarrow> c = True)"
  by (auto simp: all_bool_eq)

lemma an_antecedent_motion_without_consent_differs_from_interference_and_a_commanded_motion_can_help:
  fixes before assented commanded hinders helps :: "'a \<Rightarrow> bool"
  assumes begins: "before start \<and> \<not> assented start" and prevails: "before sway \<and> assented sway"
    and acts: "commanded courage" and blocks: "\<forall>a. before a \<longrightarrow> assented a \<longrightarrow> hinders a"
    and executes: "\<forall>a. commanded a \<longrightarrow> helps a"
  shows "(before start \<and> \<not> (before start \<and> assented start)) \<and> hinders sway \<and> helps courage \<and> \<not> (\<forall>a. before a \<longrightarrow> assented a)"
  using assms by auto

end
