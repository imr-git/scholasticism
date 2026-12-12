theory Lombard_Granted_Power_And_Resistance_Arguments
  imports Lombard_Counting_Faults_And_Final_Impenitence_Arguments
begin

lemma the_fallen_angels_inability_rules_out_self_restoration_on_the_comparison:
  fixes human angel :: "'nature"
    and selfRestores providedGood recovers :: "'nature \<Rightarrow> bool"
  assumes comparison: "selfRestores human \<longrightarrow> selfRestores angel"
    and fallenAngel: "\<not> selfRestores angel"
    and sources: "\<forall>n. recovers n \<longrightarrow> selfRestores n \<or> providedGood n"
  shows "\<not> selfRestores human \<and> (recovers human \<longrightarrow> providedGood human)"
  using assms by metis

lemma a_granted_capacity_to_harm_can_be_exercised_from_the_agents_own_malice:
  fixes wrongdoer :: "'person"
    and hasPower grant intendsHarm ownMalice givenMalice :: "'person \<Rightarrow> bool"
  assumes power: "hasPower wrongdoer"
    and universal: "\<forall>p. hasPower p \<longrightarrow> grant p"
    and will: "intendsHarm wrongdoer"
    and source: "\<forall>p. intendsHarm p \<longrightarrow> ownMalice p"
    and distinction: "\<forall>p. ownMalice p \<longrightarrow> \<not> givenMalice p"
  shows "(grant wrongdoer \<and> ownMalice wrongdoer) \<and> \<not> (\<forall>p. grant p \<longrightarrow> givenMalice p)"
  using assms by metis

lemma a_prince_may_be_obeyed_in_tribute_and_resisted_in_a_conflicting_command:
  fixes tax evil :: "'command"
    and ordered authorized divineBan owed resisted :: "'command \<Rightarrow> bool"
  assumes prince: "ordered tax \<and> ordered evil"
    and tribute: "authorized tax \<and> \<not> divineBan tax"
    and offense: "divineBan evil"
    and lawful: "\<forall>x. ordered x \<longrightarrow> authorized x \<longrightarrow> \<not> divineBan x \<longrightarrow> owed x"
    and higher: "\<forall>x. ordered x \<longrightarrow> divineBan x \<longrightarrow> resisted x"
    and conflict: "\<forall>x. resisted x \<longrightarrow> \<not> owed x"
  shows "owed tax \<and> resisted evil \<and> \<not> (\<forall>x. ordered x \<longrightarrow> owed x)"
  using assms by metis

end
