theory Obedience_And_Command
  imports Honor_And_Service
begin

lemma a_command_from_authority_has_a_claim_within_its_order:
  fixes dulyAuthorized directsUnderAuthority owedCompliance :: "'a \<Rightarrow> bool"
    and command :: "'a"
  assumes "dulyAuthorized command"
    "\<forall> a. dulyAuthorized a \<longrightarrow> directsUnderAuthority a"
    "\<forall> a. directsUnderAuthority a \<longrightarrow> owedCompliance a"
  shows "owedCompliance command"
  using assms by blast

lemma obedience_can_respond_to_a_tacit_but_known_command:
  fixes knownWill measuresObedience verballyStated :: "'a \<Rightarrow> bool"
    and tacit :: "'a"
  assumes "knownWill tacit"
    "\<forall> a. knownWill a \<longrightarrow> measuresObedience a"
    "\<not> verballyStated tacit"
  shows "\<exists> a. measuresObedience a \<and> \<not> verballyStated a"
  using assms by blast

lemma the_end_of_adherence_to_god_orders_renunciation_of_created_goods:
  fixes orderedFor higherAsEnd :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and surrender adherence :: "'a"
  assumes "orderedFor surrender adherence"
    "\<forall> a c. orderedFor a c \<longrightarrow> higherAsEnd c a"
  shows "higherAsEnd adherence surrender"
  using assms by blast

lemma universal_divine_motion_of_wills_grounds_a_universal_debt_in_the_article:
  fixes hasWill movedByFirstPrinciple owesDivineObedience :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasWill p \<longrightarrow> movedByFirstPrinciple p"
    "\<forall> p. movedByFirstPrinciple p \<longrightarrow> owesDivineObedience p"
  shows "\<forall> p. hasWill p \<longrightarrow> owesDivineObedience p"
  using assms by blast

lemma a_human_command_can_fail_through_scope_or_a_higher_command:
  fixes binding withinScope contraryToHigher :: "'a \<Rightarrow> bool"
    and command :: "'a"
  assumes "\<forall> a. binding a \<longrightarrow> withinScope a"
    "\<forall> a. binding a \<longrightarrow> \<not> contraryToHigher a"
    "\<not> withinScope command \<or> contraryToHigher command"
  shows "\<not> binding command"
  using assms by blast

lemma christian_faith_preserves_a_duly_constituted_civil_debt:
  fixes faithful preservesJustice civilDebtValid :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "faithful believer"
    "\<forall> p. faithful p \<longrightarrow> preservesJustice p"
    "\<forall> p. preservesJustice p \<longrightarrow> civilDebtValid p"
  shows "civilDebtValid believer"
  using assms by blast

end
