theory The_Four_Principal_Passions
  imports Moral_Passion_Order
begin

lemma replacing_hope_by_desire_can_preserve_the_future_good_heading:
  defines "futureGood \<equiv> \<lambda>p. p = Hope \<or> p = Desire"
  shows "futureGood (principal Good Future) \<and> futureGood Desire \<and> principal Good Future \<noteq> Desire \<and>
    \<not> (\<forall>p q. futureGood p \<longrightarrow> futureGood q \<longrightarrow> p = q)"
  by (auto simp add: futureGood_def)

lemma the_four_headings_distinguish_repose_from_completion_within_appetitive_movement:
  shows "(\<exists>v t. principal v t = p) = ((p = Joy \<or> p = Sorrow) \<or> (p = Hope \<or> p = Fear))"
  using principal_four[of p] by blast

lemma the_causal_links_of_daring_and_fear_do_not_determine_the_list_of_principal_passions:
  assumes "follows Daring Hope" "follows Fear Despair"
  shows "(follows Daring Hope \<and> \<not> (\<exists>v t. principal v t = Daring)) \<and>
    (follows Fear Despair \<and> \<not> (\<exists>v t. principal v t = Despair)) \<and>
    (\<exists>v t. principal v t = Hope) \<and> (\<exists>v t. principal v t = Fear)"
proof -
  have noDaring: "\<not> (\<exists>v t. principal v t = Daring)" by (subst principal_four, simp)
  have noDespair: "\<not> (\<exists>v t. principal v t = Despair)" by (subst principal_four, simp)
  have hope: "\<exists>v t. principal v t = Hope" by (rule exI[of _ Good], rule exI[of _ Future], simp)
  have fear: "\<exists>v t. principal v t = Fear" by (rule exI[of _ Evil], rule exI[of _ Future], simp)
  from assms noDaring noDespair hope fear show ?thesis by blast
qed

lemma an_indirect_direction_and_a_response_dependent_on_it_do_not_supply_a_new_principal_kind:
  assumes "indirect Daring" "indirect Despair" "secondaryToIndirect Anger"
    "\<forall>p. principalKind p \<longrightarrow> \<not> indirect p" "\<forall>p. principalKind p \<longrightarrow> \<not> secondaryToIndirect p"
  shows "\<not> principalKind Daring \<and> \<not> principalKind Despair \<and> \<not> principalKind Anger"
  using assms by blast

end
