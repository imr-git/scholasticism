theory The_Maximum_The_Mean_And_The_Scope_Of_A_Vow
  imports Moral_Virtue_Mean Vows_And_Promise
begin

lemma conformity_with_the_rule_of_reason_excludes_both_ways_of_missing_the_measure:
  fixes fits above below :: "'a \<Rightarrow> bool"
  assumes "\<not> fits act \<Longrightarrow> above act \<or> below act" "above act \<Longrightarrow> \<not> fits act" "below act \<Longrightarrow> \<not> fits act"
  shows "fits act \<longleftrightarrow> \<not> above act \<and> \<not> below act" using assms by blast

lemma the_greatest_expenditure_can_itself_equal_the_due_amount:
  fixes outlay due ceiling :: nat
  assumes "outlay = ceiling" "due = ceiling"
  shows "outlay = ceiling \<and> \<not> outlay < due \<and> \<not> due < outlay"
proof -
  have same: "outlay = due" using assms by simp
  have neither: "\<not> outlay < due \<and> \<not> due < outlay" by (rule agreement_with_measure[THEN iffD1, OF same])
  from assms(1) neither show ?thesis by simp
qed

lemma the_same_great_expenditure_can_be_due_in_one_case_and_excessive_in_another:
  fixes great small firstDue secondDue :: nat
  assumes ordered: "small < great" and first: "firstDue = great" and second: "secondDue = small"
  shows "(\<not> great < firstDue \<and> \<not> firstDue < great) \<and> secondDue < great \<and> small < firstDue"
proof -
  have neither: "\<not> great < firstDue \<and> \<not> firstDue < great" by (rule agreement_with_measure[THEN iffD1, OF first[symmetric]])
  have other: "secondDue < great \<and> small < firstDue" using ordered first second by simp
  from neither other show ?thesis by blast
qed

lemma two_total_gifts_can_differ_in_conformity_because_of_their_ends:
  fixes givesAll rightEnd rightManner :: "'a \<Rightarrow> bool"
  assumes "givesAll faithful" "givesAll vain" "rightEnd faithful" "rightManner faithful" "\<not> rightEnd vain"
  shows "(givesAll faithful \<and> rightEnd faithful \<and> rightManner faithful) \<and> givesAll vain \<and>
    \<not> (\<forall>x. givesAll x \<longrightarrow> rightEnd x \<and> rightManner x)" using assms by blast

lemma a_broken_vow_exhibits_deficiency_under_an_obligation_already_undertaken:
  fixes vowed due kept :: "'a \<Rightarrow> bool"
  assumes promise: "vowed act" and binds: "\<forall>x. vowed x \<longrightarrow> due x" and omitted: "\<not> kept act"
  shows "due act \<and> \<not> (\<forall>x. due x \<longrightarrow> kept x)"
proof -
  have duty: "due act" using binds[rule_format, OF promise] .
  have failed: "\<not> (\<forall>x. due x \<longrightarrow> kept x)"
  proof
    assume faithful: "\<forall>x. due x \<longrightarrow> kept x"
    have "kept act" by (rule fidelity_requires_fulfillment_of_a_vow_made_to_god[where vowedToGod=vowed and dueInFidelity=due and kept=kept and commitment=act, OF promise binds faithful])
    with omitted show False by contradiction
  qed
  from duty failed show ?thesis by simp
qed

end
