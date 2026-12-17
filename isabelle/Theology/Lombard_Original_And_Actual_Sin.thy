theory Lombard_Original_And_Actual_Sin
  imports Lombard_Fall_And_Grace
begin

lemma infant_case_excludes_transmission_by_imitation_alone:
  fixes infant :: "'human"
    and inherits imitates actsPersonally :: "'human \<Rightarrow> bool"
  assumes originalDisorder: "inherits infant"
    and noAct: "\<not> actsPersonally infant"
    and imitation: "\<forall>p. imitates p \<longrightarrow> actsPersonally p"
  shows "(\<exists>p. inherits p \<and> \<not> imitates p) \<and> \<not> (\<forall>p. inherits p \<longrightarrow> imitates p)"
  using assms by metis

lemma bodily_condition_is_not_itself_a_culpable_subject:
  fixes flesh :: "'subject"
    and causalCondition rational guilty :: "'subject \<Rightarrow> bool"
  assumes corruption: "causalCondition flesh"
    and beforeAnimation: "\<not> rational flesh"
    and seat: "\<forall>x. guilty x \<longrightarrow> rational x"
  shows "\<exists>x. causalCondition x \<and> \<not> guilty x"
  using assms by metis

lemma postbaptismal_inclination_can_remain_without_liability:
  fixes baptizedPerson :: "'person"
    and inclined remitted liable :: "'person \<Rightarrow> bool"
  assumes remaining: "inclined baptizedPerson"
    and baptism: "remitted baptizedPerson"
    and release: "\<forall>p. remitted p \<longrightarrow> \<not> liable p"
  shows "\<not> (\<forall>p. inclined p \<longrightarrow> liable p)"
  using assms by metis

lemma visited_parental_fault_requires_the_childs_own_imitation:
  fixes child :: "'person"
    and hatesGod visitedForImitation parentSinned :: "'person \<Rightarrow> bool"
  assumes ancestry: "parentSinned child"
    and innocence: "\<not> hatesGod child"
    and qualification: "\<forall>p. visitedForImitation p \<longrightarrow> hatesGod p"
  shows "parentSinned child \<and> \<not> visitedForImitation child"
  using assms by metis

lemma corruption_requires_a_good_of_the_subject:
  fixes corrupt :: "'subject \<Rightarrow> bool"
    and naturallyDue lost :: "'subject \<Rightarrow> 'good \<Rightarrow> bool"
  assumes privation: "\<forall>s. corrupt s \<longrightarrow> (\<exists>g. naturallyDue s g \<and> lost s g)"
  shows "\<forall>s. (\<forall>g. \<not> naturallyDue s g) \<longrightarrow> \<not> corrupt s"
  using assms by metis

lemma existing_act_can_lack_its_due_order:
  fixes wrong :: "'act"
    and performed conforms rightlyOrdered :: "'act \<Rightarrow> bool"
  assumes deed: "performed wrong"
    and breach: "\<not> conforms wrong"
    and rule: "\<forall>a. rightlyOrdered a \<longrightarrow> conforms a"
  shows "\<exists>a. performed a \<and> \<not> rightlyOrdered a"
  using assms by metis

lemma first_sin_cannot_punish_an_earlier_sin:
  fixes first :: "'act"
    and sin penaltyForSin :: "'act \<Rightarrow> bool"
    and earlier :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes initial: "\<forall>a. sin a \<longrightarrow> \<not> earlier a first"
    and antecedent: "\<forall>a. penaltyForSin a \<longrightarrow> (\<exists>b. sin b \<and> earlier b a)"
  shows "\<not> penaltyForSin first"
  using assms by metis

lemma authorship_of_being_does_not_transfer_to_moral_defect:
  fixes act :: "'deed"
    and givesBeing authorsDisorder :: "'deed \<Rightarrow> bool"
  assumes positiveAct: "givesBeing act"
    and defect: "\<not> authorsDisorder act"
  shows "\<not> (\<forall>d. givesBeing d \<longrightarrow> authorsDisorder d)"
  using assms by metis

end
