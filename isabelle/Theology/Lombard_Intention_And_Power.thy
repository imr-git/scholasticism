theory Lombard_Intention_And_Power
  imports Lombard_Original_And_Actual_Sin
begin

lemma distinct_proximate_ends_can_share_one_ultimate_end:
  fixes first second :: "'act"
    and proximate :: "'act \<Rightarrow> 'end"
    and ultimate :: "'end \<Rightarrow> 'end"
    and beatitude :: "'end"
  assumes different: "proximate first \<noteq> proximate second"
    and firstEnd: "ultimate (proximate first) = beatitude"
    and secondEnd: "ultimate (proximate second) = beatitude"
  shows "proximate first \<noteq> proximate second \<and> ultimate (proximate first) = ultimate (proximate second)"
  using assms by metis

lemma natural_will_can_exist_without_an_elicited_act:
  fixes child :: "'person"
    and hasFaculty elicitsAct :: "'person \<Rightarrow> bool"
  assumes nature: "hasFaculty child"
    and beforeExercise: "\<not> elicitsAct child"
  shows "\<not> (\<forall>p. hasFaculty p \<longrightarrow> elicitsAct p)"
  using assms by metis

lemma a_proposed_good_end_does_not_permit_every_act:
  fixes exampleAct :: "'act"
    and forbiddenByObject apparentGoodEnd permitted :: "'act \<Rightarrow> bool"
  assumes object: "forbiddenByObject exampleAct"
    and endProposed: "apparentGoodEnd exampleAct"
    and limit: "\<forall>a. forbiddenByObject a \<longrightarrow> \<not> permitted a"
  shows "\<not> (\<forall>a. apparentGoodEnd a \<longrightarrow> permitted a)"
  using assms by metis

lemma benefiting_the_neighbor_can_differ_from_merit:
  fixes relief :: "'act"
    and useful directedByFaith meritsLife :: "'act \<Rightarrow> bool"
  assumes benefit: "useful relief"
    and naturalPity: "\<not> directedByFaith relief"
    and condition: "\<forall>a. meritsLife a \<longrightarrow> directedByFaith a"
  shows "\<exists>a. useful a \<and> \<not> meritsLife a"
  using assms by metis

lemma liability_can_outlast_the_commission_of_a_sin:
  fixes later :: "'time"
    and performing liable :: "'time \<Rightarrow> bool"
  assumes completed: "\<not> performing later"
    and answerable: "liable later"
  shows "\<not> (\<forall>t. liable t \<longrightarrow> performing t)"
  using assms by metis

lemma root_of_a_kind_does_not_distribute_to_every_instance:
  fixes first second :: "'act"
    and kindOf :: "'act \<Rightarrow> 'kind"
    and proud :: "'act \<Rightarrow> bool"
  assumes kind: "kindOf first = kindOf second"
    and witness: "proud first"
    and otherMotive: "\<not> proud second"
  shows "(\<exists>a. kindOf a = kindOf second \<and> proud a) \<and> \<not> (\<forall>a. kindOf a = kindOf second \<longrightarrow> proud a)"
  using assms by metis

lemma repentance_excludes_final_impenitence:
  fixes penitent :: "'person"
    and wasObstinate repentsBeforeDeath finallyImpenitent :: "'person \<Rightarrow> bool"
  assumes earlier: "wasObstinate penitent"
    and turns: "repentsBeforeDeath penitent"
    and finality: "\<forall>p. finallyImpenitent p \<longrightarrow> \<not> repentsBeforeDeath p"
  shows "\<not> (\<forall>p. wasObstinate p \<longrightarrow> finallyImpenitent p)"
  using assms by metis

lemma entrusted_authority_does_not_make_every_order_binding:
  fixes order :: "'command"
    and issuedByAuthority contradictsHigher binding :: "'command \<Rightarrow> bool"
  assumes entrusted: "issuedByAuthority order"
    and conflict: "contradictsHigher order"
    and priority: "\<forall>c. contradictsHigher c \<longrightarrow> \<not> binding c"
  shows "(\<exists>c. issuedByAuthority c \<and> \<not> binding c) \<and> \<not> (\<forall>c. issuedByAuthority c \<longrightarrow> binding c)"
  using assms by metis

end
