theory The_Praise_Of_Another_And_The_Joy_Of_John
  imports Moral_Delight_Causes
begin

lemma anothers_act_can_be_connected_by_effect_appraisal_or_affection:
  assumes "benefits act \<or> informs act \<or> shares act" "\<And>a. benefits a \<Longrightarrow> enjoyed a"
    "\<And>a. informs a \<Longrightarrow> enjoyed a" "\<And>a. shares a \<Longrightarrow> enjoyed a"
  shows "enjoyed act \<and> (\<exists>(benefit::bool \<Rightarrow> bool) shared pleasure.
    (\<forall>a. benefit a \<longrightarrow> pleasure a) \<and> benefit False \<and> pleasure False \<and> \<not> shared False)"
proof (intro conjI)
  show "enjoyed act" using assms by blast
  show "\<exists>(benefit::bool \<Rightarrow> bool) shared pleasure.
    (\<forall>a. benefit a \<longrightarrow> pleasure a) \<and> benefit False \<and> pleasure False \<and> \<not> shared False"
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq ex_bool_eq)
qed

lemma the_greater_credit_given_to_a_witness_can_increase_the_pleasure_of_praise:
  fixes weight pleasure :: "'p \<Rightarrow> nat"
    and praises :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes says: "praises wise hearer" and trusted: "credible wise"
    and witness: "\<forall>x y. credible x \<longrightarrow> praises x y \<longrightarrow> estimates y"
    and response: "\<forall>x. estimates x \<longrightarrow> delights x" and higher: "weight other < weight wise"
    and degrees: "\<And>x y. weight x < weight y \<Longrightarrow> pleasure x < pleasure y"
  shows "delights hearer \<and> pleasure other < pleasure wise"
proof
  show "delights hearer" by (rule praise_can_give_pleasure_through_appraisal[OF says trusted witness response])
  show "pleasure other < pleasure wise" by (rule degrees[OF higher])
qed

lemma delight_at_apparent_praise_is_compatible_with_a_false_estimate:
  "\<exists>(praised::bool \<Rightarrow> bool) believes actuallyGood enjoys.
    (\<forall>h. praised h \<longrightarrow> believes h \<longrightarrow> enjoys h) \<and>
    (praised False \<and> believes False \<and> enjoys False \<and> \<not> actuallyGood False) \<and>
    (praised True \<and> believes True \<and> actuallyGood True) \<and> \<not> (\<forall>h. enjoys h \<longrightarrow> actuallyGood h)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq ex_bool_eq)

lemma the_children_found_walking_in_truth_supply_a_witness_without_a_universal_claim:
  assumes "\<exists>p. child p \<and> walks p \<and> welcomes p"
  shows "(\<exists>p. child p \<and> welcomes p) \<and> (\<exists>(isChild::bool \<Rightarrow> bool) upright glad.
    (\<exists>p. isChild p \<and> upright p \<and> glad p) \<and> \<not> (\<forall>p. isChild p \<longrightarrow> upright p) \<and> \<not> (\<forall>p. isChild p \<longrightarrow> glad p))"
proof
  show "\<exists>p. child p \<and> welcomes p" using assms by blast
  show "\<exists>(isChild::bool \<Rightarrow> bool) upright glad. (\<exists>p. isChild p \<and> upright p \<and> glad p) \<and>
    \<not> (\<forall>p. isChild p \<longrightarrow> upright p) \<and> \<not> (\<forall>p. isChild p \<longrightarrow> glad p)"
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)
qed

lemma friendship_can_make_a_good_action_ones_own_in_affection_while_its_habit_remains_anothers:
  "\<exists>(hasHabit::bool \<Rightarrow> bool) acts (esteems::bool \<Rightarrow> bool \<Rightarrow> bool) enjoys.
    (\<forall>p. acts p \<longrightarrow> hasHabit p) \<and> acts True \<and> \<not> hasHabit False \<and>
    (esteems False True \<and> enjoys False True) \<and> \<not> (\<forall>p q. enjoys p q \<longrightarrow> hasHabit p)"
  by (rule exI[of _ id], rule exI[of _ id], rule exI[of _ "\<lambda>_ q. q"], rule exI[of _ "\<lambda>_ q. q"]) auto

lemma taking_pleasure_in_a_neighbors_wrong_as_wrong_excludes_charity_in_that_response:
  assumes "wrong act" "welcomesFromHatred act" "\<And>a. wrong a \<Longrightarrow> welcomesFromHatred a \<Longrightarrow> welcomesWrong a"
    "\<And>a. charitable a \<Longrightarrow> \<not> welcomesWrong a"
  shows "welcomesWrong act \<and> \<not> charitable act"
  using assms by blast

end
