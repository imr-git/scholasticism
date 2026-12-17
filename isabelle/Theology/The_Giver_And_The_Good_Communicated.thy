theory The_Giver_And_The_Good_Communicated
  imports The_Psalm_Of_Remembrance_And_Hope_Deferred
begin

lemma a_giver_can_enjoy_the_friends_good_as_an_effect_while_the_friend_owns_the_gift:
  fixes gives :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool" and friend :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and esteems enjoys owns :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes love: "friend giver recipient" and gave: "gives giver recipient gift"
    and union: "\<forall>p q g. friend p q \<longrightarrow> gives p q g \<longrightarrow> esteems p g"
    and response: "\<forall>p g. esteems p g \<longrightarrow> enjoys p g"
    and transfer: "\<And>p q g. gives p q g \<Longrightarrow> owns q g \<and> \<not> owns p g"
  shows "enjoys giver gift \<and> owns recipient gift \<and> \<not> owns giver gift"
proof
  show "enjoys giver gift"
    by (rule beneficence_toward_a_friend_can_delight[OF love gave union response])
  show "owns recipient gift \<and> \<not> owns giver gift" by (rule transfer[OF gave])
qed

lemma hoped_for_recompense_can_gladden_the_giver_before_any_return_is_received:
  assumes source: "hopesFromGod g \<or> hopesFromPeople g"
    and expectation: "\<And>g. hopesFromGod g \<or> hopesFromPeople g \<Longrightarrow> hopes g"
    and delay: "waits g" and absent: "\<not> received g"
    and prospect: "\<And>g. hopes g \<Longrightarrow> glad g" and burden: "\<And>g. waits g \<Longrightarrow> \<not> received g \<Longrightarrow> grieves g"
  shows "glad g \<and> grieves g \<and> \<not> received g"
proof -
  have expected: "hopes g" by (rule expectation[OF source])
  have joined: "glad g \<and> grieves g \<and> \<not> received g \<and> \<not> (\<forall>x. grieves x \<longrightarrow> \<not> glad x)"
    by (rule hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person[where goodExpected=hopes and g=g and waiting=waits and held=received and glad=glad and grieves=grieves, OF expected delay absent prospect burden])
  then show ?thesis by blast
qed

lemma a_generous_disposition_or_a_beloved_motive_can_explain_giving_even_when_no_reward_is_expected:
  assumes "expressesPower a \<or> habitual a \<or> forBeloved a" "\<not> seeksReward a"
    "\<And>b. expressesPower b \<Longrightarrow> enjoys b" "\<And>b. habitual b \<Longrightarrow> enjoys b" "\<And>b. forBeloved b \<Longrightarrow> enjoys b"
  shows "(enjoys a \<and> \<not> seeksReward a) \<and> \<not> (\<forall>b. enjoys b \<longrightarrow> seeksReward b)"
  using assms by blast

lemma giving_away_a_positive_quantity_need_not_reduce_ones_goods_below_a_due_reserve:
  "\<exists>stock reserve moderate excessive::nat.
    (0 < moderate \<and> moderate < excessive \<and> excessive \<le> stock) \<and>
    (stock - moderate < stock \<and> reserve \<le> stock - moderate) \<and> stock - excessive < reserve \<and>
    \<not> (\<forall>g. 0 < g \<longrightarrow> g \<le> stock \<longrightarrow> stock - g < reserve)"
proof (rule exI[of _ 10], rule exI[of _ 5], rule exI[of _ 3], rule exI[of _ 8])
  have witness: "\<not> (\<forall>g::nat. 0 < g \<longrightarrow> g \<le> 10 \<longrightarrow> 10 - g < 5)"
  proof
    assume all: "\<forall>g::nat. 0 < g \<longrightarrow> g \<le> 10 \<longrightarrow> 10 - g < 5"
    from all[rule_format, of 3] show False by simp
  qed
  from witness show "(0 < (3::nat) \<and> (3::nat) < 8 \<and> (8::nat) \<le> 10) \<and>
    (10 - 3 < (10::nat) \<and> 5 \<le> (10::nat) - 3) \<and> (10::nat) - 8 < 5 \<and>
    \<not> (\<forall>g::nat. 0 < g \<longrightarrow> g \<le> 10 \<longrightarrow> 10 - g < 5)" by simp
qed

lemma the_correctors_estimate_of_wisdom_and_the_benefit_to_the_pupil_are_separable:
  "\<exists>(corrects::bool \<Rightarrow> bool) estimates helps delights.
    (\<forall>a. corrects a \<longrightarrow> (estimates a \<or> helps a) \<longrightarrow> delights a) \<and>
    (corrects False \<and> estimates False \<and> \<not> helps False \<and> delights False) \<and>
    (corrects True \<and> \<not> estimates True \<and> helps True \<and> delights True)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ id], rule exI[of _ "\<lambda>_. True"]) simp

lemma victory_and_apparent_redress_explain_distinct_pleasures_without_establishing_joy_in_harm_as_such:
  assumes "expectsVictory contest" "seesRedress retaliation" "\<And>a. expectsVictory a \<Longrightarrow> perceivesGood a"
    "\<And>a. seesRedress a \<Longrightarrow> perceivesGood a" "\<And>a. perceivesGood a \<Longrightarrow> enjoys a"
  shows "enjoys contest \<and> enjoys retaliation \<and> (\<exists>(appearsGood::bool \<Rightarrow> bool) pleasure enjoysHarm.
    (\<forall>a. appearsGood a \<longrightarrow> pleasure a) \<and> pleasure True \<and> \<not> enjoysHarm True)"
proof (intro conjI)
  show "enjoys contest" "enjoys retaliation" using assms by blast+
  show "\<exists>(appearsGood::bool \<Rightarrow> bool) pleasure enjoysHarm.
    (\<forall>a. appearsGood a \<longrightarrow> pleasure a) \<and> pleasure True \<and> \<not> enjoysHarm True"
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp
qed

end
