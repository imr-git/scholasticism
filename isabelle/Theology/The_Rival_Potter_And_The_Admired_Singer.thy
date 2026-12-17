theory The_Rival_Potter_And_The_Admired_Singer
  imports Moral_Love_Causes
begin

lemma the_rival_potters_can_have_a_ground_of_goodwill_and_a_distinct_ground_of_quarrel:
  fixes has :: "'p \<Rightarrow> 'f \<Rightarrow> bool" and united disposed obstructs resents :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes potters: "has one craft \<and> has other craft"
    and likeness: "\<forall>p q f. has p f \<longrightarrow> has q f \<longrightarrow> united p q"
    and kinship: "\<forall>p q. united p q \<longrightarrow> disposed p q"
    and loss: "obstructs other one" and response: "\<And>p q. obstructs q p \<Longrightarrow> resents p q"
  shows "(disposed one other \<and> resents one other) \<and> \<not> (\<forall>p q. disposed p q \<longrightarrow> \<not> resents p q)"
proof -
  have affinity: "disposed one other" by (rule common_form_disposes_to_benevolence
    [where has=has and united=united and disposedToGoodwill=disposed and p=one and q=other and f=craft,
     OF potters likeness kinship])
  from affinity response[OF loss] show ?thesis by blast
qed

lemma lacking_health_is_compatible_with_a_real_capacity_directed_toward_health:
  fixes has capable inclined :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<not> has patient health" "capable patient health" "\<And>p g. capable p g \<Longrightarrow> inclined p g"
  shows "(\<not> has patient health \<and> inclined patient health) \<and> \<not> (\<forall>p g. inclined p g \<longrightarrow> has p g)"
  using assms by blast

lemma admiration_of_anothers_achievement_can_rest_on_proportion_between_distinct_arts:
  fixes proper :: "'p \<Rightarrow> 'a" and excels :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "proper singer = singing \<and> proper writer = writing" "excels singer singing \<and> excels writer writing"
    "singing \<noteq> writing"
  shows "(excels singer (proper singer) \<and> excels writer (proper writer)) \<and>
    (proper singer \<noteq> proper writer \<and> singer \<noteq> writer)"
  using assms by auto

lemma either_benefit_expected_or_rational_affinity_can_ground_esteem_before_habituation:
  fixes hopesForAid recognizes possesses esteems :: "'p \<Rightarrow> bool"
  assumes "hopesForAid seeker \<or> recognizes seeker" "\<not> possesses seeker"
    "\<And>p. hopesForAid p \<Longrightarrow> esteems p" "\<And>p. recognizes p \<Longrightarrow> esteems p"
  shows "(esteems seeker \<and> \<not> possesses seeker) \<and> \<not> (\<forall>p. esteems p \<longrightarrow> possesses p)"
  using assms by blast

datatype local_potter = ElderPotter | RivalPotter | ApprenticePotter

lemma one_shared_trade_can_include_both_a_rival_and_a_noncompeting_apprentice:
  defines "hasTrade \<equiv> \<lambda>p :: local_potter. True"
    and "competes \<equiv> \<lambda>a b. a = ElderPotter \<and> b = RivalPotter"
  shows "(\<exists>a b. a \<noteq> b \<and> hasTrade a \<and> hasTrade b \<and> competes a b) \<and>
    (\<exists>a b. a \<noteq> b \<and> hasTrade a \<and> hasTrade b \<and> \<not> competes a b)"
proof -
  have first: "ElderPotter \<noteq> RivalPotter \<and> hasTrade ElderPotter \<and> hasTrade RivalPotter \<and> competes ElderPotter RivalPotter"
    by (simp add: hasTrade_def competes_def)
  have second: "ElderPotter \<noteq> ApprenticePotter \<and> hasTrade ElderPotter \<and> hasTrade ApprenticePotter \<and> \<not> competes ElderPotter ApprenticePotter"
    by (simp add: hasTrade_def competes_def)
  from first second show ?thesis by blast
qed

end
