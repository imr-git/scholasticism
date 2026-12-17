theory Aquinas_Augustines_Order_Of_Spirit_Soul_And_Body
  imports Order_Of_Assumption Lombard_Assumption_And_Complete_Humanity_Arguments
begin

lemma augustines_two_mediations_can_hold_in_one_soul_whose_intellectual_and_sensory_operations_differ:
  fixes flesh :: "'body"
    and bearer :: "human_power \<Rightarrow> 'soul"
    and takesSoulThrough :: "human_power \<Rightarrow> 'soul \<Rightarrow> bool"
    and takesBodyThrough :: "'soul \<Rightarrow> 'body \<Rightarrow> bool"
  assumes oneSoul: "bearer Intellect = bearer Sense"
    and spirit: "takesSoulThrough Intellect (bearer Intellect)"
    and soul: "takesBodyThrough (bearer Sense) flesh"
  shows "(\<exists>s. takesSoulThrough Intellect s \<and> takesBodyThrough s flesh) \<and>
    (\<exists>reaches. reaches Intellect \<and> \<not> reaches Sense \<and>
      \<not> (\<forall>x y. bearer x = bearer y \<longrightarrow> (reaches x \<longleftrightarrow> reaches y))) \<and>
      \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> bearer x \<noteq> bearer y)"
proof -
  obtain reaches where knowing: "reaches Intellect" and sensing: "\<not> reaches Sense"
    using a_single_soul_has_distinguishable_powers by blast
  note powers = the_spirit_and_the_lower_soul_can_differ_in_their_operations_while_belonging_to_one_and_the_same_soul[where higher=Intellect and lower=Sense and bearer=bearer and reachesByIntellect=reaches, OF oneSoul knowing sensing]
  show ?thesis using powers knowing sensing oneSoul spirit soul by metis
qed

end
