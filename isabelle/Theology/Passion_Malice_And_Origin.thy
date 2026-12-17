theory Passion_Malice_And_Origin
  imports Moral_Original_Transmission Moral_Weakness Moral_Malice
begin

lemma the_three_desires_named_by_john_follow_a_division_of_disordered_sensitive_appetite:
  fixes sensitive disordered naturalGood imaginedGood arduousGood flesh eyes pride :: "'desire \<Rightarrow> bool"
  assumes objects: "(\<forall> x. sensitive x \<longrightarrow> disordered x \<longrightarrow> naturalGood x \<or> imaginedGood x \<or> arduousGood x)"
    and firstKind: "(\<forall> x. disordered x \<longrightarrow> naturalGood x \<longrightarrow> flesh x)"
    and secondKind: "(\<forall> x. disordered x \<longrightarrow> imaginedGood x \<longrightarrow> eyes x)"
    and thirdKind: "(\<forall> x. disordered x \<longrightarrow> arduousGood x \<longrightarrow> pride x)"
  shows "(\<forall> x. sensitive x \<longrightarrow> disordered x \<longrightarrow> flesh x \<or> eyes x \<or> pride x)"
proof (intro allI impI)
  fix x assume s: "sensitive x" and d: "disordered x"
  have kinds: "(disordered x \<and> naturalGood x) \<or> (disordered x \<and> imaginedGood x) \<or> (disordered x \<and> arduousGood x)" using objects s d by blast
  show "flesh x \<or> eyes x \<or> pride x"
    apply (rule the_threefold_division_follows_the_good_sought[where a=x and bodily="\<lambda>y. disordered y \<and> naturalGood y" and imagined="\<lambda>y. disordered y \<and> imaginedGood y" and arduous="\<lambda>y. disordered y \<and> arduousGood y" and flesh=flesh and eyes=eyes and pride=pride])
    using kinds firstKind secondKind thirdKind by blast+
qed

lemma the_loss_in_an_act_of_malice_can_be_known_while_the_temporal_gain_is_preferred:
  fixes a :: "'act"
    and acceptsLoss knowsLoss choosesLoss malice unaware :: "'act \<Rightarrow> bool"
  assumes preference: "acceptsLoss a"
    and awareness: "knowsLoss a"
    and election: "(\<forall> x. acceptsLoss x \<longrightarrow> knowsLoss x \<longrightarrow> choosesLoss x)"
    and willRule: "(\<forall> x. choosesLoss x \<longrightarrow> malice x)"
    and opposition: "(\<forall> x. knowsLoss x \<longrightarrow> \<not> unaware x)"
  shows "malice a \<and> knowsLoss a \<and> \<not> ((\<forall> x. malice x \<longrightarrow> unaware x))"
proof -
  have h: "malice a" by (rule a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain[where a=a and acceptsLoss=acceptsLoss and knowsLoss=knowsLoss and choosesLoss=choosesLoss and deliberateMalice=malice, OF preference awareness election willRule])
  then show ?thesis using awareness opposition by blast
qed

lemma a_recipient_can_share_the_inherited_disorder_without_receiving_an_external_suggestion:
  fixes child :: "'person"
    and nature :: "'nature"
    and receives :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and deprived :: "'nature \<Rightarrow> bool"
    and inherits counselled :: "'person \<Rightarrow> bool"
  assumes generation: "receives child nature"
    and fall: "deprived nature"
    and propagation: "(\<forall> x n. receives x n \<longrightarrow> deprived n \<longrightarrow> inherits x)"
    and noCounsel: "\<not> counselled child"
  shows "inherits child \<and> \<not> ((\<forall> p. inherits p \<longrightarrow> counselled p))"
proof -
  have h: "inherits child" by (rule the_disorder_of_shared_nature_reaches_its_recipients[where p=child and humanNature=nature and receives=receives and deprived=deprived and inheritsDefect=inherits, OF generation fall propagation])
  with noCounsel show ?thesis by blast
qed

end
