theory The_Eye_The_Citizen_And_Two_Measures_Of_Temperance
  imports Moral_Virtue_Origins Moral_Habit_Distinctions
begin

lemma two_temperances_can_govern_the_same_food_while_the_rule_of_the_proper_act_distinguishes_their_species:
  fixes food :: "'h \<Rightarrow> 'f" and ruleOf :: "'h \<Rightarrow> 'r" and kind :: "'h \<Rightarrow> 's"
  assumes same: "food acquired = food infused" and d: "ruleOf acquired \<noteq> ruleOf infused"
    and measure: "\<forall>x y. kind x = kind y \<longrightarrow> ruleOf x = ruleOf y"
  shows "(food acquired = food infused \<and> kind acquired \<noteq> kind infused) \<and> \<not> (\<forall>x y. food x = food y \<longrightarrow> kind x = kind y)"
proof -
  have split: "kind acquired \<noteq> kind infused"
    by (rule different_rules_specify_two_temperances[where ruleOf=ruleOf and kind=kind and acquired=acquired and infused=infused, OF d measure])
  have counter: "\<not> (\<forall>x y. food x = food y \<longrightarrow> kind x = kind y)"
  proof
    assume universal: "\<forall>x y. food x = food y \<longrightarrow> kind x = kind y"
    have "kind acquired = kind infused" using universal[rule_format, of acquired infused] same by simp
    with split show False by contradiction
  qed
  from same split counter show ?thesis by simp
qed

lemma two_good_dispositions_ordered_to_formally_different_standards_can_belong_to_different_species:
  fixes kind :: "'h \<Rightarrow> 's" and mark :: "'s \<Rightarrow> 'r" and standard :: "'h \<Rightarrow> 'r"
  assumes measure: "\<forall>h. standard h = mark (kind h)" and d: "standard first \<noteq> standard second"
  shows "kind first \<noteq> kind second \<and> first \<noteq> second"
proof -
  have split: "kind first \<noteq> kind second"
    by (rule formal_object_distinguishes_habits[where species=kind and characteristic=mark and object=standard and h=first and k=second, OF measure d])
  show ?thesis using split by auto
qed

lemma an_eye_restored_to_sight_can_share_its_species_with_a_naturally_formed_eye_despite_different_production:
  fixes act :: "'e \<Rightarrow> 'f" and species :: "'e \<Rightarrow> 'k" and maker :: "'e \<Rightarrow> 'c"
  assumes "act restored = act ordinary" "\<forall>x y. act x = act y \<longrightarrow> species x = species y" "maker restored \<noteq> maker ordinary"
  shows "(species restored = species ordinary \<and> maker restored \<noteq> maker ordinary) \<and>
    \<not> (\<forall>x y. maker x \<noteq> maker y \<longrightarrow> species x \<noteq> species y)"
proof -
  have equal: "species restored = species ordinary" using assms(2)[rule_format, of restored ordinary] assms(1) by simp
  have counter: "\<not> (\<forall>x y. maker x \<noteq> maker y \<longrightarrow> species x \<noteq> species y)"
  proof
    assume universal: "\<forall>x y. maker x \<noteq> maker y \<longrightarrow> species x \<noteq> species y"
    have "species restored \<noteq> species ordinary" using universal[rule_format, of restored ordinary] assms(3) by simp
    with equal show False by contradiction
  qed
  from equal assms(3) counter show ?thesis by simp
qed

lemma a_difference_named_in_a_specific_definition_differs_from_a_bare_difference_of_efficient_cause:
  fixes kind :: "'h \<Rightarrow> 's" and inDefinition :: "'h \<Rightarrow> bool"
  assumes "inDefinition gift" "\<not> inDefinition acquired" "\<forall>x y. kind x = kind y \<longrightarrow> (inDefinition x \<longleftrightarrow> inDefinition y)"
  shows "kind gift \<noteq> kind acquired \<and> \<not> (\<forall>x. inDefinition x)" using assms by blast

lemma a_miraculously_given_acquired_type_and_an_infused_virtue_can_answer_to_different_rules:
  fixes ruleOf :: "'h \<Rightarrow> 'r" and kind :: "'h \<Rightarrow> 's"
  assumes st: "kind given = kind trained" and diff: "ruleOf trained \<noteq> ruleOf infused"
    and measure: "\<forall>x y. kind x = kind y \<longrightarrow> ruleOf x = ruleOf y"
  shows "kind given = kind trained \<and> kind given \<noteq> kind infused \<and> ruleOf given \<noteq> ruleOf infused"
proof -
  have split: "kind trained \<noteq> kind infused"
    by (rule different_rules_specify_two_temperances[where ruleOf=ruleOf and kind=kind and acquired=trained and infused=infused, OF diff measure])
  have "ruleOf given = ruleOf trained" using measure[rule_format, of given trained] st by simp
  with st diff split show ?thesis by simp
qed

end
