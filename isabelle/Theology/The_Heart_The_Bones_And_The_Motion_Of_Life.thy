theory The_Heart_The_Bones_And_The_Motion_Of_Life
  imports Moral_Sorrow_Effects Moral_Passivity
begin

lemma receiving_a_colours_likeness_and_moving_ones_own_body_have_different_effects:
  fixes receives naturallyMoves altered :: "'s \<Rightarrow> bool"
  assumes "receives medium \<and> \<not> altered medium" "receives soul \<and> naturallyMoves soul"
    "\<And>s. receives s \<Longrightarrow> naturallyMoves s \<Longrightarrow> altered s"
  shows "(\<not> altered medium \<and> altered soul) \<and> \<not> (\<forall>s. receives s \<longrightarrow> \<not> altered s)"
  using assms by blast

lemma sorrow_harms_the_organism_on_the_hypothesis_that_withdrawal_obstructs_its_vital_motion:
  fixes grieves withdraws obstructs affected vitalHarm :: "'e \<Rightarrow> bool"
  assumes grief: "grieves p" and retreat: "\<forall>e. grieves e \<longrightarrow> withdraws e"
    and proportion: "\<forall>e. withdraws e \<longrightarrow> obstructs e" and opposition: "\<forall>e. obstructs e \<longrightarrow> vitalHarm e"
    and bodily: "\<And>e. vitalHarm e \<Longrightarrow> affected e"
  shows "(withdraws p \<and> obstructs p) \<and> (vitalHarm p \<and> affected p)"
proof -
  from sorrow_and_vital_motion_in_aquinas_physiology[where sorrow=grieves and contracts=withdraws and obstructsVital=obstructs and bodilyHarm=vitalHarm and a=p, OF grief retreat proportion opposition] grief retreat proportion bodily show ?thesis by blast
qed

lemma a_shared_organic_condition_does_not_make_every_affection_equally_harmful:
  fixes will sense :: "'f" and organic proper :: "'f \<Rightarrow> bool" and changes :: "'e \<Rightarrow> bool" and harm :: "'e \<Rightarrow> nat"
  assumes mind: "\<not> organic will" and sensitive: "organic sense" and rule: "\<forall>f. proper f \<longrightarrow> organic f"
    and both: "changes joy \<and> changes grief" and comparison: "harm joy < harm grief"
  shows "(organic sense \<and> \<not> proper will) \<and> \<not> (\<forall>x y. changes x \<longrightarrow> changes y \<longrightarrow> harm x = harm y)"
proof -
  have unequal: "harm joy \<noteq> harm grief" using comparison by simp
  from proper_passion_requires_an_organic_change[where organChangeRequired=organic and properPassion=proper and will=will and sensitive=sense, OF mind sensitive rule] both unequal show ?thesis by blast
qed

lemma agreeing_with_the_direction_of_life_is_compatible_with_harm_through_excess:
  fixes outward exceeds impedes helps harms :: "'e \<Rightarrow> bool"
  assumes "outward due \<and> \<not> exceeds due" "outward excessive \<and> exceeds excessive" "impedes inward \<and> \<not> outward inward"
    "\<And>e. outward e \<Longrightarrow> \<not> exceeds e \<Longrightarrow> helps e" "\<And>e. exceeds e \<Longrightarrow> harms e" "\<And>e. impedes e \<Longrightarrow> harms e"
  shows "(helps due \<and> harms excessive \<and> harms inward) \<and> \<not> (\<forall>e. harms e \<longrightarrow> \<not> outward e)"
  using assms by blast

lemma a_ranking_by_present_impression_can_reverse_the_order_of_causal_priority:
  fixes causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and impression harm :: "'e \<Rightarrow> nat"
  assumes cause: "causes despair sorrow" and present: "impression despair < impression sorrow"
    and correspondence: "\<And>a b. impression a < impression b \<Longrightarrow> harm a < harm b"
  shows "(causes despair sorrow \<and> harm despair < harm sorrow) \<and> \<not> (\<forall>a b. causes a b \<longrightarrow> harm b \<le> harm a)"
proof -
  have higher: "harm despair < harm sorrow" using correspondence present by blast
  have opposed: "\<not> harm sorrow \<le> harm despair" using higher by simp
  from higher cause opposed show ?thesis by blast
qed

lemma a_disturbance_can_impair_the_use_of_reason_while_the_subject_remains_alive:
  shows "\<exists>disturbance rationalThreshold vitalThreshold :: nat.
    rationalThreshold \<le> disturbance \<and> disturbance < vitalThreshold \<and> \<not> (\<forall>d. rationalThreshold \<le> d \<longrightarrow> vitalThreshold \<le> d)"
proof -
  have witness: "\<not> (\<forall>d::nat. 1 \<le> d \<longrightarrow> 4 \<le> d)"
  proof
    assume all: "\<forall>d::nat. 1 \<le> d \<longrightarrow> 4 \<le> d"
    from all[rule_format, of 2] show False by simp
  qed
  have bounds: "(1::nat) \<le> 2 \<and> 2 < (4::nat)" by simp
  have result: "(1::nat) \<le> 2 \<and> 2 < (4::nat) \<and> \<not> (\<forall>d::nat. 1 \<le> d \<longrightarrow> 4 \<le> d)" using bounds witness by blast
  show ?thesis by (rule exI[where x=2], rule exI[where x=1], rule exI[where x=4], rule result)
qed

lemma the_grief_mixed_with_another_passion_can_contribute_to_its_bodily_effect:
  fixes angerOrFear lacksDesired includesGrief addedHarm :: "'e \<Rightarrow> bool"
  assumes "angerOrFear episode \<and> lacksDesired episode" "\<And>e. angerOrFear e \<Longrightarrow> lacksDesired e \<Longrightarrow> includesGrief e"
    "\<And>e. includesGrief e \<Longrightarrow> addedHarm e"
  shows "(angerOrFear episode \<and> includesGrief episode \<and> addedHarm episode) \<and> \<not> (\<forall>e. angerOrFear e \<longrightarrow> \<not> includesGrief e)"
  using assms by blast

lemma attested_harm_to_life_does_not_by_itself_rank_grief_above_every_other_passion:
  shows "\<exists>grief lesser greater :: nat. 0 < grief \<and> 0 < lesser \<and> lesser < grief \<and> grief < greater"
  by (rule exI[where x=2], rule exI[where x=1], rule exI[where x=3], simp)

end
