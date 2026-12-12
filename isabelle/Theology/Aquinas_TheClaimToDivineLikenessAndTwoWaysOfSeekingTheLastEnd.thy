theory Aquinas_TheClaimToDivineLikenessAndTwoWaysOfSeekingTheLastEnd
  imports Aquinas_InstigatingAnActAndDesiringItsObject Analogical_Likeness
begin

lemma the_impossibility_of_a_finite_subject_equalling_the_infinite_excludes_a_choice_of_equality_when_choice_requires_an_apprehensible_possible_object:
  fixes actual :: "'kind"
    and admissible finite infinite equalAt :: "'kind \<Rightarrow> bool"
    and choosesEquality :: "bool"
  assumes "admissible actual"
    "\<forall> w. admissible w \<longrightarrow> finite w"
    "\<forall> w. finite w \<longrightarrow> \<not> infinite w"
    "\<forall> w. equalAt w \<longrightarrow> infinite w"
    "choosesEquality \<longrightarrow> (\<exists> w. admissible w \<and> equalAt w)"
  shows "\<not> equalAt actual \<and> \<not> choosesEquality"
  using assms by blast

lemma a_natural_end_of_likeness_excludes_fault_in_every_way_of_pursuing_it_only_if_the_end_alone_makes_each_pursuit_orderly:
  fixes likeness :: "'kind"
    and naturalEnd :: "'kind \<Rightarrow> bool"
    and seeks right :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "naturalEnd likeness"
    "\<forall> k a. naturalEnd k \<longrightarrow> seeks a k \<longrightarrow> right a k"
  shows "\<forall> a. seeks a likeness \<longrightarrow> right a likeness"
  using assms by blast

lemma superior_discernment_excludes_choosing_impossible_equality_when_the_choice_must_come_with_a_judgment_of_possibility:
  fixes angel human :: "'person"
    and equality :: "'kind"
    and chooses considersPossible :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and impossible :: "'kind \<Rightarrow> bool"
  assumes "impossible equality"
    "\<forall> k. impossible k \<longrightarrow> \<not> considersPossible human k"
    "\<forall> k. impossible k \<longrightarrow> \<not> considersPossible human k \<longrightarrow> \<not> considersPossible angel k"
    "\<forall> p k. chooses p k \<longrightarrow> considersPossible p k"
  shows "\<not> chooses human equality \<and> \<not> chooses angel equality"
  using assms by blast

lemma isaiahs_taunt_can_be_applied_to_the_rebel_angel_without_identifying_the_kings_nature_with_the_angels_or_proving_equality_with_god:
  fixes king spirit god :: "'person"
    and claimsAscent claimsLikeness :: "'person \<Rightarrow> bool"
    and equalNature :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "claimsAscent king \<and> claimsLikeness king"
    "\<forall> p. claimsAscent p \<longrightarrow> claimsLikeness p \<longrightarrow> claimsLikeness spirit"
    "\<not> equalNature spirit god"
  shows "(claimsLikeness spirit \<and> \<not> equalNature spirit god) \<and> \<not> (\<forall> p. claimsLikeness p \<longrightarrow> equalNature p god)"
  using assms by blast

lemma ambrosiasters_rebel_can_seek_the_divine_title_while_both_his_claim_to_power_and_his_actual_nature_fall_short_of_divine_equality:
  fixes rebel :: "'person"
    and demandsTitle claimsRule hasRight equalNature :: "'person \<Rightarrow> bool"
  assumes "demandsTitle rebel"
    "claimsRule rebel \<and> \<not> hasRight rebel"
    "\<forall> p. equalNature p \<longrightarrow> hasRight p"
  shows "(demandsTitle rebel \<and> claimsRule rebel \<and> \<not> equalNature rebel) \<and> \<not> (\<forall> p. demandsTitle p \<longrightarrow> equalNature p)"
  using assms by blast

lemma the_likeness_of_a_created_effect_to_god_can_be_real_while_its_nature_is_never_equal_to_the_nature_it_imitates:
  fixes angel god highest :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and peer imitates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and choosesEquality :: "'person \<Rightarrow> bool"
  assumes "creature angel"
    "\<not> peer highest god"
    "\<forall> p. creature p \<longrightarrow> peer p god \<longrightarrow> peer highest god"
    "\<forall> p. creature p \<longrightarrow> imitates p god"
    "\<forall> p. choosesEquality p \<longrightarrow> peer p god"
  shows "(imitates angel god \<and> \<not> peer angel god) \<and> \<not> choosesEquality angel"
  proof -
    have r: "\<And>x. creature x \<Longrightarrow> peer x god \<Longrightarrow> peer highest god" using assms(3) by blast
    have e: "\<And>x. creature x \<Longrightarrow> imitates x god" using assms(4) by blast
    have h: "\<forall>x. creature x \<longrightarrow> \<not> peer x god \<and> imitates x god" using denying_peer_likeness_to_the_highest_creatures_leaves_causal_imitation_open[where high=highest and g=god and peer=peer and creature=creature and imitates=imitates, OF assms(2) r e] .
    show ?thesis using h assms(1,5) by blast
  qed

lemma an_increase_in_an_accident_of_one_subject_preserves_the_subject_in_a_way_a_change_to_another_nature_does_not:
  fixes growth replacement :: "'kind"
    and preservesSelf changeOfNature naturallyWilled :: "'kind \<Rightarrow> bool"
  assumes "preservesSelf growth"
    "changeOfNature replacement"
    "\<forall> k. changeOfNature k \<longrightarrow> \<not> preservesSelf k"
    "\<forall> k. naturallyWilled k \<longrightarrow> preservesSelf k"
  shows "growth \<noteq> replacement \<and> \<not> naturallyWilled replacement \<and> \<not> (\<forall> k. changeOfNature k \<longrightarrow> preservesSelf k)"
  using assms by metis

lemma receiving_justice_from_god_and_claiming_the_same_justice_by_ones_own_power_give_different_verdicts_for_one_desired_likeness:
  fixes receiving claiming creating :: "'kind"
    and pursuesJustice trustsGiver selfSufficient properToGod suitable :: "'kind \<Rightarrow> bool"
  assumes "pursuesJustice receiving \<and> pursuesJustice claiming"
    "trustsGiver receiving \<and> selfSufficient claiming"
    "properToGod creating"
    "\<forall> k. pursuesJustice k \<longrightarrow> trustsGiver k \<longrightarrow> suitable k"
    "\<forall> k. selfSufficient k \<longrightarrow> \<not> suitable k"
    "\<forall> k. properToGod k \<longrightarrow> \<not> suitable k"
  shows "(suitable receiving \<and> \<not> suitable claiming) \<and> \<not> suitable creating \<and> \<not> (\<forall> k. pursuesJustice k \<longrightarrow> suitable k)"
  using assms by blast

lemma treating_a_natural_good_as_the_last_end_and_claiming_a_graced_end_by_nature_converge_on_self_sufficiency:
  fixes angel :: "'person"
    and substitutesEnd claimsByNature selfSufficiency claimsDominion existsAsCreature depends :: "'person \<Rightarrow> bool"
  assumes "substitutesEnd angel \<or> claimsByNature angel"
    "\<forall> p. substitutesEnd p \<longrightarrow> selfSufficiency p"
    "\<forall> p. claimsByNature p \<longrightarrow> selfSufficiency p"
    "\<forall> p. selfSufficiency p \<longrightarrow> claimsDominion p"
    "existsAsCreature angel"
    "\<forall> p. existsAsCreature p \<longrightarrow> depends p"
  shows "(selfSufficiency angel \<and> claimsDominion angel) \<and> depends angel"
  proof -
    have h: "selfSufficiency angel" using two_readings_of_the_aspiration_to_be_like_god[where a=angel and treatsNatureAsEnd=substitutesEnd and claimsGloryByNature=claimsByNature and seeksSelfSufficiency=selfSufficiency, OF assms(1,2,3)] .
    show ?thesis using h assms(4,5,6) by blast
  qed

lemma anselms_two_outcomes_distinguish_receiving_a_good_after_perseverance_from_seizing_it_before_it_is_due:
  fixes faithful rebel :: "'person"
    and further :: "'kind"
    and perseveres seizes :: "'person \<Rightarrow> bool"
    and receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and losesOriginal :: "'person \<Rightarrow> bool"
  assumes "perseveres faithful \<and> seizes rebel"
    "\<forall> p. perseveres p \<longrightarrow> receives p further"
    "\<forall> p. seizes p \<longrightarrow> \<not> receives p further"
    "\<forall> p. seizes p \<longrightarrow> losesOriginal p"
  shows "(receives faithful further \<and> \<not> receives rebel further) \<and> losesOriginal rebel \<and> faithful \<noteq> rebel"
  using assms by metis

end
