theory The_Good_One_Might_Lose
  imports Moral_Fear_Objects Moral_Hope Objects_And_Directions_Of_Fear_Disputed
begin

lemma approaching_an_evil_or_withdrawing_from_a_good_can_leave_the_proper_object_rule_intact:
  fixes pursuesAsGood avoidsAsEvil approaches withdraws good evil :: "'o \<Rightarrow> bool"
  assumes "(\<forall>x. pursuesAsGood x \<longrightarrow> good x) \<and> (\<forall>x. avoidsAsEvil x \<longrightarrow> evil x)"
    "approaches danger \<and> \<not> good danger" "withdraws prize \<and> \<not> evil prize"
  shows "(approaches danger \<and> \<not> pursuesAsGood danger) \<and> (withdraws prize \<and> \<not> avoidsAsEvil prize) \<and> \<not> (\<forall>x. withdraws x \<longrightarrow> avoidsAsEvil x)"
  using assms by blast

lemma fear_for_the_two_goods_in_augustines_question_does_not_require_present_possession_of_both:
  fixes fears :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and loves possesses hopes endangered :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and deprives :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes own: "possesses p held" and expect: "hopes p sought \<and> \<not> possesses p sought"
    and dear: "loves p held \<and> loves p sought" and threats: "fears p loss \<and> fears p failure"
    and removes: "deprives loss held" and frustrates: "deprives failure sought"
    and exposure: "\<forall>x e g. fears x e \<longrightarrow> deprives e g \<longrightarrow> endangered x g"
  shows "(possesses p held \<and> endangered p held) \<and> (hopes p sought \<and> endangered p sought) \<and> held \<noteq> sought \<and> \<not> (\<forall>g. endangered p g \<longrightarrow> possesses p g)"
proof -
  have one: "loves p held \<and> endangered p held"
    by (rule fear_of_losing_a_loved_good[where fears=fears and loves=loves and deprives=deprives and endangered=endangered, OF conjunct1[OF threats] conjunct1[OF dear] removes exposure])
  have two: "loves p sought \<and> endangered p sought"
    by (rule fear_of_losing_a_loved_good[where fears=fears and loves=loves and deprives=deprives and endangered=endangered, OF conjunct2[OF threats] conjunct2[OF dear] frustrates exposure])
  show ?thesis using one two own expect by auto
qed

lemma dependence_on_a_person_who_can_disclose_a_fault_does_not_entail_actual_disclosure:
  fixes knows canTell tells fearedSource :: "'p \<Rightarrow> bool"
  assumes "knows informed \<and> knows silent" "tells informed" "\<not> tells silent" "\<forall>x. knows x \<longrightarrow> canTell x" "\<forall>x. canTell x \<longrightarrow> fearedSource x"
  shows "(fearedSource informed \<and> tells informed) \<and> (fearedSource silent \<and> \<not> tells silent) \<and> \<not> (\<forall>x. fearedSource x \<longrightarrow> tells x)"
  using assms by blast

lemma the_psalms_command_to_fear_god_is_compatible_with_the_exclusion_of_evil_from_god:
  fixes commanded fearedAsEvil evil canImpose objectAsSource :: "'o \<Rightarrow> bool"
  assumes ps: "commanded god" and holiness: "\<not> evil god" and pain: "fearedAsEvil penalty"
    and aspect: "\<forall>x. fearedAsEvil x \<longrightarrow> evil x" and power: "canImpose god" and source: "\<forall>x. canImpose x \<longrightarrow> objectAsSource x"
  shows "(commanded god \<and> objectAsSource god \<and> \<not> fearedAsEvil god) \<and> evil penalty \<and> god \<noteq> penalty"
  using the_future_evil_aspect_of_fear_excludes_identifying_its_evil_with_god[where fearedAsEvil=fearedAsEvil and evil=evil, OF aspect holiness] ps pain aspect power source by auto

lemma the_helper_and_the_source_of_danger_are_distinguished_from_what_one_hopes_or_fears:
  fixes hopesFor lovesGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and relies lovesHelper fearsSource :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and expectsAid :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool" and fears canCause hasCaused :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes hope: "hopesFor p g" and expected_aid: "expectsAid p helper g" and attraction: "\<forall>x y. hopesFor x y \<longrightarrow> lovesGood x y"
    and reliance: "\<forall>x z y. hopesFor x y \<longrightarrow> expectsAid x z y \<longrightarrow> relies x z"
    and affection: "\<forall>x z. relies x z \<longrightarrow> lovesHelper x z" and danger: "fears p harm"
    and capacity: "canCause source harm \<and> \<not> hasCaused source harm"
    and alarmed: "\<forall>x z e. fears x e \<longrightarrow> canCause z e \<longrightarrow> fearsSource x z"
  shows "(lovesGood p g \<and> lovesHelper p helper) \<and> (fears p harm \<and> fearsSource p source) \<and> \<not> (\<forall>z. fearsSource p z \<longrightarrow> hasCaused z harm)"
  using loved_good_and_trusted_helper[where hopesFor=hopesFor and lovesGood=lovesGood and hopesThrough=relies and lovesHelper=lovesHelper and expectsAid=expectsAid, OF hope expected_aid attraction reliance affection] danger capacity alarmed by blast

end
