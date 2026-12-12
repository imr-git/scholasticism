theory The_Spectator_And_The_Penitent
  imports Moral_Sorrow When_Tears_Are_Bread Lombard_Repentance_And_Undivided_Conversion_Arguments
begin

lemma the_contrariety_of_two_responses_is_compatible_with_one_occasioning_another:
  assumes dissent: "target sorrow = evil" and consent: "target joy = good" and objects: "opposes evil good"
    and specifies: "\<forall>a b. opposes (target a) (target b) \<longrightarrow> contrary a b" and occasion: "occasions sorrow joy"
  shows "(contrary sorrow joy \<and> occasions sorrow joy) \<and> \<not> (\<forall>a b. contrary a b \<longrightarrow> \<not> occasions a b)"
proof -
  have pair: "contrary sorrow joy" by (rule pain_and_delight_have_opposed_termini[where terminus=target and opposites=opposes and contrary=contrary and pain=sorrow and pleasure=joy and good=good and evil=evil, OF dissent consent objects specifies])
  from pair occasion show ?thesis by blast
qed

lemma present_mourning_and_willing_endurance_can_reach_consolation_by_different_routes:
  assumes "mournsSinOrDelay mourner" "longsForConsolation pilgrim" "bearsHardshipForIt pilgrim"
    "\<And>p. mournsSinOrDelay p \<Longrightarrow> seeksEnd p" "\<And>p. mournsSinOrDelay p \<Longrightarrow> seeksEnd p \<Longrightarrow> merits p"
    "\<And>p. longsForConsolation p \<Longrightarrow> bearsHardshipForIt p \<Longrightarrow> merits p" "\<And>p. merits p \<Longrightarrow> consoled p"
  shows "(seeksEnd mourner \<and> consoled mourner) \<and> (bearsHardshipForIt pilgrim \<and> consoled pilgrim)"
  using assms by blast

lemma delight_in_being_moved_by_a_tragedy_does_not_require_wanting_its_misfortune:
  "\<exists>(grieves::bool \<Rightarrow> bool) welcomes. grieves False \<and> \<not> welcomes False \<and> welcomes True \<and> \<not> (\<forall>a. grieves a \<longrightarrow> welcomes a)"
  by (rule exI[of _ Not], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma tears_of_bereavement_can_make_love_present_without_restoring_the_friend:
  assumes affection: "loved friend" and away: "missing friend" and loss: "\<And>g. loved g \<Longrightarrow> missing g \<Longrightarrow> grieves g"
    and recall: "\<And>g. grieves g \<Longrightarrow> remembers g" and presence: "\<And>g. loved g \<Longrightarrow> remembers g \<Longrightarrow> glad g"
  shows "(missing friend \<and> grieves friend \<and> glad friend) \<and> \<not> (\<forall>g. glad g \<longrightarrow> \<not> missing g)"
  using a_beloved_absent_in_fact_can_be_present_in_the_thought_aroused_by_grief[where friend=friend and loved=loved and missing=missing and grieves=grieves and remembers=remembers and glad=glad, OF affection away loss recall presence] away by blast

lemma rejoicing_in_a_grief_and_regretting_a_pleasure_require_distinct_levels_of_appraisal:
  assumes "fitting grief" "misguided pleasure" "\<And>a. fitting a \<Longrightarrow> welcomes a"
    "\<And>a. misguided a \<Longrightarrow> regrets a" "\<And>a. fitting a \<Longrightarrow> \<not> misguided a"
  shows "(welcomes grief \<and> regrets pleasure) \<and> grief \<noteq> pleasure"
  using assms by auto

lemma joy_in_a_fitting_beginning_does_not_assert_the_final_perseverance_of_the_penitent:
  assumes start: "genuine initial" and interrupted: "\<not> perseveres initial" and endures: "perseveres last"
    and consummated: "sufficient last" and condition: "\<forall>t. sufficient t \<longrightarrow> perseveres t"
    and goodStart: "genuine initial \<Longrightarrow> rejoices initial"
  shows "(rejoices initial \<and> \<not> sufficient initial) \<and> sufficient last \<and> \<not> (\<forall>t. genuine t \<longrightarrow> sufficient t)"
  using continuing_sorrow_as_a_condition_of_perfected_penance_does_not_erase_the_initial_purpose[where initial=initial and last=last and genuine=genuine and perseveres=perseveres and sufficientToEnd=sufficient, OF start interrupted endures consummated condition] goodStart by blast

end
