theory The_Fire_And_The_Last_Syllable
  imports Moral_Delight_Causes The_Use_Of_A_Thing_Already_Made
begin

lemma the_same_fire_need_not_suit_its_recipient_in_both_seasons:
  shows "\<exists>(fire::bool \<Rightarrow> nat) warmingFits.
    fire False = fire True \<and> warmingFits False \<and> \<not> warmingFits True \<and>
    \<not> (\<exists>rule. \<forall>t. warmingFits t \<longleftrightarrow> rule (fire t))"
  by (rule exI[of _ "\<lambda>_. 1"], rule exI[of _ Not]) auto

lemma accumulated_heat_can_make_leaving_a_fire_fitting_after_approach_was_welcome:
  fixes threshold before after :: nat
  assumes initiallyFits: "before \<le> threshold" and later: "threshold < after"
    and criterion: "threshold < after \<Longrightarrow> excess p fire"
    and measure: "\<forall>x y. excess x y \<longrightarrow> restores x y"
    and fitting: "\<forall>x y. restores x y \<longrightarrow> welcomes x y"
  shows "before < after \<and> \<not> threshold < before \<and> welcomes p fire"
proof -
  have leave: "welcomes p fire" by (rule change_can_restore_due_measure[where excess=excess and
    removalRestores=restores and welcomesRemoval=welcomes and p=p and source=fire, OF criterion[OF later] measure fitting])
  from leave initiallyFits later show ?thesis by auto
qed

lemma keeping_the_first_syllable_sounding_cannot_deliver_the_two_syllable_word:
  assumes "first \<noteq> last"
  shows "length [first] < length [first,last] \<and>
    [first] @ [last] = [first,last] \<and> [first,first] \<noteq> [first,last]"
  using assms by simp

lemma an_ordinary_practice_and_a_break_after_excess_can_serve_the_same_measure:
  fixes lim normal continued :: nat
  assumes used: "habitual normal" and within: "normal \<le> lim" and above: "lim < continued"
    and scope: "\<And>n. fits n \<longleftrightarrow> n \<le> lim" and load: "\<And>n. lim < n \<Longrightarrow> tiring n"
    and release: "\<And>n. tiring n \<Longrightarrow> welcomeBreak n"
  shows "(habitual normal \<and> fits normal) \<and> (\<not> fits continued \<and> welcomeBreak continued) \<and> normal \<noteq> continued"
proof -
  have h: "fits normal \<and> \<not> fits continued \<and> tiring continued \<and> welcomeBreak continued \<and> normal \<noteq> continued"
    by (rule exceeding_the_measure_of_work_can_make_its_cessation_welcome
      [where measure=lim and early=normal and late=continued and fitting=fits and tiring=tiring
      and welcomesRest=welcomeBreak, OF within above scope load release])
  from h used show ?thesis by blast
qed

lemma a_good_seen_whole_without_excess_by_an_unchanging_subject_needs_no_transition_for_enjoyment:
  assumes "\<not> newNeed x" "\<not> excess x" "\<not> partialView x"
    "\<And>a. enjoysChange a \<Longrightarrow> newNeed a \<or> excess a \<or> partialView a" "enjoys x"
  shows "enjoys x \<and> \<not> enjoysChange x \<and> \<not> (\<forall>a. enjoys a \<longrightarrow> enjoysChange a)"
  using assms by blast

end
