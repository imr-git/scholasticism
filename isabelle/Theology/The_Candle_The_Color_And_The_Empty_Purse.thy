theory The_Candle_The_Color_And_The_Empty_Purse
  imports Moral_Virtues_In_Glory The_Purchase_Within_Reach_And_The_Fear_That_Remains
begin

lemma a_shared_genus_of_cognition_leaves_the_enigmatic_and_open_acts_distinct:
  fixes knows obscure :: "'a \<Rightarrow> bool" and kind :: "'a \<Rightarrow> 'k"
  assumes belief: "knows belief \<and> obscure belief" and sight: "knows sight \<and> \<not> obscure sight"
    and specific: "\<And>x y. kind x = kind y \<Longrightarrow> (obscure x \<longleftrightarrow> obscure y)"
  shows "(knows belief \<and> knows sight) \<and> (belief \<noteq> sight \<and> kind belief \<noteq> kind sight)"
proof -
  have distinct: "knows belief \<and> knows sight \<and> belief \<noteq> sight" by (rule a_generic_agreement_does_not_preserve_the_same_cognition[where cognition=knows and obscure=obscure and faith=belief and vision=sight, OF belief sight])
  from distinct specific[of belief sight] belief sight show ?thesis by blast
qed

lemma a_single_whole_can_bear_the_generic_specific_and_differential_predicates:
  assumes "sensitive p" "intellectual p"
  shows "\<exists>x. x=p \<and> sensitive x \<and> intellectual x \<and> (sensitive x \<and> intellectual x)"
  using assms by blast

lemma a_simple_habit_with_no_surviving_whole_leaves_no_surviving_constituent:
  assumes "\<And>x. constituent x \<Longrightarrow> x = habit \<or> proper x" "\<And>x. \<not> proper x" "\<not> survives habit"
  shows "\<not> (\<exists>x. constituent x \<and> survives x)"
  using assms by blast

lemma rest_in_the_term_excludes_the_movement_toward_it_as_still_outstanding:
  assumes movement: "\<And>x obj. hope x obj \<Longrightarrow> motion x obj" and lack: "\<And>x obj. motion x obj \<Longrightarrow> \<not> complete x obj"
    and rest: "\<And>x obj. fruition x obj \<Longrightarrow> complete x obj" and enjoyment: "fruition p g"
  shows "fruition p g \<and> \<not> motion p g \<and> \<not> hope p g"
proof -
  have finished: "complete p g" using rest enjoyment by blast
  have endOfMotion: "\<not> motion p g \<and> \<not> (\<forall>x. complete p x \<longrightarrow> motion p x)"
    by (rule completion_ends_a_movement_toward_its_own_term[where moving=motion and complete=complete and s=p and g=g, OF lack finished])
  from endOfMotion enjoyment movement show ?thesis by blast
qed

lemma a_candle_and_the_sun_supply_no_example_of_darkness_and_brightness_in_one_subject:
  assumes "bright sun" "dark air" "\<And>x. dark x \<Longrightarrow> \<not> bright x"
  shows "(bright sun \<and> dark air \<and> sun \<noteq> air) \<and> \<not> (\<exists>x. bright x \<and> dark x)"
  using assms by auto

lemma a_future_opportunity_for_giving_has_no_parallel_under_stable_vision:
  assumes "\<not> wealth now" "accessible later \<and> wealth later"
    "\<And>s. accessible s \<Longrightarrow> sees s" "\<And>s. faithAct s \<Longrightarrow> \<not> sees s"
  shows "(\<not> wealth now \<and> (\<exists>s. accessible s \<and> wealth s)) \<and> \<not> (\<exists>s. accessible s \<and> faithAct s)"
  using assms by blast

lemma the_same_bearer_can_persist_through_two_distinct_determinate_colors:
  assumes "white \<noteq> black"
  shows "fst (bearer, white) = fst (bearer, black) \<and> (bearer, white) \<noteq> (bearer, black)"
  using assms by simp

lemma a_habit_ordered_to_possible_exercise_cannot_remain_when_every_future_act_is_excluded:
  assumes "\<And>s. future s \<Longrightarrow> sight s" "\<And>s. faithAct s \<Longrightarrow> \<not> sight s"
    "habitPersists \<Longrightarrow> \<exists>s. future s \<and> faithAct s"
  shows "\<not> habitPersists"
  using assms by blast

lemma two_unequal_sources_can_both_illuminate_the_same_air:
  fixes air :: "'zone"
  shows "\<exists>intensity :: bool \<Rightarrow> 'zone \<Rightarrow> nat.
    0 < intensity False air \<and> intensity False air < intensity True air \<and>
    \<not> (intensity False air = 0 \<or> intensity True air = 0)"
  by (rule exI[where x="\<lambda>s z. if s then 2 else 1"], simp)

end
