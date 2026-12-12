theory The_Measure_Of_Health_And_The_Petition_For_Faith
  imports Moral_Habit_Growth Subjects_Of_Faith_Disputed
begin

lemma the_same_magnitude_can_be_large_for_one_kind_of_animal_only:
  fixes human elephant :: nat
  assumes "human < elephant"
  shows "\<exists>size. human \<le> size \<and> \<not> elephant \<le> size"
  using assms by (intro exI[of _ human]) simp

lemma a_possible_strengthening_of_faith_preserves_its_formal_object:
  fixes authority :: "'s \<Rightarrow> 't" and adhesion :: "'s \<Rightarrow> nat"
  assumes "authority now = truth"
    "\<exists>later. authority later = truth \<and> adhesion now < adhesion later"
  shows "\<exists>later. authority now = authority later \<and> adhesion now \<noteq> adhesion later"
proof -
  obtain later where same: "authority later = truth" and strict: "adhesion now < adhesion later"
    using assms(2) by blast
  have one: "authority now = truth \<and> authority later = truth" using assms(1) same by blast
  have distinct: "adhesion now \<noteq> adhesion later" using strict by simp
  show ?thesis using preferring_one_authority_above_all_others_leaves_open_the_firmness_of_adhesion[OF one distinct] by blast
qed

lemma changing_the_specifying_number_loses_the_kind_while_other_changes_can_preserve_it:
  fixes mark :: "'x \<Rightarrow> nat"
  assumes "mark x = n" "mark y = mark x" "mark z \<noteq> mark x"
  shows "mark y = n \<and> mark z \<noteq> n"
  using assms by simp

lemma two_motions_toward_the_same_terminus_can_differ_in_speed:
  fixes goal :: "'e" and v :: nat
  shows "\<exists>slow fast :: 'e \<times> nat. fst slow = goal \<and> fst fast = goal \<and> snd slow < snd fast"
  by (intro exI[of _ "(goal,v)"] exI[of _ "(goal,Suc v)"]) simp

lemma health_can_admit_relaxation_within_a_limit_which_a_unique_optimum_cannot:
  fixes floor best :: nat
  assumes "floor < best"
  shows "(\<exists>d. floor \<le> d \<and> d < best) \<and> \<not> (floor \<le> best+1 \<and> best+1 \<le> best) \<and>
    (\<forall>i j::nat. i = best \<longrightarrow> j = best \<longrightarrow> \<not> i < j)"
  using assms by auto

lemma doubling_the_terms_of_a_double_preserves_the_exact_relation:
  fixes small :: nat assumes "0 < small"
  shows "\<exists>a b c d::nat. a < c \<and> b < d \<and> b = 2*a \<and> d = 2*c"
  using assms by (intro exI[of _ small] exI[of _ "2*small"] exI[of _ "2*small"] exI[of _ "4*small"]) arith

lemma equal_knowledge_in_members_of_one_species_can_be_held_unequally:
  fixes species :: "'k" and content :: "'c \<Rightarrow> bool" and n :: nat
  shows "\<exists>(x :: 'k \<times> 'c mastery) (y :: 'k \<times> 'c mastery). fst x = species \<and> fst y = species \<and>
    knows (snd x) = content \<and> knows (snd y) = content \<and> readiness (snd x) < readiness (snd y)"
proof -
  obtain x :: "'c mastery" and y :: "'c mastery" where
    hx: "knows x = content" and hy: "knows y = content" and lt: "readiness x < readiness y"
    using same_extension_different_readiness[of content n] by blast
  show ?thesis
    apply (rule exI[where x="(species,x)"])
    apply (rule exI[where x="(species,y)"])
    using hx hy lt by simp
qed

lemma an_indirect_change_of_health_occurs_at_a_boundary_of_sensible_conditions:
  fixes t :: nat assumes "0 < t"
  shows "(0 \<le> t \<and> t \<le> t) \<and> (t \<le> t \<and> \<not> t+1 \<le> t) \<and> 0 \<noteq> t"
  using assms by simp

end
