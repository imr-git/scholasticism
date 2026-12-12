theory Augustine_On_The_Gift_Of_Bodily_Health_And_Joy_In_Truth
  imports Sense_And_Beatitude
begin

lemma augustines_priority_of_the_giver_excludes_a_bodily_source_even_for_a_part_of_beatitude:
  fixes rank :: "'s \<Rightarrow> nat" and wholeOrPart :: "'g \<Rightarrow> bool" and gives :: "'s \<Rightarrow> 's \<Rightarrow> 'g \<Rightarrow> bool"
  assumes superior: "rank body < rank soul"
    and giver: "\<And>s r g. wholeOrPart g \<Longrightarrow> gives s r g \<Longrightarrow> rank r < rank s"
  shows "\<forall>g. wholeOrPart g \<longrightarrow> \<not> gives body soul g"
  using superior giver by (meson less_asym)

lemma perfect_health_and_the_exercise_of_the_senses_require_a_connecting_premise:
  fixes risen united health sensory depends :: "'p \<Rightarrow> bool"
  assumes raised: "risen person" and attains: "united person"
    and letter: "\<And>p. risen p \<Longrightarrow> united p \<Longrightarrow> health p"
    and exercise: "\<And>p. risen p \<Longrightarrow> health p \<Longrightarrow> sensory p"
    and direct: "\<And>p. risen p \<Longrightarrow> united p \<Longrightarrow> \<not> depends p"
  shows "health person \<and> sensory person \<and> \<not> depends person"
proof -
  have overflow: "\<And>p. risen p \<Longrightarrow> united p \<Longrightarrow> sensory p" using letter exercise by blast
  have consequence: "sensory person \<and> \<not> depends person \<and> \<not> (\<forall>p. sensory p \<longrightarrow> depends p)"
    by (rule bodily_perfection_at_the_resurrection_can_be_a_consequence_of_union[where risen=risen and united=united and sensory_perfection=sensory and depends_on_sense=depends and person=person, OF raised attains overflow direct])
  show ?thesis using consequence letter[OF raised attains] by blast
qed

lemma preferring_to_rejoice_in_truth_can_coexist_with_disliking_a_true_correction:
  assumes pref: "prefersTruth person" and light: "trueReport illumination"
    and correction: "trueReport reproof" and likes: "welcomes person illumination"
    and dislikes: "\<not> welcomes person reproof"
  shows "illumination \<noteq> reproof \<and> trueReport illumination \<and> trueReport reproof \<and>
    \<not> (\<forall>p. prefersTruth p \<longrightarrow> (\<forall>t. trueReport t \<longrightarrow> welcomes p t))"
  using assms by blast

end
