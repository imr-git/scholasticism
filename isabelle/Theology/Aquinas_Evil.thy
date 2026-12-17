theory Aquinas_Evil
  imports Aquinas_Creation
begin

lemma complementary_creatures_and_diverse_perfections:
  fixes creature :: "'e \<Rightarrow> bool"
    and manifest :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and dueInWhole :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> (\<exists> f. dueInWhole f \<and> \<not> manifest x f))"
      "(\<forall> f. dueInWhole f \<longrightarrow> (\<exists> y. creature y \<and> manifest y f))"
  shows "(\<forall> x. creature x \<longrightarrow> (\<exists> y f. creature y \<and> y \<noteq> x \<and> manifest y f \<and> \<not> manifest x f))"
  using assms by blast

lemma formal_diversity_entails_unequal_grades:
  fixes a b :: "'e"
    and kind :: "'e \<Rightarrow> 'f"
    and grade :: "'e \<Rightarrow> 'g"
    and exceeds :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "kind a \<noteq> kind b"
      "(\<forall> x y. kind x \<noteq> kind y \<longrightarrow> exceeds (grade x) (grade y) \<or> exceeds (grade y) (grade x))"
      "(\<forall> g. \<not> exceeds g g)"
  shows "grade a \<noteq> grade b"
  using assms by metis

lemma an_ordered_totality_is_one_world:
  fixes created :: "'e \<Rightarrow> bool"
    and worldOf :: "'e \<Rightarrow> 'f"
    and orderedTogether :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. created x \<longrightarrow> created y \<longrightarrow> orderedTogether x y)"
      "(\<forall> x y. orderedTogether x y \<longrightarrow> worldOf x = worldOf y)"
  shows "(\<forall> x y. created x \<longrightarrow> created y \<longrightarrow> worldOf x = worldOf y)"
  using assms by blast

lemma evil_as_such_is_not_a_positive_nature:
  fixes nature good evilAsSuch :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. nature x \<longrightarrow> good x)"
      "(\<forall> x. evilAsSuch x \<longrightarrow> \<not> good x)"
  shows "(\<forall> x. evilAsSuch x \<longrightarrow> \<not> nature x)"
  using assms by blast

lemma a_defect_in_a_due_good_is_an_actual_evil:
  fixes liable :: "'e \<Rightarrow> bool"
    and due has :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and evilIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<exists> x. liable x)"
      "(\<forall> x. liable x \<longrightarrow> (\<exists> y f. due y f \<and> \<not> has y f))"
      "(\<forall> y f. due y f \<longrightarrow> \<not> has y f \<longrightarrow> evilIn y f)"
  shows "(\<exists> y f. evilIn y f)"
  using assms by blast

lemma the_subject_of_a_privation_is_good_in_a_respect:
  fixes evilIn dueCapacity :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and goodSubject :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x f. evilIn x f \<longrightarrow> dueCapacity x f)"
      "(\<forall> x f. dueCapacity x f \<longrightarrow> goodSubject x)"
  shows "(\<forall> x f. evilIn x f \<longrightarrow> goodSubject x)"
  using assms by blast

lemma the_underlying_good_persists_while_privation_remains:
  fixes lacks retains :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and due root :: "'f"
    and privation :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. privation x \<longrightarrow> lacks x due)"
      "(\<forall> x. privation x \<longrightarrow> retains x root)"
      "(\<forall> x f. lacks x f \<longrightarrow> \<not> retains x f)"
  shows "(\<forall> x. privation x \<longrightarrow> \<not> retains x due \<and> retains x root)"
  using assms by blast

lemma fault_or_penalty_in_voluntary_beings:
  fixes evilInVoluntary missingIntegrity wrongOperation penalty fault :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. evilInVoluntary x \<longrightarrow> missingIntegrity x \<or> wrongOperation x)"
      "(\<forall> x. missingIntegrity x \<longrightarrow> evilInVoluntary x \<longrightarrow> penalty x)"
      "(\<forall> x. wrongOperation x \<longrightarrow> evilInVoluntary x \<longrightarrow> fault x)"
  shows "(\<forall> x. evilInVoluntary x \<longrightarrow> penalty x \<or> fault x)"
  using assms by blast

lemma fault_opposes_the_uncreated_good_in_itself:
  fixes fault penalty :: "'e"
    and opposesUncreated harmsParticipant :: "'e \<Rightarrow> bool"
    and worse :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "opposesUncreated fault"
      "harmsParticipant penalty"
      "(\<forall> x y. opposesUncreated x \<longrightarrow> harmsParticipant y \<longrightarrow> worse x y)"
  shows "worse fault penalty"
  using assms by blast

lemma the_incidental_cause_of_a_contrary_loss:
  fixes agent :: "'e"
    and positive contrary :: "'f"
    and produces removes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and incompatible :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "produces agent positive"
      "incompatible positive contrary"
      "(\<forall> a f g. produces a f \<longrightarrow> incompatible f g \<longrightarrow> removes a g)"
  shows "produces agent positive \<and> removes agent contrary"
  using assms by blast

lemma failure_of_action_and_just_penalty:
  fixes god :: "'e"
    and fault penalty :: "'f"
    and causesAsFault ordersPenalty :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and deficient justOrder :: "'e \<Rightarrow> bool"
  assumes "(\<forall> a. causesAsFault a fault \<longrightarrow> deficient a)"
      "\<not> deficient god"
      "justOrder god"
      "(\<forall> a. justOrder a \<longrightarrow> ordersPenalty a penalty)"
  shows "\<not> causesAsFault god fault \<and> ordersPenalty god penalty"
  using assms by blast

lemma no_first_evil_by_essence:
  fixes isBeing firstEvil good :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. firstEvil x \<longrightarrow> isBeing x)"
      "(\<forall> x. isBeing x \<longrightarrow> good x)"
      "(\<forall> x. firstEvil x \<longrightarrow> \<not> good x)"
  shows "\<not> (\<exists> x. firstEvil x)"
  using assms by blast

end
