theory Relational_Grounds_And_The_Different_Subjects_Of_Suffering
  imports Aquinas_TheColumnAndTheNewRelation Living_Generation_And_The_Title_Mother_Of_God
begin

lemma two_distinct_births_force_two_distinct_filiations_only_if_the_causal_assignment_is_injective:
  fixes eternal temporal :: "'b"
    and relation :: "'b \<Rightarrow> 'r"
  assumes "eternal \<noteq> temporal"
    "\<forall> a b. relation a = relation b \<longrightarrow> a = b"
  shows "relation eternal \<noteq> relation temporal"
  using assms by blast

lemma a_real_temporal_filiation_would_need_a_receptive_person_and_cannot_be_grounded_in_a_nature_that_is_not_its_subject:
  fixes word nature :: "'s"
    and proposed receives :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. proposed s \<longrightarrow> s = word \<or> s = nature"
    "\<not> receives word"
    "\<not> receives nature"
  shows "\<not> (\<exists> s. proposed s \<and> receives s)"
  using assms by auto

lemma dependence_on_a_temporal_mother_would_distinguish_a_second_filiation_from_eternal_sonship:
  fixes eternal maternal :: "'r"
    and dependsOnMary :: "'r \<Rightarrow> bool"
  assumes "\<not> dependsOnMary eternal"
    "dependsOnMary maternal"
  shows "eternal \<noteq> maternal"
  using assms by auto

lemma a_true_temporal_maternal_predication_can_depend_on_mary_without_making_eternal_sonship_depend_on_her:
  fixes mary word :: "'p"
    and maternity sonOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and eternalDependsOnMary :: "bool"
  assumes "maternity mary word"
    "\<forall> m s. sonOf s m \<longleftrightarrow> maternity m s"
    "\<not> eternalDependsOnMary"
  shows "(sonOf word mary \<and> maternity mary word) \<and> \<not> eternalDependsOnMary"
proof -
  have relation: "sonOf word mary \<and> maternity mary word" by (rule a_subjects_real_subjection_makes_the_correlative_lordship_true[where creature=mary and god=word and subjectTo=maternity and lordOver=sonOf, OF assms(1,2)])
  from relation assms(3) show ?thesis by blast
qed

lemma if_every_distinct_kind_of_correlative_determined_a_distinct_kind_of_relation_then_one_filiation_could_not_have_two_such_correlatives:
  fixes paternal maternal :: "'r"
    and species :: "'r \<Rightarrow> 'k"
    and fatherKind motherKind :: "'k"
  assumes "species paternal = fatherKind"
    "species maternal = motherKind"
    "fatherKind \<noteq> motherKind"
  shows "paternal \<noteq> maternal"
  using assms by auto

lemma two_distinct_parental_relations_can_correspond_to_the_same_filial_relation_on_the_childs_side:
  fixes paternal maternal :: "'r"
    and oneFiliation :: "'f"
    and correlative :: "'r \<Rightarrow> 'f"
  assumes "paternal \<noteq> maternal"
    "correlative paternal = oneFiliation"
    "correlative maternal = oneFiliation"
  shows "(paternal \<noteq> maternal \<and> correlative paternal = correlative maternal) \<and> \<not> (\<forall> a b. correlative a = correlative b \<longrightarrow> a = b)"
  using assms by metis

lemma the_rule_for_personal_properties_applies_to_filiation_through_its_personal_subject:
  fixes eternal :: "'r"
    and personalFiliation inTheSon :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. personalFiliation r \<longrightarrow> inTheSon r"
    "\<forall> r. inTheSon r \<longrightarrow> r = eternal"
  shows "\<forall> r. personalFiliation r \<longrightarrow> r = eternal"
  using assms by blast

lemma many_pupils_can_be_related_to_one_teaching_while_different_disciplines_under_one_teacher_have_different_grounds:
  fixes first second other :: "'p"
    and grammar logic :: "'d"
    and instruction :: "'p \<Rightarrow> 'd"
  assumes "first \<noteq> second"
    "instruction first = grammar"
    "instruction second = grammar"
    "instruction other = logic"
    "grammar \<noteq> logic"
  shows "(first \<noteq> second \<and> instruction first = instruction second) \<and> instruction first \<noteq> instruction other"
  using assms by auto

lemma a_uniform_assumption_of_all_consequences_of_the_fall_would_transfer_christs_acceptance_of_death_to_a_different_persons_burden:
  fixes son mother :: "'p"
    and acceptsDeath suffersInChildbirth :: "'p \<Rightarrow> bool"
  assumes "acceptsDeath son"
    "\<forall> p. acceptsDeath p \<longrightarrow> suffersInChildbirth mother"
  shows "suffersInChildbirth mother"
  using assms by blast

lemma voluntary_acceptance_of_death_does_not_imply_a_debt_of_death_or_a_parallel_burden_for_another_person:
  fixes son mother :: "'p"
    and acceptsDeath owesDeath subjectToSentence burden :: "'p \<Rightarrow> bool"
  assumes "acceptsDeath son"
    "\<not> owesDeath son"
    "\<not> subjectToSentence mother"
    "\<forall> p. burden p \<longrightarrow> subjectToSentence p"
  shows "(acceptsDeath son \<and> \<not> owesDeath son) \<and> \<not> burden mother"
  using assms by blast

lemma the_pain_of_christs_death_would_show_pain_in_the_mother_at_his_birth_only_if_proportion_transfers_the_predicate_between_subjects:
  fixes son mother :: "'p"
    and beginning endTime :: "'t"
    and pain :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "pain son endTime"
    "pain son endTime \<longrightarrow> pain mother beginning"
  shows "pain mother beginning"
  using assms by blast

lemma what_christ_himself_undergoes_as_satisfaction_does_not_make_another_subjects_suffering_his_own_satisfaction:
  fixes passion labor :: "'e"
    and christ mary :: "'p"
    and bearer :: "'e \<Rightarrow> 'p"
    and satisfiesBySuffering :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. satisfiesBySuffering e \<longrightarrow> bearer e = christ"
    "satisfiesBySuffering passion"
    "bearer labor = mary"
    "mary \<noteq> christ"
  shows "(bearer passion = christ \<and> \<not> satisfiesBySuffering labor) \<and> passion \<noteq> labor"
  using assms by auto

lemma the_presence_of_midwives_in_the_apocryphal_account_would_entail_pain_only_under_a_further_claim_about_why_they_come:
  fixes nativity :: "'e"
    and report assisted pain :: "'e \<Rightarrow> bool"
  assumes "report nativity"
    "\<forall> e. report e \<longrightarrow> assisted e"
    "\<forall> e. assisted e \<longrightarrow> pain e"
  shows "pain nativity"
  using assms by blast

lemma lukes_attribution_of_wrapping_and_laying_the_child_to_mary_undermines_an_inference_to_the_necessity_of_another_attendant:
  fixes mary :: "'p"
    and wraps lays :: "'p \<Rightarrow> bool"
    and needsDistinctHelper :: "bool"
  assumes "wraps mary \<and> lays mary"
    "needsDistinctHelper \<longrightarrow> \<not> (\<exists> p. wraps p \<and> lays p)"
  shows "(\<exists> p. wraps p \<and> lays p) \<and> \<not> needsDistinctHelper"
  using assms by blast

lemma the_sermon_addressed_to_the_virgin_places_integrity_at_conception_and_absence_of_pain_at_birth_in_one_person:
  fixes virgin :: "'p"
    and preserved givesBirth laborsInPain :: "'p \<Rightarrow> bool"
  assumes "preserved virgin"
    "givesBirth virgin"
    "\<not> laborsInPain virgin"
  shows "(\<exists> p. preserved p \<and> givesBirth p \<and> \<not> laborsInPain p) \<and> \<not> (\<forall> p. givesBirth p \<longrightarrow> laborsInPain p)"
  using assms by blast

end
