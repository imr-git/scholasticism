theory An_Individual_Rather_Than_A_Separate_Universal
  imports Assumable_Nature
begin

lemma specific_sensible_matter_is_required_without_fixing_these_bones:
  "\<exists>bonesOf :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>s. \<exists>m. bonesOf s m) \<and>
    \<not> (\<exists>m. \<forall>s. bonesOf s m) \<and> \<not> (\<exists>s. \<forall>m. \<not> bonesOf s m)"
  by (rule exI[of _ "(=)"]; auto)

lemma the_scope_of_one_saving_cause_does_not_fix_each_recipients_effect:
  "\<exists>(causeFor :: bool \<Rightarrow> bool \<Rightarrow> bool) (separate :: bool \<Rightarrow> bool) (effect :: bool \<Rightarrow> bool).
     (\<forall>r. causeFor True r) \<and> \<not> separate True \<and> effect True \<and> \<not> effect False"
proof -
  from a_universal_cause_can_be_an_individual obtain causeFor :: "bool \<Rightarrow> bool \<Rightarrow> bool" and separate :: "bool \<Rightarrow> bool"
    where all: "\<forall>r. causeFor True r" and individual: "\<not> separate True" by blast
  show ?thesis by (intro exI[of _ causeFor] exI[of _ separate] exI[of _ id]; use all individual in simp)
qed

lemma three_ends_of_this_assumption_each_exclude_a_merely_separate_object:
  assumes common: "separate \<Longrightarrow> \<not> personal" and noAct: "separate \<Longrightarrow> \<not> particularAct"
    and agent: "merits \<Longrightarrow> particularAct" and intellectual: "separate \<Longrightarrow> \<not> sensible"
    and appearance: "seen \<Longrightarrow> sensible"
  shows "(personal \<longrightarrow> \<not> separate) \<and> (merits \<longrightarrow> \<not> separate) \<and> (seen \<longrightarrow> \<not> separate)"
  by (rule a_separate_universal_fails_each_test; use assms in blast)

lemma the_truth_of_a_report_and_the_eternity_of_an_exemplar_impose_distinct_conditions:
  fixes known :: "bool \<Rightarrow> bool"
  assumes eternal: "\<And>t. known t" and asserts: "reports"
  shows "((reports \<longrightarrow> occurred) = occurred) \<and> \<not> (\<not> known False \<and> known True) \<and>
    (\<exists>(conceives :: bool \<Rightarrow> bool) (actual :: bool \<Rightarrow> bool). conceives True \<and> \<not> actual True)"
proof -
  have limits: "\<not> (\<not> known False \<and> known True) \<and>
     (\<exists>(conceives :: bool \<Rightarrow> bool) (actual :: bool \<Rightarrow> bool). conceives True \<and> \<not> actual True)"
    by (rule two_ways_to_be_present_to_an_intellect[OF eternal])
  from asserts limits show ?thesis by simp
qed

lemma subsisting_in_an_individual_does_not_require_an_antecedent_human_subject:
  "\<exists>bears :: bool \<Rightarrow> unit \<Rightarrow> bool. (\<not> (\<exists>s. bears False s)) \<and> (\<exists>!s. bears True s)"
  by (rule exI[of _ "\<lambda>stage s. stage"]; auto)

lemma the_visibility_argument_requires_identifying_the_one_seen_with_the_son:
  "(\<forall>(seen :: bool \<Rightarrow> bool) referent son. seen referent \<longrightarrow> referent = son \<longrightarrow> seen son) \<and>
   (\<exists>(seen :: bool \<Rightarrow> bool) referent son. seen referent \<and> \<not> seen son)"
proof
  show "\<forall>(seen :: bool \<Rightarrow> bool) referent son. seen referent \<longrightarrow> referent = son \<longrightarrow> seen son" by simp
  show "\<exists>(seen :: bool \<Rightarrow> bool) referent son. seen referent \<and> \<not> seen son"
    by (intro exI[of _ id] exI[of _ True] exI[of _ False]; simp)
qed

end
