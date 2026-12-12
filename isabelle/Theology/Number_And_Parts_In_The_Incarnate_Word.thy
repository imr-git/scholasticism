theory Number_And_Parts_In_The_Incarnate_Word
  imports Personal_Union
begin

lemma the_two_respects_of_subsistence_are_consistent_with_intrinsic_simplicity:
  "\<exists>(subsists :: unit \<Rightarrow> bool \<Rightarrow> bool) (intrinsicPart :: bool \<Rightarrow> unit \<Rightarrow> bool).
    (\<forall>p n. \<not> intrinsicPart n p) \<and>
    (\<exists>p. subsists p True \<and> subsists p False) \<and>
    (\<forall>p q. subsists p True \<longrightarrow> subsists q False \<longrightarrow> p=q) \<and>
    \<not> (\<exists>n. \<forall>m. subsists () m \<longrightarrow> m=n)"
proof -
  obtain s :: "unit \<Rightarrow> bool \<Rightarrow> bool" where
    h: "(\<exists>p. s p True \<and> s p False) \<and> (\<forall>p q. s p True \<longrightarrow> s q False \<longrightarrow> p=q) \<and> \<not> (\<exists>n. \<forall>m. s () m \<longrightarrow> m=n)"
    using one_subject_subsists_in_two_natures by blast
  show ?thesis by (rule exI[of _ s], rule exI[of _ "\<lambda>_ _. False"]; use h in blast)
qed

lemma the_objection_from_divine_identity_requires_intrinsic_composition:
  fixes christ word :: "'subject"
    and intrinsicComplex subsistsInSeveral :: "'subject \<Rightarrow> bool"
  assumes identity: "christ = word"
    and simple: "\<not> intrinsicComplex word"
    and natures: "subsistsInSeveral christ"
  shows "(\<not> intrinsicComplex christ \<and> subsistsInSeveral christ) \<and> \<not> ((\<forall> x. subsistsInSeveral x \<longrightarrow> intrinsicComplex x))"
using assms by metis

lemma the_imperfection_of_a_part_excludes_divinity_as_a_constituent_but_not_as_a_nature_borne:
  fixes word :: "'subject"
    and divine human :: "'nature"
    and constituent borne :: "'nature \<Rightarrow> 'subject \<Rightarrow> bool"
    and incomplete :: "'nature \<Rightarrow> bool"
  assumes parts: "(\<forall> n p. constituent n p \<longrightarrow> incomplete n)"
    and perfect: "\<not> incomplete divine"
    and two: "borne divine word \<and> borne human word"
    and distinct: "divine \<noteq> human"
  shows "(\<not> constituent divine word \<and> ((\<exists> n m. borne n word \<and> borne m word \<and> n \<noteq> m))) \<and> \<not> ((\<forall> n p. borne n p \<longrightarrow> constituent n p))"
using assms by blast

lemma the_animal_refutes_a_rule_generalizing_homogeneity_from_parts_of_a_continuum:
  fixes soul body living :: "'thing"
    and part :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and animal continuous :: "'thing \<Rightarrow> bool"
  assumes constituents: "part soul living \<and> part body living"
    and whole: "animal living"
    and principles: "\<not> animal soul \<and> \<not> animal body"
    and continuumRule: "(\<forall> x w. part x w \<longrightarrow> continuous w \<longrightarrow> continuous x)"
  shows "((\<forall> x w. part x w \<longrightarrow> continuous w \<longrightarrow> continuous x)) \<and> \<not> ((\<forall> x w. part x w \<longrightarrow> animal w \<longrightarrow> animal x))"
using assms by blast

end
