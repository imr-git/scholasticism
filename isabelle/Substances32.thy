theory Substances32
  imports Main
begin

text \<open>What distinguishes substances from features that belong to them? The relevant dependence is a
  dependence on a bearer, which differs from the causal dependence of every creature on God.\<close>

text \<open>DM XXXII.1, paragraphs 4--12, 14--19.\<close>
theorem division_by_accidental_affection:
  fixes AptToAffectAccidentally :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and SubstantialOrder AccidentalOrder :: "'a \<Rightarrow> bool"
    and x :: 'a
  assumes substance_criterion: "(\<not> (\<exists> y. AptToAffectAccidentally x y)) \<longleftrightarrow> SubstantialOrder x"
      and accident_criterion: "(\<exists> y. AptToAffectAccidentally x y) \<longleftrightarrow> AccidentalOrder x"
  shows "(SubstantialOrder x \<or> AccidentalOrder x) \<and> \<not> (SubstantialOrder x \<and> AccidentalOrder x)"
  using assms by blast

text \<open>DM XXXII.1, paragraphs 11--19.\<close>
theorem incomplete_modes_remain_within_the_division:
  fixes OnlyCompletes ClassifiedUnder :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and IndependentBasicCategory SubstantialKind AccidentalKind :: "'a \<Rightarrow> bool"
    and m k :: 'a
  assumes completes_kind: "OnlyCompletes m k"
      and classification_by_role: "\<forall> x y. OnlyCompletes x y \<longrightarrow> ClassifiedUnder x y"
      and dependent_classification: "\<forall> x y. ClassifiedUnder x y \<longrightarrow> \<not> IndependentBasicCategory x"
      and underlying_division: "SubstantialKind k \<or> AccidentalKind k"
  shows "\<not> IndependentBasicCategory m \<and> ((\<exists> y. ClassifiedUnder m y \<and> SubstantialKind y) \<or> (\<exists> y. ClassifiedUnder m y \<and> AccidentalKind y))"
  using assms by blast

text \<open>DM XXXII.2, paragraphs 12--18, 21--25, 33--35.\<close>
theorem the_priority_internal_to_attribution:
  fixes RealAccidentOf DependsByNatureOnBearer :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ExistsIntrinsically :: "'a \<Rightarrow> bool"
    and a s :: 'a
  assumes accident_of_bearer: "RealAccidentOf a s"
      and intrinsic_being_and_orientation: "\<forall> x y. RealAccidentOf x y \<longrightarrow> ExistsIntrinsically x \<and> DependsByNatureOnBearer x y"
      and dependence_asymmetric: "\<forall> x y. DependsByNatureOnBearer x y \<longrightarrow> \<not> DependsByNatureOnBearer y x"
      and bearer_exists: "ExistsIntrinsically s"
  shows "(ExistsIntrinsically a \<and> ExistsIntrinsically s) \<and> (DependsByNatureOnBearer a s \<and> \<not> DependsByNatureOnBearer s a)"
  using assms by blast

end
