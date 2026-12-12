theory Consequences
  imports "../../isabelle/Theology/Aquinas_Existence"
    "../../isabelle/Theology/Aquinas_Baptismal_Causality"
    "../../isabelle/Theology/Lombard_Sacramental_Signs" Suarez.Integrated_Causes
begin

lemma second_way_reduced:
  assumes observed: "\<exists>c. causes c effect" and order: "wfP causes"
  shows "(\<forall>x. \<not> causes x x) \<and>
    (\<exists>r. (\<exists>y. causes r y) \<and> in_series causes r effect \<and> \<not> (\<exists>p. causes p r))"
  using second_way[where prior=causes, OF observed _ _ order]
    wfP_imp_irreflp[OF order] by (auto simp: irreflp_def)

lemma second_way_deletions:
  "(wfP (\<lambda>(_::unit) (_::unit). False) \<and> \<not> (\<exists>r y::unit. False)) \<and>
   ((\<exists>_::unit. True) \<and> \<not> (\<exists>r::unit. \<not> (\<exists>_::unit. True)))"
  by (auto simp: wfP_def)

lemma collection_from_order:
  fixes W :: "'a suarez_world"
  assumes actual: "\<And>c x. produces W c x \<Longrightarrow> exists_here W c"
    and order: "wfP (produces W)"
  shows "\<exists>D. totality_laws W D"
proof -
  have per: "\<exists>r. exists_here W r \<and> world_unproduced W r \<and> production_path W r x"
    if hx: "exists_here W x" for x
  proof -
    obtain r where chain: "in_series (produces W) r x" and first: "\<not> (\<exists>p. produces W p r)"
      using series_has_first[OF order, of x] by blast
    have closed: "\<And>p c. produces W p c \<Longrightarrow> exists_here W c \<and> production_path W c x \<Longrightarrow>
        exists_here W p \<and> production_path W p x"
      by (blast intro: actual converse_rtranclp_into_rtranclp)
    have "exists_here W r \<and> production_path W r x"
      using chain[unfolded in_series_def, THEN spec, of "\<lambda>y. exists_here W y \<and> production_path W y x"] hx closed by auto
    then show "\<exists>r. exists_here W r \<and> world_unproduced W r \<and> production_path W r x"
      using first unfolding world_unproduced_def by blast
  qed
  show ?thesis using totality_laws_iff_source_reachability[where W=W] actual per by blast
qed

lemma unity_iff_unique_first:
  fixes W :: "'a suarez_world"
  assumes actual: "\<And>c x. produces W c x \<Longrightarrow> exists_here W c"
    and order: "wfP (produces W)" and inhabited: "\<exists>x. exists_here W x"
  shows "common_ancestry W \<longleftrightarrow> (\<exists>!r. exists_here W r \<and> world_unproduced W r)"
proof -
  obtain D where laws: "totality_laws W D" using collection_from_order[where W=W] actual order by blast
  interpret C: totality_laws W D by (rule laws)
  show ?thesis by (rule C.common_ancestry_iff_unique_source[OF inhabited])
qed

lemma actual_principal:
  fixes W :: "'a suarez_world" and principal power :: "'a \<Rightarrow> bool"
  assumes common: "common_ancestry W" and present: "exists_here W g"
    and first: "world_unproduced W g"
    and real: "\<And>a. principal a \<Longrightarrow> exists_here W a"
    and own: "\<And>a. principal a \<Longrightarrow> power a"
    and limit: "\<And>a. (\<exists>p. produces W p a) \<Longrightarrow> \<not> power a"
    and a: "principal a"
  shows "a = g"
proof -
  have path: "production_path W g a"
    by (rule source_reaches_of_common[OF common present first real[OF a]])
  then have "g = a \<or> (\<exists>p. produces W p a)" by (cases rule: rtranclp.cases) auto
  with own[OF a] limit show ?thesis by blast
qed

lemma two_rites:
  fixes W :: "'a suarez_world" and principal power :: "'a \<Rightarrow> bool"
  assumes common: "common_ancestry W" and present: "exists_here W g"
    and first: "world_unproduced W g"
    and real: "\<And>a. principal a \<Longrightarrow> exists_here W a"
    and own: "\<And>a. principal a \<Longrightarrow> power a"
    and limit: "\<And>a. (\<exists>p. produces W p a) \<Longrightarrow> \<not> power a"
    and sanctifies: "\<And>a. grace a \<Longrightarrow> soul a" and hebrews: "flesh ash"
    and readingH: "flesh ash \<Longrightarrow> \<not> soul ash" and titus: "saved"
    and readingT: "saved \<Longrightarrow> through g wash"
    and operation: "\<And>a i. through a i \<Longrightarrow> grace i"
    and modes: "\<And>a. grace a \<Longrightarrow> principal a \<or> instrument a" and distinct: "wash \<noteq> g"
  shows "\<not> grace ash \<and> grace wash \<and> instrument wash \<and> \<not> principal wash \<and> ash \<noteq> wash"
proof -
  have only: "\<And>a. principal a \<Longrightarrow> a = g"
    by (rule actual_principal[where W=W and power=power and principal=principal])
       (use common present first real own limit in auto)
  have no: "\<not> grace ash"
    by (rule ashes_do_not_confer_grace[where soul=soul and flesh=flesh])
       (use sanctifies hebrews readingH in auto)
  have yes: "grace wash" using operation readingT titus by blast
  have mode: "instrument wash \<and> \<not> principal wash"
    by (rule baptism_is_an_instrument[where god=g and saved_through_washing=saved
         and acts_through=through and efficient=grace])
       (use titus readingT operation modes only distinct in auto)
  from no yes mode show ?thesis by auto
qed

definition frame :: "(bool \<Rightarrow> bool) \<Rightarrow> (bool \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> bool suarez_world" where
  "frame A R = (undefined :: bool suarez_world)\<lparr>w_actual := A, w_efficient := R\<rparr>"

definition present_in where "present_in W \<longleftrightarrow> (\<exists>x. exists_here W x)"
definition actual_producers where
  "actual_producers W \<longleftrightarrow> (\<forall>c x. produces W c x \<longrightarrow> exists_here W c)"
definition unique_root where
  "unique_root W \<longleftrightarrow> (\<exists>!r. exists_here W r \<and> world_unproduced W r)"

lemma uniqueness_deletions:
  "(\<exists>W :: bool suarez_world. actual_producers W \<and> wfP (produces W) \<and> common_ancestry W \<and> \<not> unique_root W) \<and>
   (\<exists>W :: bool suarez_world. present_in W \<and> wfP (produces W) \<and> common_ancestry W \<and> \<not> unique_root W) \<and>
   (\<exists>W :: bool suarez_world. present_in W \<and> actual_producers W \<and> common_ancestry W \<and> \<not> unique_root W) \<and>
   (\<exists>W :: bool suarez_world. present_in W \<and> actual_producers W \<and> wfP (produces W) \<and> \<not> unique_root W)"
proof -
  have edge: "wfP (\<lambda>x y. \<not> x \<and> y)"
    by (rule wfP_if_convertible_to_nat[where f="\<lambda>x. if x then 1 else 0"]) auto
  show ?thesis
    apply (intro conjI)
    apply (rule exI[where x="frame (\<lambda>_. False) (\<lambda>_ _. False)"])
    apply (auto simp: actual_producers_def unique_root_def common_ancestry_def frame_def wfP_def)[1]
    apply (rule exI[where x="frame (\<lambda>x. x = True) (\<lambda>x y. x = False \<and> y = True)"])
    apply (auto simp: present_in_def unique_root_def common_ancestry_def frame_def world_unproduced_def edge)[1]
    apply (rule exI[where x="frame (\<lambda>x. x = True) (\<lambda>x y. x = True \<and> y = True)"])
    apply (auto simp: present_in_def actual_producers_def unique_root_def common_ancestry_def frame_def world_unproduced_def)[1]
    apply (rule exI[where x="frame (\<lambda>_. True) (\<lambda>_ _. False)"])
    by (auto simp: present_in_def actual_producers_def unique_root_def frame_def world_unproduced_def wfP_def)
qed

ML \<open>
  val reports = @{thms second_way_reduced second_way_deletions collection_from_order unity_iff_unique_first actual_principal two_rites uniqueness_deletions};
  val _ = null (Thm_Deps.all_oracles reports) orelse error "Oracle in audit result";
\<close>
end
