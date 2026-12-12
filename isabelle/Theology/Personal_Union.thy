theory Personal_Union
  imports Main
begin

datatype mode_of_composition = Arrangement | Mixture | IncompleteParts

lemma no_new_specific_nature:
  assumes "works Arrangement \<Longrightarrow> accidental" "works Mixture \<Longrightarrow> changes_divinity"
    "works IncompleteParts \<Longrightarrow> incomplete_nature"
    "\<not> accidental" "\<not> changes_divinity" "\<not> incomplete_nature"
  shows "\<not> (\<exists>m. works m)"
proof
  assume "\<exists>m. works m"
  then obtain m where "works m" by blast
  then show False using assms by (cases m) auto
qed

lemma mixture_loses_consubstantiality:
  assumes "mixed \<Longrightarrow> result \<noteq> father \<and> result \<noteq> mother"
  shows "result = father \<or> result = mother \<longrightarrow> \<not> mixed"
  using assms by blast

lemma more_in_the_supposit_than_in_the_specific_account:
  assumes "in_subject individual" "\<not> in_definition individual"
    "\<And>f. in_definition f \<Longrightarrow> in_subject f"
  shows "(\<forall>f. in_definition f \<longrightarrow> in_subject f) \<and> \<not> (\<forall>f. in_subject f \<longrightarrow> in_definition f)"
  using assms by blast

lemma humanity_belongs_to_the_person:
  assumes "assumed humanity word" "\<And>n p. assumed n p \<Longrightarrow> in_supposit n p"
    "\<not> intrinsic humanity word"
  shows "in_supposit humanity word \<and> \<not> intrinsic humanity word"
  using assms by blast

lemma one_person_excludes_two_rational_hypostases:
  fixes as_person :: "'hyp \<Rightarrow> 'person" and bearer :: "'person \<Rightarrow> 'hyp"
  assumes recovers: "\<And>h. rational h \<Longrightarrow> bearer (as_person h) = h"
    and one: "as_person h1 = as_person h2" and first: "rational h1" and second: "rational h2"
  shows "h1 = h2"
  using recovers[OF first] recovers[OF second] one by metis

lemma one_subject_subsists_in_two_natures:
  "\<exists>subsists :: unit \<Rightarrow> bool \<Rightarrow> bool.
    (\<exists>p. subsists p True \<and> subsists p False) \<and>
    (\<forall>p q. subsists p True \<longrightarrow> subsists q False \<longrightarrow> p = q) \<and>
    \<not> (\<exists>n. \<forall>m. subsists () m \<longrightarrow> m = n)"
  apply (rule exI[of _ "\<lambda>_ _. True"])
  by auto

lemma genuine_humanity_includes_animation:
  assumes "\<And>p. human p \<Longrightarrow> forms (soul p) (body p)"
    "\<And>s b. forms s b \<Longrightarrow> actualizes s b" "\<And>s b. actualizes s b \<Longrightarrow> united s b"
    "human christ"
  shows "united (soul christ) (body christ)" using assms by blast

lemma the_two_rejected_accounts:
  assumes recovers: "\<And>h. rational h \<Longrightarrow> bearer (as_person h) = h"
    and divine: "rational divine" and human_hyp: "rational human_hyp" and one: "as_person divine = as_person human_hyp"
    and species: "\<And>p. human p \<Longrightarrow> forms (soul p) (body p)"
    and actuality: "\<And>s b. forms s b \<Longrightarrow> actualizes s b"
    and unity: "\<And>s b. actualizes s b \<Longrightarrow> united s b" and humanity: "human (as_person divine)"
  shows "divine = human_hyp \<and> united (soul (as_person divine)) (body (as_person divine))"
proof (rule conjI)
  show "divine = human_hyp"
    by (rule one_person_excludes_two_rational_hypostases[where as_person=as_person and bearer=bearer and rational=rational])
       (fact recovers, fact one, fact divine, fact human_hyp)
  show "united (soul (as_person divine)) (body (as_person divine))"
    by (rule genuine_humanity_includes_animation[where human=human and forms=forms and actualizes=actualizes])
       (fact species, fact actuality, fact unity, fact humanity)
qed

lemma concordant_predicates_do_not_identify_subjects:
  "\<exists>(will :: bool \<Rightarrow> unit) (honor :: bool \<Rightarrow> unit) (name :: bool \<Rightarrow> unit)
    (dwells :: bool \<Rightarrow> bool \<Rightarrow> bool) operates_through.
    will False = will True \<and> honor False = honor True \<and> name False = name True \<and>
    dwells False True \<and> operates_through False True \<and> False \<noteq> True"
  apply (rule exI[of _ "\<lambda>_. ()"])+
  apply (rule exI[of _ "\<lambda>a b. a \<noteq> b"])+
  by simp

lemma created_reality_of_the_union:
  fixes union :: "'relation"
  assumes change: "changes humanity" and immutable: "\<not> changes divinity"
    and ground: "\<And>s. real_on union s = changes s" and human: "created_side humanity"
    and depends: "\<And>r s. real_on r s \<Longrightarrow> created_side s \<Longrightarrow> created r"
  shows "real_on union humanity \<and> \<not> real_on union divinity \<and> created union"
proof -
  have reality: "real_on union humanity" using ground[of humanity] change by simp
  have rational: "\<not> real_on union divinity" using ground[of divinity] immutable by simp
  show ?thesis using reality rational depends[OF reality human] by blast
qed

lemma reciprocal_union_directional_assumption:
  "\<exists>(takes :: bool \<Rightarrow> bool \<Rightarrow> bool) joined. takes False True \<and> \<not> takes True False \<and>
    (\<forall>a b. joined a b = joined b a) \<and> joined False True \<and> joined True False"
  apply (rule exI[of _ "\<lambda>a b. \<not> a \<and> b"])
  apply (rule exI[of _ "\<lambda>a b. a \<noteq> b"])
  by auto

lemma two_measures_of_union:
  fixes unity_of_term similarity_of_parts :: "'union \<Rightarrow> nat"
  assumes highest: "\<And>u. unity_of_term u \<le> unity_of_term inc"
    and alike: "similarity_of_parts inc < similarity_of_parts other"
  shows "unity_of_term other \<le> unity_of_term inc \<and>
    \<not> (\<forall>u. similarity_of_parts u \<le> similarity_of_parts inc)"
proof (intro conjI notI)
  show "unity_of_term other \<le> unity_of_term inc" by (rule highest)
  assume all: "\<forall>u. similarity_of_parts u \<le> similarity_of_parts inc"
  have reverse: "similarity_of_parts other \<le> similarity_of_parts inc" by (rule spec[OF all])
  from alike reverse show False by arith
qed

lemma gratis_does_not_entail_habitually_mediated:
  "\<exists>(gratuitous :: bool \<Rightarrow> bool) through_habit.
    (\<forall>e. gratuitous e) \<and> through_habit False \<and> \<not> through_habit True \<and>
    \<not> (\<forall>e. gratuitous e \<longrightarrow> through_habit e)"
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "\<lambda>e. \<not> e"])
  by auto

lemma no_prior_personal_merit:
  fixes moment :: "'act \<Rightarrow> nat"
  assumes "\<And>a. christs_act a \<Longrightarrow> union_at \<le> moment a"
    "\<And>a. merits_union a \<Longrightarrow> moment a < union_at"
  shows "\<forall>a. christs_act a \<longrightarrow> \<not> merits_union a"
  using assms by force

lemma merit_cannot_ground_the_principle_of_grace:
  fixes union :: "'ground"
  assumes trans: "\<And>a b c. prior a b \<Longrightarrow> prior b c \<Longrightarrow> prior a c"
    and irrefl: "\<And>a. \<not> prior a a" and grace: "prior union grace" and merit: "prior grace merit"
  shows "\<not> prior merit union"
proof
  assume backwards: "prior merit union"
  have "prior union merit" by (rule trans[OF grace merit])
  then have "prior union union" using backwards by (rule trans)
  with irrefl[of union] show False by contradiction
qed

lemma natural_from_birth_distinct_from_natural_by_cause:
  "\<exists>(from_birth :: bool \<Rightarrow> bool) from_human from_divine.
    (\<forall>gift. from_birth gift \<and> from_divine gift \<and> \<not> from_human gift) \<and>
    \<not> (\<forall>gift. from_birth gift \<longrightarrow> from_human gift)"
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "\<lambda>_. False"])
  apply (rule exI[of _ "\<lambda>_. True"])
  by simp

end
