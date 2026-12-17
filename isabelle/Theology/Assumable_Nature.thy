theory Assumable_Nature
  imports Aquinas_AngelicEnd Personal_Union
begin

datatype created_kind = Irrational | Angelic | Human

lemma only_human_nature_meets_both_conditions:
  assumes "reaches Human" "needs_repair Human" "\<not> reaches Irrational" "\<not> needs_repair Angelic"
  shows "\<forall>k. (reaches k \<and> needs_repair k) = (k = Human)"
proof
  fix k show "(reaches k \<and> needs_repair k) = (k = Human)" using assms by (cases k) simp_all
qed

lemma the_angelic_objection_depends_on_the_fixed_end:
  assumes choice: "bad a first" and time: "subsequent first later"
    and fixed: "\<forall>x t u. bad x t \<longrightarrow> subsequent t u \<longrightarrow> bad x u"
    and remedy: "\<And>x t. healed x t \<Longrightarrow> \<not> bad x t"
  shows "\<not> healed a later"
  using a_fixed_angelic_choice_and_later_obstinacy[OF choice time fixed] remedy by blast

lemma a_distinct_preexistent_person_is_not_assumed:
  assumes recover: "\<And>h. rational h \<Longrightarrow> bearer (as_person h) = h"
    and word: "rational w" and other: "rational h" and distinct: "w \<noteq> h"
    and preserves: "is_assumed \<Longrightarrow> survives"
    and one: "survives \<Longrightarrow> as_person w = as_person h"
  shows "\<not> is_assumed"
proof
  assume is_assumed
  hence same_person: "as_person w = as_person h" using preserves one by blast
  have "w = h" by (rule one_person_excludes_two_rational_hypostases[where as_person=as_person and bearer=bearer and rational=rational, OF recover same_person word other])
  thus False using distinct by simp
qed

lemma preventing_subsistence_is_not_destroying_a_person:
  "\<exists>own. (\<forall>t. \<not> own True t) \<and> own False True \<and> \<not> (own True False \<and> \<not> own True True)"
  apply (rule exI[of _ "\<lambda>united t. \<not> united \<and> t"]) by simp

lemma concrete_predication_and_the_object_of_assumption:
  assumes "assumes_nature word human" "\<And>p n. assumes_nature p n \<Longrightarrow> has p n"
    "\<And>p. has p human \<Longrightarrow> man p" "has_term word"
    "\<And>p. preobject p \<Longrightarrow> \<not> has_term p"
  shows "man word \<and> \<not> preobject word" using assms by blast

lemma a_separate_universal_fails_each_test:
  assumes "separate \<Longrightarrow> \<not> individual" "separate \<Longrightarrow> \<not> merits" "separate \<Longrightarrow> \<not> visible"
  shows "(individual \<longrightarrow> \<not> separate) \<and> (merits \<longrightarrow> \<not> separate) \<and> (visible \<longrightarrow> \<not> separate)"
  using assms by blast

lemma a_universal_cause_can_be_an_individual:
  "\<exists>(cause :: bool \<Rightarrow> bool \<Rightarrow> bool) universal_type. (\<forall>p. cause True p) \<and> \<not> universal_type True"
  apply (rule exI[of _ "\<lambda>c _. c"])
  apply (rule exI[of _ "\<lambda>c. \<not> c"])
  by simp

lemma distinct_human_subjects_exclude_universal_personal_assumption:
  assumes "\<exists>a b. human a \<and> human b \<and> a \<noteq> b" "\<And>h. assumed h \<Longrightarrow> h = word"
  shows "\<not> (\<forall>h. human h \<longrightarrow> assumed h)" using assms by metis

lemma the_victor_can_come_from_the_defeated_lineage:
  assumes "defeated (line adam)" "line christ = line adam" "wins christ"
    "\<And>p. wins p \<Longrightarrow> restored (line p)" "fault adam" "\<not> fault christ"
  shows "defeated (line christ) \<and> restored (line adam) \<and> christ \<noteq> adam" using assms by metis

lemma two_ways_to_be_present_to_an_intellect:
  assumes "\<And>t. present t"
  shows "\<not> (\<not> present False \<and> present True) \<and>
    (\<exists>represents occurs. represents True \<and> \<not> occurs True)"
proof (intro conjI)
  show "\<not> (\<not> present False \<and> present True)" using assms by blast
  show "\<exists>represents occurs. represents True \<and> \<not> occurs True"
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp
qed

lemma a_fitting_lineage_does_not_exhaust_possible_origins:
  "\<exists>possible satisfies_for. possible False \<and> possible True \<and> satisfies_for True \<and> \<not> satisfies_for False"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>x. x"]) simp

end
