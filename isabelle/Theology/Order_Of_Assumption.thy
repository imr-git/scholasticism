theory Order_Of_Assumption
  imports Integral_Humanity Assumable_Nature
begin

lemma aptitude_of_flesh_through_its_form:
  assumes "apt b" "\<And>x. apt x \<Longrightarrow> human_flesh x"
    "\<And>x. human_flesh x \<Longrightarrow> \<exists>s. forms s x \<and> human_soul s"
    "\<And>s. human_soul s \<Longrightarrow> rational s"
  shows "\<exists>s. forms s b \<and> rational s"
  by (rule specifically_human_flesh_requires_a_rational_soul[where human_soul=human_soul and human_flesh=human_flesh])
    (use assms in blast)+

lemma mediation_at_inception_does_not_imply_continued_presence:
  "\<exists>present begins persists. begins False \<and> present False \<and>
    (\<forall>t. begins t \<longrightarrow> present t) \<and> persists True \<and> \<not> present True \<and>
    \<not> (\<forall>t. persists t \<longrightarrow> present t)"
  by (rule exI[of _ "\<lambda>t. \<not> t"], rule exI[of _ "\<lambda>t. \<not> t"], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq ex_bool_eq)

datatype human_power = Intellect | Sense

lemma a_single_soul_has_distinguishable_powers:
  "\<exists>(bearer :: human_power \<Rightarrow> unit) knows. bearer Intellect = bearer Sense \<and>
    knows Intellect \<and> \<not> knows Sense \<and> Intellect \<noteq> Sense"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>p. p = Intellect"]) simp

lemma the_angelic_objection_does_not_deny_intellectual_dignity:
  assumes "reaches Human" "needs_repair Human" "\<not> reaches Irrational" "\<not> needs_repair Angelic"
    "reaches Angelic"
  shows "reaches Angelic \<and> \<not> (reaches Angelic \<and> needs_repair Angelic)"
  using only_human_nature_meets_both_conditions[OF assms(1-4)] assms(5) by auto

lemma neither_branch_allows_preexistence:
  assumes "earlier \<Longrightarrow> united \<Longrightarrow> False" "earlier \<Longrightarrow> \<not> united \<Longrightarrow> independent"
    "independent \<Longrightarrow> survives \<or> lost" "survives \<Longrightarrow> two" "\<not> two" "\<not> lost"
  shows "\<not> earlier" using assms by blast

lemma an_earlier_believer_can_receive_from_a_promised_incarnation:
  "\<exists>purposed faithful justified incarnate. (\<forall>t. purposed t) \<and>
    (\<forall>t. purposed t \<longrightarrow> faithful t \<longrightarrow> justified t) \<and>
    faithful False \<and> justified False \<and> \<not> incarnate False \<and> incarnate True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"],
    rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"]) simp

lemma neither_part_precedes_the_other:
  fixes body_time soul_time :: nat
  assumes "\<not> body_time < soul_time" "\<not> soul_time < body_time"
  shows "body_time = soul_time" using assms by arith

lemma matter_in_potency_can_precede_completion:
  "\<exists>matter informed human_flesh. matter False \<and> \<not> human_flesh False \<and>
    (\<forall>t. human_flesh t = (matter t \<and> informed t)) \<and> human_flesh True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. t"]) simp

datatype whole_or_part = Whole | Part

lemma the_whole_in_intention_and_parts_in_execution:
  "\<exists>(intention :: whole_or_part \<Rightarrow> nat) (operation :: whole_or_part \<Rightarrow> nat)
    (instant :: whole_or_part \<Rightarrow> nat). intention Whole < intention Part \<and>
    operation Part < operation Whole \<and> instant Whole = instant Part \<and>
    \<not> (\<forall>x y. intention x < intention y \<longrightarrow> instant x < instant y)"
  apply (rule exI[of _ "\<lambda>x. if x = Whole then 0 else 1"])
  apply (rule exI[of _ "\<lambda>x. if x = Part then 0 else 1"])
  apply (rule exI[of _ "\<lambda>_. 0"])
  by (simp, metis whole_or_part.distinct(1))

lemma grace_as_term_and_as_consequence_cannot_mediate:
  assumes irr: "\<And>x. \<not> prior x x" and transitive: "\<And>x y z. prior x y \<Longrightarrow> prior y z \<Longrightarrow> prior x z"
    and identity: "union_grace = result" and effect: "prior result habit"
  shows "\<not> prior union_grace result \<and> \<not> prior habit result" using assms by metis

lemma forming_the_instrument_does_not_make_one_a_formal_medium:
  "\<exists>moves informs. moves False True \<and> \<not> informs False True \<and>
    \<not> (\<forall>x y. moves x y \<longrightarrow> informs x y)"
  by (rule exI[of _ "\<lambda>x y. \<not> x \<and> y"], rule exI[of _ "\<lambda>_ _. False"]) auto

lemma immediate_causation_and_mediated_aptitude:
  assumes "being" "apt \<Longrightarrow> alive" shows "being \<and> (\<not> alive \<longrightarrow> \<not> apt)" using assms by blast

lemma rank_in_dignity_and_material_individuation:
  "\<exists>(dignity :: bool \<Rightarrow> nat) (individuates :: bool \<Rightarrow> nat).
    dignity False < dignity True \<and> individuates True < individuates False"
  by (rule exI[of _ "\<lambda>s. if s then 1 else 0"], rule exI[of _ "\<lambda>s. if s then 0 else 1"]) simp

lemma essence_presupposed_in_every_exercise:
  assumes "\<And>s p. exercises s p \<Longrightarrow> has_soul s" "exercises subject Intellect"
  shows "has_soul subject \<and> (\<forall>s. \<not> has_soul s \<longrightarrow> \<not> exercises s Sense)" using assms by blast

lemma dignity_does_not_fix_an_earlier_date:
  "\<exists>(excellence :: bool \<Rightarrow> nat) (birth :: bool \<Rightarrow> nat).
    excellence False < excellence True \<and> birth False < birth True \<and>
    \<not> (\<forall>a b. excellence a < excellence b \<longrightarrow> birth b \<le> birth a)"
  by (rule exI[of _ "\<lambda>s. if s then 1 else 0"], rule exI[of _ "\<lambda>s. if s then 1 else 0"]) (simp add: all_bool_eq)

lemma likeness_in_perfection_and_likeness_in_simplicity:
  "\<exists>(complete :: whole_or_part \<Rightarrow> nat) (simple :: whole_or_part \<Rightarrow> nat).
    complete Part < complete Whole \<and> simple Whole < simple Part"
  by (rule exI[of _ "\<lambda>x. if x = Whole then 1 else 0"],
    rule exI[of _ "\<lambda>x. if x = Whole then 0 else 1"]) simp

lemma habitual_operation_differs_from_personal_subsistence:
  "\<exists>subsists has_habit operates. (\<forall>s. subsists s) \<and> (\<forall>s. operates s \<longrightarrow> has_habit s) \<and>
    operates True \<and> \<not> has_habit False \<and> \<not> (\<forall>s. subsists s \<longrightarrow> has_habit s)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. t"]) (simp add: all_bool_eq)

end
