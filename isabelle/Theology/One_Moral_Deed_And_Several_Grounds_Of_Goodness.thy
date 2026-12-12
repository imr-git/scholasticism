theory One_Moral_Deed_And_Several_Grounds_Of_Goodness
  imports Moral_Exterior Aquinas_AnalogicalNamingAndThePriorityOfItsTerms
begin

lemma a_choice_and_its_execution_can_form_one_moral_act_under_different_natural_powers:
  fixes choice performance :: "'activity"
    and faculty :: "'activity \<Rightarrow> 'power"
    and moralAct :: "'activity \<Rightarrow> 'deed"
    and directs :: "'activity \<Rightarrow> 'activity \<Rightarrow> bool"
  assumes distinct: "faculty choice \<noteq> faculty performance"
    and command: "directs choice performance"
    and unity: "(\<forall> a b. directs a b \<longrightarrow> moralAct a = moralAct b)"
  shows "(choice \<noteq> performance \<and> moralAct choice = moralAct performance) \<and> \<not> ((\<forall> a b. moralAct a = moralAct b \<longrightarrow> faculty a = faculty b))"
using assms by blast

lemma the_bitter_and_the_pleasant_medicines_distinguish_one_ground_from_two:
  fixes bitter pleasant :: "'remedy"
    and taste cure :: "'ground"
    and goodUnder :: "'remedy \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes bitterUseful: "goodUnder bitter cure"
    and soleGround: "(\<forall> g. goodUnder bitter g \<longrightarrow> g = cure)"
    and pleasantTaste: "goodUnder pleasant taste"
    and pleasantUseful: "goodUnder pleasant cure"
    and distinct: "taste \<noteq> cure"
  shows "(goodUnder bitter cure \<and> \<not> goodUnder bitter taste) \<and> ((\<exists> x y. x \<noteq> y \<and> goodUnder pleasant x \<and> goodUnder pleasant y))"
proof -
  have twice: "\<exists>x y. x \<noteq> y \<and> goodUnder pleasant x \<and> goodUnder pleasant y" by (rule independent_goodness_beside_the_end[where goodUnder=goodUnder and pleasant=taste and curative=cure and medicine=pleasant, OF pleasantTaste pleasantUseful distinct])
  show ?thesis using twice bitterUseful soleGround distinct by blast
qed

lemma different_habits_may_share_the_rectitude_of_reason_concerning_a_virtuous_end:
  fixes prudence virtue :: "'habit"
    and prudentDirection uprightAppetite :: "'task"
    and office :: "'habit \<Rightarrow> 'task"
    and reasonOfGood :: "'habit \<Rightarrow> 'measure"
  assumes means: "office prudence = prudentDirection"
    and endAct: "office virtue = uprightAppetite"
    and different: "prudentDirection \<noteq> uprightAppetite"
    and participates: "reasonOfGood virtue = reasonOfGood prudence"
  shows "(prudence \<noteq> virtue \<and> reasonOfGood virtue = reasonOfGood prudence) \<and> \<not> ((\<forall> a b. reasonOfGood a = reasonOfGood b \<longrightarrow> office a = office b))"
using means endAct different participates by metis

lemma the_health_caused_by_a_remedy_and_signified_by_a_sample_can_be_one:
  fixes medicine urine animal :: "'kind"
    and causesHealth signifiesHealth ordered :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and primaryHealth :: "'kind \<Rightarrow> 'state"
  assumes evidence: "causesHealth medicine animal \<and> signifiesHealth urine animal"
    and causalOrder: "(\<forall> x y. causesHealth x y \<longrightarrow> ordered x y)"
    and signOrder: "(\<forall> x y. signifiesHealth x y \<longrightarrow> ordered x y)"
    and reference: "(\<forall> x y. ordered x y \<longrightarrow> primaryHealth x = primaryHealth y)"
  shows "((\<exists> k. ordered medicine k \<and> ordered urine k)) \<and> primaryHealth medicine = primaryHealth urine"
proof -
 have focal: "(\<exists>k. ordered medicine k \<and> ordered urine k) \<and> ordered medicine animal" by (rule a_common_focal_term_and_a_direct_relation_are_two_patterns_of_analogy[where medicine=medicine and urine=urine and animal=animal and causesHealth=causesHealth and signifiesHealth=signifiesHealth and ordered=ordered, OF evidence causalOrder signOrder])
 show ?thesis using focal reference signOrder evidence by metis
qed

end
