theory Reason_And_The_Measure_Of_Willing
  imports Moral_Good_Will
begin

lemma a_sensible_good_can_attract_without_exhausting_the_rationally_proposed_good:
  fixes volition :: "'act"
    and universalGood :: "'good"
    and proposed actualObject :: "'act \<Rightarrow> 'good"
    and fit sensible :: "'good \<Rightarrow> bool"
    and right :: "'act \<Rightarrow> bool"
  assumes presented: "proposed volition = universalGood"
    and beyondSense: "\<not> sensible universalGood"
    and rational: "(\<forall> a. actualObject a = proposed a)"
    and criterion: "(\<forall> a. right a \<longleftrightarrow> fit (actualObject a))"
  shows "(right volition \<longleftrightarrow> fit universalGood) \<and> \<not> ((\<forall> a. sensible (proposed a)))"
proof -
  have h: "right volition \<longleftrightarrow> fit (proposed volition)" by (rule reason_presents_object_to_will[where proposed=proposed and object=actualObject and goodObject=fit and goodWill=right and a=volition, OF rational criterion])
  then show ?thesis using presented beyondSense by metis
qed

lemma prudence_about_means_can_follow_right_desire_which_itself_presupposes_apprehension_of_the_end:
  fixes apprehension appetite deliberation :: "'stage"
    and requires :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes endKnown: "requires appetite apprehension"
    and means: "requires deliberation appetite"
    and irreflexive: "(\<forall> s. \<not> requires s s)"
  shows "appetite \<noteq> apprehension \<and> deliberation \<noteq> appetite \<and> ((\<exists> s. requires deliberation s \<and> requires s apprehension))"
using assms by metis

lemma reciprocal_motion_by_will_and_reason_has_two_distinct_explanations:
  fixes intellect will :: "'faculty"
    and candidate :: "'good"
    and presents :: "'faculty \<Rightarrow> 'good \<Rightarrow> bool"
    and specifies exercises :: "'faculty \<Rightarrow> 'faculty \<Rightarrow> bool"
    and applicable :: "'faculty \<Rightarrow> bool"
  assumes presentation: "presents intellect candidate"
    and byObject: "(\<forall> f g. presents f g \<longrightarrow> specifies f will)"
    and inRange: "applicable intellect"
    and byExercise: "(\<forall> f. applicable f \<longrightarrow> exercises will f)"
    and distinct: "intellect \<noteq> will"
  shows "(specifies intellect will \<and> exercises will intellect) \<and> \<not> ((\<forall> f g. specifies f g \<longrightarrow> exercises g f \<longrightarrow> f = g))"
proof -
  have pair: "specifies intellect will \<and> exercises will intellect" by (rule intellect_specifies_will[where presents=presents and specifies=specifies and exercises=exercises and underUniversal=applicable and intellect=intellect and will=will and subordinate=intellect and object=candidate, OF presentation byObject inRange byExercise])
  then show ?thesis using distinct by blast
qed

lemma hilarys_case_of_obstinacy_requires_a_further_premise_to_cover_every_good_will:
  fixes partisan other :: "'volition"
    and obstinate submits immoderate good :: "'volition \<Rightarrow> bool"
  assumes fixed: "obstinate partisan"
    and insubordinate: "\<not> submits partisan"
    and hilary: "(\<forall> a. obstinate a \<longrightarrow> \<not> submits a \<longrightarrow> immoderate a)"
    and standard: "(\<forall> a. good a \<longrightarrow> \<not> immoderate a)"
    and otherCase: "\<not> obstinate other"
  shows "\<not> good partisan \<and> \<not> ((\<forall> a. obstinate a))"
using assms by blast

lemma a_verdict_about_obstinacy_alone_does_not_govern_every_volition:
  "\<exists>obstinate submits immoderate good :: bool \<Rightarrow> bool. (\<exists>a. obstinate a) \<and>
    (\<forall>a. obstinate a \<longrightarrow> \<not> submits a \<longrightarrow> immoderate a) \<and> (\<forall>a. good a \<longrightarrow> \<not> immoderate a) \<and>
    \<not> (\<forall>a. good a \<longrightarrow> submits a)"
  by (rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>b. \<not> b"]) auto

lemma a_will_can_have_one_immediate_measure_and_a_further_measure_from_which_the_first_derives:
  fixes will reason eternal :: "'term"
    and depends proximate :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
  assumes immediate: "proximate will reason"
    and direct: "depends will reason"
    and derivation: "depends reason eternal"
    and ordered: "(\<forall> x y z. depends x y \<longrightarrow> depends y z \<longrightarrow> depends x z)"
    and unique: "(\<forall> x y. proximate will x \<longrightarrow> proximate will y \<longrightarrow> x = y)"
    and distinct: "reason \<noteq> eternal"
  shows "depends will eternal \<and> \<not> proximate will eternal"
proof -
  have remote: "depends will eternal" by (rule eternal_law_as_remote_measure[where will=will and humanReason=reason and eternalLaw=eternal and derives=depends, OF direct derivation ordered])
  show ?thesis using remote unique immediate distinct by blast
qed

lemma a_condition_on_immediate_measures_need_not_hold_of_the_source_of_the_measure:
  fixes will reason eternal :: "'term"
    and kind :: "'term \<Rightarrow> 'kind"
    and immediate remote :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
  assumes direct: "immediate reason will"
    and sameKind: "(\<forall> x y. immediate x y \<longrightarrow> kind x = kind y)"
    and mediated: "remote eternal will"
    and different: "kind eternal \<noteq> kind will"
  shows "kind reason = kind will \<and> \<not> ((\<forall> x y. remote x y \<longrightarrow> kind x = kind y))"
using assms by blast

lemma a_divine_rule_can_be_known_in_its_effect_without_comprehension_of_it_in_god:
  fixes propositionKnown :: "'judgment"
    and natural revealed accessible comprehended :: "'judgment \<Rightarrow> bool"
  assumes manifestation: "natural propositionKnown \<or> revealed propositionKnown"
    and byNature: "(\<forall> q. natural q \<longrightarrow> accessible q)"
    and byRevelation: "(\<forall> q. revealed q \<longrightarrow> accessible q)"
    and hidden: "\<not> comprehended propositionKnown"
  shows "accessible propositionKnown \<and> \<not> ((\<forall> q. accessible q \<longrightarrow> comprehended q))"
using assms by blast

lemma an_unexecuted_desire_can_fall_under_augustines_definition_of_sin:
  fixes wish :: "'choice"
    and desire opposedToLaw sinful externallyDone :: "'choice \<Rightarrow> bool"
  assumes interior: "desire wish"
    and violation: "opposedToLaw wish"
    and augustine: "(\<forall> a. desire a \<longrightarrow> opposedToLaw a \<longrightarrow> sinful a)"
    and unexecuted: "\<not> externallyDone wish"
  shows "sinful wish \<and> \<not> ((\<forall> a. sinful a \<longrightarrow> externallyDone a))"
using assms by blast

end
