theory One_Subject_Of_The_Gospel_Predicates
  imports Lombard_Three_Incarnation_Accounts_Arguments Personal_Union
begin

lemma different_principles_of_miracle_and_suffering_need_not_supply_different_agents:
  fixes miracle suffering :: "'event"
    and divine human :: "'nature"
    and word :: "'subject"
    and ground :: "'event \<Rightarrow> 'nature"
    and subjectOf :: "'event \<Rightarrow> 'subject"
  assumes miraculous: "ground miracle = divine"
    and passible: "ground suffering = human"
    and difference: "divine \<noteq> human"
    and sameSon: "subjectOf miracle = word \<and> subjectOf suffering = word"
  shows "(ground miracle \<noteq> ground suffering \<and> subjectOf miracle = subjectOf suffering) \<and> \<not> ((\<forall> a b. ground a \<noteq> ground b \<longrightarrow> subjectOf a \<noteq> subjectOf b))"
using assms by metis

lemma the_incarnate_and_the_trinitarian_uses_of_other_distinguish_different_arguments:
  fixes father son :: "'person"
    and divine human :: "'essence"
  assumes persons: "father \<noteq> son"
    and natures: "divine \<noteq> human"
  shows "((son, divine) \<noteq> (son, human) \<and> (father, divine) \<noteq> (son, divine)) \<and> (fst (son, divine) = fst (son, human) \<and> snd (father, divine) = snd (son, divine))"
using assms by simp

lemma two_rational_hypostases_would_introduce_two_persons_into_the_confession:
  fixes word second :: "'hypostasis"
    and personOf :: "'hypostasis \<Rightarrow> 'person"
    and subjectOf :: "'person \<Rightarrow> 'hypostasis"
    and rational :: "'hypostasis \<Rightarrow> bool"
  assumes recovers: "(\<forall> h. rational h \<longrightarrow> subjectOf (personOf h) = h)"
    and firstR: "rational word"
    and secondR: "rational second"
    and distinct: "word \<noteq> second"
  shows "personOf word \<noteq> personOf second"
proof
  assume eq: "personOf word = personOf second"
  have "word = second" by (rule one_person_excludes_two_rational_hypostases[where as_person=personOf and bearer=subjectOf and rational=rational]; use assms eq in blast)
  with distinct show False by blast
qed

lemma common_dignity_and_authority_can_leave_two_subsistences:
  "\<exists>(honor :: bool \<Rightarrow> unit) (authority :: bool \<Rightarrow> unit).
      honor True = honor False \<and> authority True = authority False \<and> True \<noteq> False"
  by auto

lemma assigning_the_passion_to_another_subject_divides_the_gospel_predications:
  fixes birth suffering cross burial :: "'event"
    and word :: "'hypostasis"
    and who :: "'event \<Rightarrow> 'hypostasis"
    and earthly :: "'event \<Rightarrow> bool"
  assumes gospel: "earthly birth \<and> earthly suffering \<and> earthly cross \<and> earthly burial"
    and attribution: "(\<forall> e. earthly e \<longrightarrow> who e = word)"
  shows "(who birth = who burial \<and> who suffering = who cross) \<and> \<not> ((\<exists> h. h \<noteq> word \<and> who suffering = h))"
using assms by metis

lemma particularity_of_a_hand_or_of_the_assumed_humanity_does_not_give_separate_subsistence:
  fixes hand humanity :: "'individual"
    and particular completeInItself inAnother hypostasis :: "'individual \<Rightarrow> bool"
  assumes limb: "particular hand \<and> inAnother hand"
    and assumed: "particular humanity \<and> inAnother humanity"
    and whole: "(\<forall> x. inAnother x \<longrightarrow> \<not> completeInItself x)"
    and boethius: "(\<forall> x. hypostasis x \<longrightarrow> completeInItself x)"
  shows "(\<not> hypostasis hand \<and> \<not> hypostasis humanity) \<and> \<not> ((\<forall> x. particular x \<longrightarrow> hypostasis x))"
using assms by blast

lemma the_assumed_specific_form_classifies_the_one_who_bears_it:
  fixes word :: "'subject"
    and humanity :: "'nature"
    and hasAssumed :: "'subject \<Rightarrow> 'nature \<Rightarrow> bool"
    and humanForm :: "'nature \<Rightarrow> bool"
    and accordingToHumanity byOwnHypostasis :: "'subject \<Rightarrow> bool"
  assumes incarnate: "hasAssumed word humanity"
    and species: "humanForm humanity"
    and formRule: "(\<forall> x n. hasAssumed x n \<longrightarrow> humanForm n \<longrightarrow> accordingToHumanity x)"
    and transcendent: "\<not> byOwnHypostasis word"
  shows "(accordingToHumanity word \<and> \<not> byOwnHypostasis word) \<and> \<not> ((\<forall> x. accordingToHumanity x \<longrightarrow> byOwnHypostasis x))"
using assms by blast

lemma the_two_augustinian_passages_allow_different_comparisons_of_the_same_son:
  fixes divine human :: "'nature"
    and son father :: "'person"
    and equalAs lessAs :: "'person \<Rightarrow> 'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and preachedSon :: "'nature \<Rightarrow> 'person"
  assumes equality: "equalAs son father divine"
    and humility: "lessAs son father human"
    and strict: "(\<forall> n. lessAs son father n \<longrightarrow> \<not> equalAs son father n)"
    and oneSon: "preachedSon divine = son \<and> preachedSon human = son"
  shows "(divine \<noteq> human \<and> preachedSon divine = preachedSon human) \<and> ((\<exists> p. equalAs p father divine \<and> lessAs p father human))"
proof -
  have h: "divine \<noteq> human \<and> (\<exists>p. equalAs p father divine \<and> lessAs p father human)"
    by (rule the_sons_equality_and_inferiority_are_indexed_to_distinct_natures[where son=son and father=father and divine=divine and human=human and lessAs=lessAs and equalAs=equalAs, OF equality humility strict])
  with oneSon show ?thesis by metis
qed

end
