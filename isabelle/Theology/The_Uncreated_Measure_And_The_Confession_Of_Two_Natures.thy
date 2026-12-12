theory The_Uncreated_Measure_And_The_Confession_Of_Two_Natures
  imports The_Truth_Of_Judgment_And_The_Two_Offices_Of_Prudence Moral_Virtue_Mean One_Divine_Object_Known_Under_Two_Aspects One_Subject_Of_The_Gospel_Predicates
begin

lemma none_of_the_three_theological_acts_can_exceed_what_is_due_to_god:
  fixes believes hopes loves short exceeds :: "'a \<Rightarrow> bool"
  assumes truth: "\<forall>a. believes a \<longrightarrow> short a" and aid: "\<forall>a. hopes a \<longrightarrow> short a"
    and goodness: "\<forall>a. loves a \<longrightarrow> short a" and order: "\<forall>a. short a \<longrightarrow> \<not> exceeds a"
  shows "\<not> (\<exists>a. (believes a \<or> hopes a \<or> loves a) \<and> exceeds a)"
proof -
  have bound: "\<forall>a. (believes a \<or> hopes a \<or> loves a) \<longrightarrow> short a" using truth aid goodness by blast
  show ?thesis by (rule the_divine_measure_admits_no_excess_in_love[where actOfCharity="\<lambda>a. believes a \<or> hopes a \<or> loves a" and fallsShort=short and exceeds=exceeds, OF bound order])
qed

lemma superiority_in_goodness_does_not_transfer_the_possibility_of_excess:
  fixes rank :: "'h \<Rightarrow> nat" and canExceed :: "'h \<Rightarrow> bool"
  assumes "rank human < rank divine" "canExceed human" "\<not> canExceed divine"
  shows "human \<noteq> divine \<and> \<not> (\<forall>x y. rank x < rank y \<longrightarrow> canExceed x \<longrightarrow> canExceed y)"
  using assms by auto

lemma a_shared_faculty_does_not_make_the_created_and_uncreated_measures_interchangeable:
  fixes species :: "'h \<Rightarrow> 's" and faculty :: "'h \<Rightarrow> 'f" and above admitsExcess :: "'h \<Rightarrow> bool"
  assumes seat: "faculty gift = faculty study" and higher: "above gift" and created: "\<not> above study"
    and criterion: "\<forall>x y. species x = species y \<longrightarrow> (above x \<longleftrightarrow> above y)" and ordinary: "admitsExcess study"
    and theological: "\<not> admitsExcess gift"
  shows "species gift \<noteq> species study \<and> \<not> (\<forall>x y. faculty x = faculty y \<longrightarrow> (admitsExcess x \<longleftrightarrow> admitsExcess y))"
proof -
  have different: "faculty gift = faculty study \<and> species gift \<noteq> species study \<and> gift \<noteq> study"
    by (rule the_same_faculty_can_be_perfected_by_two_specifically_distinct_habits[where species=species and faculty=faculty and above=above and gift=gift and study=study, OF seat higher created criterion])
  have counter: "\<not> (\<forall>x y. faculty x = faculty y \<longrightarrow> (admitsExcess x \<longleftrightarrow> admitsExcess y))"
  proof
    assume all: "\<forall>x y. faculty x=faculty y \<longrightarrow> (admitsExcess x \<longleftrightarrow> admitsExcess y)"
    from all[rule_format, of gift study] seat ordinary theological show False by simp
  qed
  show ?thesis using different counter by simp
qed

lemma hoping_beyond_ones_condition_and_failing_to_hope_within_it_have_different_witnesses:
  fixes fitting expects :: "'g \<Rightarrow> bool"
  assumes "expects undue \<and> \<not> fitting undue" "fitting due \<and> \<not> expects due"
  shows "(\<exists>g. expects g \<and> \<not> fitting g) \<and> (\<exists>g. fitting g \<and> \<not> expects g) \<and> undue \<noteq> due \<and>
    \<not> (\<forall>g. expects g \<longleftrightarrow> fitting g)" using assms by auto

lemma excluding_the_two_named_errors_alone_leaves_a_fourth_pairing_of_person_and_nature:
  fixes twoPersons twoNatures :: bool
  assumes "\<not> (twoPersons=True \<and> twoNatures=True)" "\<not> (twoPersons=False \<and> twoNatures=False)"
  shows "((twoPersons=False \<and> twoNatures=True) \<or> (twoPersons=True \<and> twoNatures=False)) \<and>
    (\<not> (twoPersons=True \<and> twoNatures=False) \<longrightarrow> twoPersons=False \<and> twoNatures=True)"
  using assms by (cases twoPersons; cases twoNatures; simp_all)

lemma confessing_one_person_excludes_a_second_distinct_rational_hypostasis:
  fixes word proposed :: "'h" and personOf :: "'h \<Rightarrow> 'p" and subjectOf :: "'p \<Rightarrow> 'h" and rational :: "'h \<Rightarrow> bool"
  assumes recovers: "\<forall>x. rational x \<longrightarrow> subjectOf (personOf x) = x" and first: "rational word" and second: "rational proposed"
    and one: "personOf word = personOf proposed"
  shows "word = proposed"
proof (rule ccontr)
  assume diff: "word \<noteq> proposed"
  have "personOf word \<noteq> personOf proposed" by (rule two_rational_hypostases_would_introduce_two_persons_into_the_confession[where word=word and second=proposed and personOf=personOf and subjectOf=subjectOf and rational=rational, OF recovers first second diff])
  with one show False by contradiction
qed

lemma progress_toward_the_divine_measure_can_improve_an_act_while_leaving_it_short_of_that_measure:
  fixes nearer :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and worth :: "'a \<Rightarrow> nat" and short excessive :: "'a \<Rightarrow> bool"
  assumes one: "nearer first middle" and two: "nearer middle later"
    and perfection: "\<forall>x y. nearer x y \<longrightarrow> worth x < worth y" and stillShort: "short later"
    and excludes: "\<forall>x. short x \<longrightarrow> \<not> excessive x"
  shows "worth first < worth later \<and> short later \<and> \<not> excessive later"
proof -
  have firstLess: "worth first < worth middle" using perfection[rule_format, OF one] .
  have laterMore: "worth middle < worth later" using perfection[rule_format, OF two] .
  have improved: "worth first < worth later" using firstLess laterMore by (rule less_trans)
  from improved stillShort excludes[rule_format, OF stillShort] show ?thesis by simp
qed

lemma understanding_two_opposed_confessions_does_not_make_both_verdicts_true_about_christ:
  fixes understands :: "'c \<Rightarrow> bool" and onePerson :: bool
  assumes both: "understands affirming \<and> understands denying" and confession: "onePerson=True"
  shows "(understands affirming \<and> understands denying) \<and> True=onePerson \<and> \<not> False=onePerson"
proof -
  have assessment: "(understands affirming \<and> understands denying) \<and> \<not> (True=onePerson \<and> False=onePerson) \<and> (True=onePerson \<or> False=onePerson)"
    by (rule jointly_understood_contraries_do_not_make_opposed_judgments_jointly_true[where grasped=understands and positive=affirming and contrary=denying and actualState=onePerson, OF both])
  from assessment confession show ?thesis by simp
qed

end
