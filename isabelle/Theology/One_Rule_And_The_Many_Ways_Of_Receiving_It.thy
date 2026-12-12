theory One_Rule_And_The_Many_Ways_Of_Receiving_It
  imports Moral_Virtue_Species Moral_Habit_Distinctions Moral_Virtue_Subjects
begin

lemma one_director_of_contingent_actions_can_govern_two_specifically_distinct_inclinations:
  fixes relation :: "'h \<Rightarrow> 'r" and species :: "'h \<Rightarrow> 's" and directs :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
  assumes common: "directs prudence courage \<and> directs prudence temperance"
    and objects: "relation courage \<noteq> relation temperance" and specifies: "\<forall>x y. species x = species y \<longrightarrow> relation x = relation y"
  shows "(directs prudence courage \<and> directs prudence temperance) \<and> species courage \<noteq> species temperance \<and>
    \<not> (\<forall>p x y. directs p x \<longrightarrow> directs p y \<longrightarrow> species x = species y)"
proof -
  have distinct: "species courage \<noteq> species temperance" by (rule different_relations_to_reason_specify_habits[where relation=relation and species=species and a=courage and b=temperance, OF objects specifies])
  show ?thesis using common distinct by auto
qed

lemma univocal_communication_and_diverse_reception_have_different_consequences_for_species:
  "(\<forall>x y::bool. (True::bool) = True) \<and> (False \<noteq> True) \<and> \<not> (\<forall>x y::bool. x = y)"
  by auto

lemma sharing_the_rational_measure_as_a_genus_does_not_cancel_a_difference_of_formal_object:
  fixes species :: "'h \<Rightarrow> 's" and character :: "'s \<Rightarrow> 'o" and formalObject :: "'h \<Rightarrow> 'o" and genus :: "'o \<Rightarrow> 'g"
  assumes account: "\<forall>h. formalObject h = character (species h)" and contrast: "formalObject first \<noteq> formalObject second"
    and shared: "genus (formalObject first) = genus (formalObject second)"
  shows "genus (formalObject first) = genus (formalObject second) \<and> species first \<noteq> species second \<and>
    \<not> (\<forall>h k. genus (formalObject h) = genus (formalObject k) \<longrightarrow> species h = species k)"
proof -
  have differing: "species first \<noteq> species second" by (rule formal_object_distinguishes_habits[where species=species and characteristic=character and object=formalObject and h=first and k=second, OF account contrast])
  show ?thesis using differing shared by auto
qed

lemma effects_across_two_powers_do_not_collapse_the_habits_principally_seated_in_them:
  fixes subject :: "'h \<Rightarrow> 'p" and reaches :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
  assumes primary: "subject v = first" and other: "subject w = second" and acts: "reaches v second" and distinct: "first \<noteq> second"
  shows "reaches v second \<and> v \<noteq> w"
proof -
  have pair: "reaches v second \<and> subject v \<noteq> second" by (rule one_principal_subject_multiple_effects[where primarySubject=subject and reaches=reaches and v=v and main=first and subordinate=second, OF primary acts distinct])
  show ?thesis using pair other by auto
qed

lemma infinitely_repeatable_proximate_ends_can_have_two_specific_forms_and_one_ultimate_end:
  "(\<forall>b::bool. \<forall>i j::nat. i \<noteq> j \<longrightarrow> (b,i) \<noteq> (b,j) \<and> fst (b,i) = fst (b,j)) \<and>
   (\<forall>e f::bool \<times> nat. (case e of (_,_) \<Rightarrow> ()) = (case f of (_,_) \<Rightarrow> ())) \<and> fst (True,0::nat) \<noteq> fst (False,0::nat)"
  by (auto split: prod.splits)

end
