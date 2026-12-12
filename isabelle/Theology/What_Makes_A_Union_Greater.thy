theory What_Makes_A_Union_Greater
  imports Personal_Union
begin

lemma the_unit_that_enters_a_number_cannot_supply_the_measure_of_subsistent_unity:
  fixes unit divine human :: "'thing"
    and partOfNumber selfSubsistent receivedIn :: "'thing \<Rightarrow> bool"
    and joinedTo :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes arithmetic: "partOfNumber unit \<and> receivedIn unit"
    and selfStanding: "selfSubsistent divine"
    and whole: "(\<forall> x. selfSubsistent x \<longrightarrow> \<not> partOfNumber x \<and> \<not> receivedIn x)"
    and assumption: "joinedTo human divine"
    and nature: "human \<noteq> divine"
  shows "unit \<noteq> divine \<and> \<not> receivedIn divine \<and> \<not> ((\<forall> x y. joinedTo x y \<longrightarrow> x = y))"
using assms by metis

lemma greatest_distance_of_the_natures_cannot_reverse_the_order_of_personal_termini:
  fixes inc other :: "'union"
    and strength likeness :: "'union \<Rightarrow> nat"
  assumes highest: "(\<forall> u. strength u \<le> strength inc)"
    and nearer: "likeness inc < likeness other"
  shows "(strength other \<le> strength inc \<and> likeness inc < likeness other) \<and> \<not> ((\<forall> u. likeness u \<le> likeness inc))"
proof -
  have base: "strength other \<le> strength inc \<and> \<not> (\<forall>u. likeness u \<le> likeness inc)"
    by (rule two_measures_of_union[where inc=inc and other=other and unity_of_term=strength and similarity_of_parts=likeness]; use assms in blast)
  then show ?thesis using nearer by blast
qed

lemma counting_unity_of_species_and_person_together_does_not_rank_the_two_unions:
  fixes inc composite :: "'union"
    and onePerson oneSpecies :: "'union \<Rightarrow> bool"
    and strength :: "'union \<Rightarrow> nat"
  assumes human: "onePerson composite \<and> oneSpecies composite"
    and incarnate: "onePerson inc \<and> \<not> oneSpecies inc"
    and supremacy: "strength composite < strength inc"
  shows "(onePerson composite \<and> onePerson inc) \<and> \<not> ((\<forall> x y. oneSpecies x \<longrightarrow> \<not> oneSpecies y \<longrightarrow> strength y \<le> strength x))"
using assms by (metis not_less)

lemma the_contrary_argument_would_place_another_unity_strictly_above_an_already_greatest_one:
  fixes inc essence :: "'unity"
    and rank :: "'unity \<Rightarrow> nat"
  assumes highest: "(\<forall> x. rank x \<le> rank essence)"
  shows "\<not> (rank essence < rank inc)"
using highest by (meson not_less)

lemma two_titles_can_name_the_same_person_while_two_distinct_persons_have_one_essence:
  fixes man son father :: "'person"
    and essence :: "'person \<Rightarrow> 'essence"
  assumes oneSubject: "man = son"
    and distinct: "son \<noteq> father"
    and oneSpecies: "essence son = essence father"
  shows "(man = son \<and> man \<noteq> father) \<and> essence man = essence father \<and> \<not> ((\<forall> x y. essence x = essence y \<longrightarrow> x = y))"
using assms by metis

end
