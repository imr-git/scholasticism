theory Two_Human_Natures_In_One_Supposit
  imports Assuming_Person
begin

lemma equal_power_after_the_actual_incarnation_preserves_the_possibility_of_a_second_assumption:
  fixes first other :: "'nature"
    and fatherCanAdd sonCanAdd actualInSon :: "'nature \<Rightarrow> bool"
  assumes already: "actualInSon first"
    and onlyFirst: "(\<forall> n. actualInSon n \<longrightarrow> n = first)"
    and newOne: "other \<noteq> first"
    and undiminished: "fatherCanAdd other"
    and parity: "(\<forall> n. fatherCanAdd n \<longrightarrow> sonCanAdd n)"
  shows "actualInSon first \<and> ((\<exists> n. n \<noteq> first \<and> sonCanAdd n \<and> \<not> actualInSon n))"
using assms by blast

lemma unlimited_power_and_the_uncreated_personal_terminus_exclude_two_distinct_limits:
  fixes actualOrder :: "'order"
    and first :: "'nature"
    and allows :: "'order \<Rightarrow> bool"
    and held :: "'order \<Rightarrow> 'nature \<Rightarrow> bool"
    and circumscribes :: "'nature \<Rightarrow> bool"
  assumes actual: "allows actualOrder \<and> held actualOrder first"
    and power: "(\<forall> w n. allows w \<longrightarrow> held w n \<longrightarrow> (\<exists> v m. allows v \<and> held v n \<and> held v m \<and> m \<noteq> n))"
    and bounds: "(\<forall> n. circumscribes n \<longrightarrow> (\<forall> w. allows w \<longrightarrow> held w n \<longrightarrow> (\<forall> m. held w m \<longrightarrow> m = n)))"
  shows "(\<not> ((\<forall> w. allows w \<longrightarrow> held w first \<longrightarrow> (\<forall> n. held w n \<longrightarrow> n = first)))) \<and> \<not> circumscribes first"
proof -
 have capacity: "\<not> (\<forall>w. allows w \<longrightarrow> held w first \<longrightarrow> (\<forall>n. held w n \<longrightarrow> n = first))"
  by (rule one_assumed_nature_does_not_exhaust_power[where admissible=allows and already=held and actual=actualOrder and first=first, OF actual], use power in blast)
 show ?thesis using capacity bounds by blast
qed

lemma individuation_of_composites_by_their_matter_can_leave_one_preexisting_person:
  fixes first other :: "'nature"
    and word :: "'person"
    and matter :: "'nature \<Rightarrow> 'matter"
    and subject :: "'nature \<Rightarrow> 'person"
    and sameSpecies :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes species: "sameSpecies first other"
    and division: "matter first \<noteq> matter other"
    and one: "subject first = word \<and> subject other = word"
  shows "(sameSpecies first other \<and> first \<noteq> other \<and> subject first = subject other) \<and> \<not> ((\<forall> x y. sameSpecies x y \<longrightarrow> subject x = subject y \<longrightarrow> x = y))"
using assms by metis

lemma two_garments_can_ground_one_concrete_name_without_two_clothed_subjects:
  fixes wearer :: "'person"
    and first other :: "'garment"
    and wears :: "'person \<Rightarrow> 'garment \<Rightarrow> bool"
    and clothed :: "'person \<Rightarrow> bool"
  assumes two: "first \<noteq> other"
    and both: "wears wearer first \<and> wears wearer other"
    and oneBearer: "(\<forall> p g. wears p g \<longrightarrow> p = wearer)"
    and name: "(\<forall> p. clothed p \<longleftrightarrow> (\<exists> g. wears p g))"
  shows "((\<exists> x y. x \<noteq> y \<and> wears wearer x \<and> wears wearer y)) \<and> (clothed wearer \<and> (\<forall> p. clothed p \<longrightarrow> p = wearer))"
using assms by blast

lemma a_common_personal_union_to_every_part_does_not_unite_the_soul_of_one_nature_to_the_other_body:
  fixes soulA soulB bodyA bodyB :: "'part"
    and word :: "'person"
    and union :: "'part \<Rightarrow> 'person \<Rightarrow> bool"
    and forms :: "'part \<Rightarrow> 'part \<Rightarrow> bool"
  assumes distinct: "bodyA \<noteq> bodyB"
    and allParts: "union soulA word \<and> union bodyA word \<and> union soulB word \<and> union bodyB word"
    and pairs: "forms soulA bodyA \<and> forms soulB bodyB"
    and ownBody: "(\<forall> s a b. forms s a \<longrightarrow> forms s b \<longrightarrow> a = b)"
  shows "(forms soulA bodyA \<and> forms soulB bodyB \<and> \<not> forms soulA bodyB) \<and> \<not> ((\<forall> s b. union s word \<longrightarrow> union b word \<longrightarrow> forms s b))"
using assms by blast

lemma subsistence_in_two_assumed_natures_need_not_be_a_relation_of_either_assuming_the_other:
  fixes deity first other :: "'nature"
    and word :: "'person"
    and eternal subsists takes :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and acceptsNature :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes prior: "eternal word deity"
    and later: "takes word first \<and> takes word other"
    and reception: "(\<forall> p n. takes p n \<longrightarrow> subsists p n \<and> \<not> eternal p n)"
    and principle: "(\<forall> a b. acceptsnature a b \<longrightarrow> eternal word a)"
  shows "(subsists word first \<and> subsists word other \<and> deity \<noteq> first) \<and> (\<not> acceptsnature first other \<and> \<not> acceptsnature other first)"
using assms by metis

end
