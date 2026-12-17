theory The_One_Who_Takes_The_Servants_Form
  imports Assuming_Person Lombard_Hypostasis_And_Nature_Arguments
begin

lemma the_first_objection_requires_that_what_is_taken_enlarge_the_one_who_takes_it:
  fixes word :: "'person"
    and human :: "'nature"
    and takesNature enlarges :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes perfection: "(\<forall> n. \<not> enlarges word n)"
    and addition: "(\<forall> p n. takesnature p n \<longrightarrow> enlarges p n)"
  shows "\<not> takesnature word human"
using assms by blast

lemma in_adoption_a_real_union_can_perfect_the_recipient_without_adding_to_god:
  fixes god adopted :: "'subject"
    and united :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and perfectedByUnion :: "'subject \<Rightarrow> bool"
  assumes adoption: "united adopted god"
    and gift: "perfectedByUnion adopted"
    and infinity: "\<not> perfectedByUnion god"
  shows "((\<exists> x y. united x y \<and> perfectedByUnion x \<and> \<not> perfectedByUnion y)) \<and> \<not> ((\<forall> x y. united x y \<longrightarrow> perfectedByUnion y))"
using assms by blast

lemma incommunicability_of_one_subject_allows_two_distinct_natures_to_be_predicated_of_him:
  fixes word :: "'person"
    and human divine :: "'nature"
    and denoted :: "'person \<Rightarrow> bool"
    and subsistsIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes name: "denoted word"
    and personal: "(\<forall> p. denoted p \<longrightarrow> p = word)"
    and humanity: "subsistsIn word human"
    and divinity: "subsistsIn word divine"
    and distinct: "human \<noteq> divine"
  shows "((\<forall> p q. denoted p \<longrightarrow> denoted q \<longrightarrow> p = q)) \<and> ((\<exists> p n m. denoted p \<and> subsistsIn p n \<and> subsistsIn p m \<and> n \<noteq> m))"
using assms by blast

lemma the_earlier_existence_of_the_son_limits_what_his_humanity_can_constitute:
  fixes prior incarnate :: "'state"
    and existsAsSon hasHumanity isMan :: "'state \<Rightarrow> bool"
  assumes eternalSon: "existsAsSon prior"
    and priorToAssumption: "\<not> hasHumanity prior"
    and nowHuman: "hasHumanity incarnate"
    and denomination: "(\<forall> t. isMan t \<longleftrightarrow> hasHumanity t)"
  shows "\<not> ((\<forall> t. existsAsSon t \<longrightarrow> hasHumanity t)) \<and> (isMan incarnate \<and> \<not> isMan prior)"
using assms by blast

lemma the_servants_form_is_assumed_by_the_person_paul_calls_the_son:
  fixes servant :: "'nature"
    and son :: "'person"
    and divinePerson :: "'person \<Rightarrow> bool"
    and borneBy :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and taken :: "'nature \<Rightarrow> bool"
  assumes begotten: "divinePerson son"
    and form: "taken servant"
    and recipient: "borneBy servant son"
    and personal: "(\<forall> p. borneBy servant p \<longrightarrow> p = son)"
  shows "((\<exists> p n. divinePerson p \<and> taken n \<and> borneBy n p)) \<and> \<not> ((\<exists> p. p \<noteq> son \<and> borneBy servant p))"
proof -
  have witness: "(\<exists>n. taken n \<and> borneBy n son) \<and> \<not> (\<exists>p. p \<noteq> son \<and> borneBy servant p)"
    by (rule concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person[where human=servant and word=son and assumed=taken and borneBy=borneBy, OF form recipient personal])
  then show ?thesis using begotten by blast
qed

lemma the_objection_from_dignity_transfers_communicability_to_every_terminus_of_assumption:
  fixes word :: "'person"
    and human :: "'nature"
    and receivesInSelf :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and predicatedOfSeveral :: "'person \<Rightarrow> bool"
  assumes incommunicable: "\<not> predicatedOfSeveral word"
    and dignityAnalogy: "(\<forall> p n. receivesInSelf p n \<longrightarrow> predicatedOfSeveral p)"
  shows "\<not> receivesInSelf word human"
using assms by blast

lemma the_objection_from_constitution_needs_the_assumed_nature_to_be_a_cause_of_the_agents_own_being:
  fixes person :: "'person"
    and human :: "'nature"
    and takesNature actsOn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and causeOfBeing :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
  assumes act: "(\<forall> p n. takesnature p n \<longrightarrow> actsOn p n)"
    and effectRule: "(\<forall> p n. causeOfBeing n p \<longrightarrow> \<not> actsOn p n)"
  shows "causeOfBeing human person \<longrightarrow> \<not> takesnature person human"
using assms by blast

end
