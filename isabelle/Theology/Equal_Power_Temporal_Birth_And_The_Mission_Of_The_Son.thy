theory Equal_Power_Temporal_Birth_And_The_Mission_Of_The_Son
  imports Lombard_Assumption_And_Complete_Humanity_Arguments Assuming_Person Adoption_And_The_Natural_Son
begin

lemma the_actual_birth_in_the_son_leaves_an_unrealized_personal_possibility:
 fixes humanity :: "'n" and possibleOrder :: "'w \<Rightarrow> bool"
 and effects :: "'w \<Rightarrow> divine_person \<Rightarrow> divine_person \<Rightarrow> 'n \<Rightarrow> bool" and personal incarnate :: "divine_person \<Rightarrow> bool"
 assumes commonCharacter: "\<forall>p. personal p"
 and indifference: "\<forall>p. personal p \<longrightarrow> (\<exists>w. possibleOrder w \<and> (\<forall>a. effects w a p humanity))"
 and actual: "incarnate divine_person.Son" and onlySon: "\<forall>p. incarnate p \<longrightarrow> p = divine_person.Son"
 shows "(\<forall>p. \<exists>w. possibleOrder w \<and> takes_to_self (effects w) p humanity) \<and>
  (\<exists>p. (\<exists>w. possibleOrder w \<and> takes_to_self (effects w) p humanity) \<and> \<not> incarnate p)"
proof -
 let ?can = "\<lambda>p. \<exists>w. possibleOrder w \<and> takes_to_self (effects w) p humanity"
 have allCan: "\<forall>p. ?can p" by (rule each_person_can_be_the_terminus[where n=humanity and effects=effects and permitted=possibleOrder and personal=personal]) (use commonCharacter indifference in auto)
 have cap: "?can divine_person.Father" using allCan by (rule spec)
 have h: "incarnate divine_person.Son \<and> (\<exists>p. ?can p \<and> \<not> incarnate p)"
   by (rule one_filial_subject_by_both_births_is_compatible_with_another_possible_incarnation[where eternalSon=divine_person.Son and child=divine_person.Son and father=divine_person.Father and incarnate=incarnate and possible="?can"]) (use actual onlySon cap in auto)
 show ?thesis using allCan h by blast
qed

lemma a_temporal_name_of_sonship_in_the_supposition_does_not_constitute_eternal_filiation:
  fixes father :: "'person"
    and bornInTime childOfWoman eternalSon :: "'person \<Rightarrow> bool"
  assumes supposition: "bornInTime father"
    and humanBirth: "(\<forall> p. bornInTime p \<longrightarrow> childOfWoman p)"
    and property: "\<not> eternalSon father"
  shows "(childOfWoman father \<and> \<not> eternalSon father) \<and> \<not> ((\<forall> p. childOfWoman p \<longrightarrow> eternalSon p))"
using assms by blast

lemma source_exemplar_and_gift_distinguish_the_personal_relations_in_the_same_adoption:
  fixes father son spirit :: "'person"
    and gift :: "'effect"
    and works source exemplar imprint :: "'person \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes common: "(\<forall> p. (p = father \<or> p = son \<or> p = spirit) \<longrightarrow> works p gift)"
    and origin: "source father gift"
    and imageOfSon: "exemplar son gift"
    and spiritGift: "imprint spirit gift"
    and difference: "father \<noteq> son"
  shows "(source father gift \<and> exemplar son gift \<and> imprint spirit gift) \<and> (works father gift \<and> works son gift \<and> works spirit gift) \<and> \<not> ((\<forall> p. works p gift \<longrightarrow> p = son))"
proof -
 note roles = appropriating_source_exemplar_and_impression_preserves_the_common_effect[where father=father and son=son and spirit=spirit and benefit=gift and works=works and author=source and exemplar=exemplar and imprints=imprint, OF common origin imageOfSon spiritGift difference]
 show ?thesis using roles common difference by blast
qed

lemma a_visible_temporal_birth_is_insufficient_for_mission_without_an_eternal_origin:
  fixes father son :: "'person"
    and temporalBirth manifested fromAnother sent :: "'person \<Rightarrow> bool"
  assumes suppose: "temporalBirth father"
    and reveals: "(\<forall> p. temporalBirth p \<longrightarrow> manifested p)"
    and unbegotten: "\<not> fromAnother father"
    and relation: "(\<forall> p. sent p \<longrightarrow> fromAnother p)"
    and sonSent: "sent son"
  shows "(temporalBirth father \<and> \<not> sent father) \<and> son \<noteq> father \<and> \<not> ((\<forall> p. temporalBirth p \<longrightarrow> sent p))"
proof -
 have h: "(\<exists>p. manifested p \<and> \<not> sent p) \<and> son \<noteq> father"
   by (rule visible_manifestation_of_the_father_does_not_make_him_the_one_sent[where father=father and son=son and known=manifested and fromAnother=fromAnother and sent=sent]) (use reveals suppose unbegotten relation sonSent in auto)
 show ?thesis using h suppose unbegotten relation by blast
qed

end
