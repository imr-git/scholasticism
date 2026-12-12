theory The_Common_Work_And_Its_Different_Terms_In_Union_And_Adoption
  imports Lombard_Hypostasis_And_Nature_Arguments Assuming_Person Adoption_And_Predestination
begin

lemma augustines_undivided_work_can_form_the_humanity_with_a_single_personal_term:
  "\<exists>f :: divine_person \<Rightarrow> divine_person \<Rightarrow> unit \<Rightarrow> bool. (\<forall>p. f p Son ()) \<and> (\<forall>p. takes_to_self f p () \<longleftrightarrow> p = Son) \<and>
     (\<exists>p. f p Son () \<and> \<not> takes_to_self f p ())"
proof -
  obtain f where shared: "\<forall>a t. f a t () = (t = Son)" and proper: "\<forall>p. takes_to_self f p () = (p = Son)"
    and works: "f Father Son ()" and different: "\<not> takes_to_self f Father ()"
    using common_operation_entails_no_common_terminus by (elim exE conjE)
  have common: "\<forall>p. f p Son ()" using shared by simp
  have witness: "\<exists>p. f p Son () \<and> \<not> takes_to_self f p ()" using works different by (intro exI[of _ Father]) simp
  show ?thesis by (intro exI[of _ f] conjI common proper witness)
qed

lemma the_whole_deity_of_the_word_and_the_complete_number_of_divine_persons_have_different_scopes:
  fixes father son :: "'person"
    and deity :: "'essence"
    and possesses unitedHere :: "'person \<Rightarrow> 'essence \<Rightarrow> bool"
    and inDeity :: "'perfection \<Rightarrow> bool"
    and possessesPerfection :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes common: "(\<forall> p. possesses p deity)"
    and inWord: "unitedHere son deity"
    and onlyWord: "(\<forall> p. unitedHere p deity \<longrightarrow> p = son)"
    and distinct: "father \<noteq> son"
    and fullness: "(\<forall> p x. possesses p deity \<longrightarrow> inDeity x \<longrightarrow> possessesPerfection p x)"
  shows "((\<forall> x. inDeity x \<longrightarrow> possessesPerfection son x)) \<and> ((\<exists> p. possesses p deity \<and> unitedHere p deity)) \<and> \<not> ((\<forall> p. possesses p deity \<longrightarrow> unitedHere p deity))"
proof -
  have h: "(\<exists>p. possesses p deity \<and> unitedHere p deity) \<and> \<not> (\<forall>p. possesses p deity \<longrightarrow> unitedHere p deity)" by (rule the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis[where father=father and son=son and deity=deity and hasNature=possesses and unitedHere=unitedHere, OF common inWord onlyWord distinct])
  show ?thesis using h common fullness by blast
qed

lemma common_adoptive_action_and_a_unique_personal_union_can_belong_to_the_same_three_agents:
  fixes father son spirit :: "'person"
    and adoption :: "'effect"
    and works :: "'person \<Rightarrow> 'effect \<Rightarrow> bool"
    and begets incarnate :: "'person \<Rightarrow> bool"
  assumes sharedSon: "works father = works son"
    and sharedSpirit: "works father = works spirit"
    and createdEffect: "works father adoption"
    and paternity: "begets father"
    and filiation: "\<not> begets son"
    and inWord: "incarnate son"
    and personalTerm: "(\<forall> p. incarnate p \<longrightarrow> p = son)"
  shows "(works father adoption \<and> works son adoption \<and> works spirit adoption) \<and> incarnate son \<and> \<not> incarnate father"
proof -
  have h: "(works father adoption \<and> works son adoption \<and> works spirit adoption) \<and> father \<noteq> son" by (rule adoption_as_a_created_effect_is_common_to_the_three[where father=father and son=son and spirit=spirit and adoption=adoption and works=works and generates=begets, OF sharedSon sharedSpirit createdEffect paternity filiation])
  show ?thesis using h personalTerm inWord by blast
qed

lemma participation_by_likeness_and_personal_union_explain_two_uses_of_receiving:
  fixes believer :: "'creature"
    and received assimilated sharesGoodness hypostaticallyUnited :: "'creature \<Rightarrow> bool"
  assumes reception: "received believer"
    and adoptiveReading: "(\<forall> c. received c \<longrightarrow> assimilated c)"
    and sharedByLikeness: "(\<forall> c. assimilated c \<longrightarrow> sharesGoodness c)"
    and distinctSubject: "\<not> hypostaticallyUnited believer"
  shows "(assimilated believer \<and> sharesGoodness believer) \<and> \<not> ((\<forall> c. received c \<longrightarrow> hypostaticallyUnited c))"
using assms by blast

end
