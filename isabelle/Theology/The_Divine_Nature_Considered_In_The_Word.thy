theory The_Divine_Nature_Considered_In_The_Word
  imports Assuming_Person Lombard_Hypostasis_And_Nature_Arguments
begin

lemma a_reflexive_term_picks_out_the_person_to_whom_the_assumption_is_made:
  fixes natureInWord word father :: "'description"
    and subjectOf :: "'description \<Rightarrow> 'person"
    and effectsTo :: "'description \<Rightarrow> 'person \<Rightarrow> bool"
    and toSelf :: "'description \<Rightarrow> bool"
  assumes oneSubject: "subjectOf natureInWord = subjectOf word"
    and differentPersons: "subjectOf father \<noteq> subjectOf word"
    and efficacy: "effectsTo natureInWord (subjectOf word)"
    and fatherActs: "effectsTo father (subjectOf word)"
    and uniqueTerm: "(\<forall> d p. effectsTo d p \<longrightarrow> p = subjectOf word)"
    and reflexive: "(\<forall> d. toSelf d \<longleftrightarrow> effectsTo d (subjectOf d))"
  shows "toSelf natureInWord \<and> effectsTo father (subjectOf word) \<and> \<not> toSelf father"
using assms by metis

lemma receiving_the_one_nature_by_generation_does_not_make_one_divine_essence_generate_another:
  fixes father son :: "'person"
    and natureOf :: "'person \<Rightarrow> 'nature"
    and begotten :: "'person \<Rightarrow> bool"
    and generates :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes generativeRelation: "begotten son"
    and commonNature: "natureOf father = natureOf son"
    and noSelf: "(\<forall> n. \<not> generates n n)"
    and reception: "receivesFrom son father (natureOf son)"
  shows "receivesFrom son father (natureOf son) \<and> begotten son \<and> \<not> generates (natureOf father) (natureOf son)"
proof -
  have distinction: "begotten son \<and> \<not> generates (natureOf father) (natureOf son)" by (rule the_common_essence_is_not_begotten_even_though_its_possessor_is_begotten[where father=father and son=son and nature=natureOf and begotten=begotten and generates=generates, OF generativeRelation commonNature noSelf])
  then show ?thesis using reception by blast
qed

lemma a_common_divine_perfection_and_incarnation_in_one_hypostasis_have_different_scopes:
  fixes father word :: "'person"
    and divinity :: "'nature"
    and bears unitedHere :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and good :: "'person \<Rightarrow> bool"
  assumes common: "(\<forall> p. bears p divinity)"
    and inWord: "unitedHere word divinity"
    and personalTerm: "(\<forall> p. unitedHere p divinity \<longrightarrow> p = word)"
    and distinct: "father \<noteq> word"
    and essentialGood: "(\<forall> p. bears p divinity \<longrightarrow> good p)"
  shows "(good father \<and> good word) \<and> ((\<exists> p. bears p divinity \<and> unitedHere p divinity)) \<and> \<not> ((\<forall> p. bears p divinity \<longrightarrow> unitedHere p divinity))"
proof -
  have scopes: "(\<exists>p. bears p divinity \<and> unitedHere p divinity) \<and> \<not> (\<forall>p. bears p divinity \<longrightarrow> unitedHere p divinity)" by (rule the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis[where father=father and son=word and deity=divinity and hasNature=bears and unitedHere=unitedHere, OF common inWord personalTerm distinct])
  show ?thesis using scopes essentialGood common by blast
qed

lemma the_flesh_is_really_united_while_the_source_of_its_assumption_retains_its_nature:
  fixes divine human :: "'nature"
    and word :: "'person"
    and united :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and calledIncarnate :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes union: "united word divine human"
    and distinct: "divine \<noteq> human"
    and damascene: "(\<forall> p n. united p n human \<longrightarrow> calledIncarnate p n)"
  shows "calledIncarnate word divine \<and> united word divine human \<and> \<not> ((\<forall> p x y. united p x y \<longrightarrow> x = y))"
proof -
  have separate: "united word divine human \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)" by (rule union_of_natures_in_one_person_does_not_require_conversion_of_either_nature[where divine=divine and human=human and word=word and united=united, OF union distinct])
  then show ?thesis using damascene by blast
qed

lemma an_action_may_be_attributed_to_the_principle_by_which_the_one_agent_acts:
  fixes actingSubject principle :: "'term"
    and assumption :: "'operation"
    and performs byWhich :: "'term \<Rightarrow> 'operation \<Rightarrow> bool"
  assumes simplicity: "actingSubject = principle"
    and agentActs: "performs actingSubject assumption"
    and operativePower: "byWhich principle assumption"
  shows "(performs principle assumption \<and> byWhich actingSubject assumption) \<and> \<not> ((\<forall> t op. byWhich t op \<longrightarrow> \<not> performs t op))"
using assms by metis

end
