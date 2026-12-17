theory Deeds_As_Evidence_Of_A_Settled_Will
  imports Execution_Consequences_And_Moral_Unity
begin

lemma a_deed_can_reveal_a_difference_of_will_to_witnesses_whose_earlier_evidence_was_the_same:
  fixes a b :: "'case"
    and will divineReads :: "'case \<Rightarrow> 'purpose"
    and before after :: "'case \<Rightarrow> 'sign"
    and decodes :: "'sign \<Rightarrow> 'purpose"
  assumes hidden: "before a = before b"
    and purposes: "will a \<noteq> will b"
    and knows: "(\<forall> x. divineReads x = will x)"
    and disclosureA: "decodes (after a) = will a"
    and disclosureB: "decodes (after b) = will b"
  shows "(divineReads a \<noteq> divineReads b \<and> after a \<noteq> after b) \<and> \<not> ((\<exists>readSign. (\<forall> x. readSign (before x) = will x)))"
proof -
 have divine: "divineReads a \<noteq> divineReads b" using knows purposes by metis
 have visible: "after a \<noteq> after b" using disclosureA disclosureB purposes by metis
 have hiddenToObservers: "\<not> (\<exists>readSign. \<forall>x. readSign (before x) = will x)" using hidden purposes by metis
 show ?thesis using divine visible hiddenToObservers by blast
qed

end
