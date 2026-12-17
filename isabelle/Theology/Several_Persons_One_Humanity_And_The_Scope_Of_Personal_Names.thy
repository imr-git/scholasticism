theory Several_Persons_One_Humanity_And_The_Scope_Of_Personal_Names
  imports Lombard_Assumption_And_Complete_Humanity_Arguments Assuming_Person Aquinas_PersonalPredication
begin

lemma one_numerically_designated_humanity_can_be_shared_without_a_single_person_common_to_father_and_son:
 "(\<exists>united :: divine_person \<Rightarrow> unit \<Rightarrow> bool. \<forall>p. \<exists>!n. united p n) \<and>
  \<not> (\<exists>h. h = divine_person.Father \<and> h = divine_person.Son)"
proof -
 obtain held :: "divine_person \<Rightarrow> unit \<Rightarrow> bool" where held: "\<forall>p. held p ()" and excluded: "\<not> (\<exists>h. h = divine_person.Father \<and> h = divine_person.Son)"
  using three_bearers_one_nature_not_one_hypostasis by blast
 have one: "\<forall>p. \<exists>!n. held p n" by (intro allI, rule ex1I[where a="()"]) (use held in auto)
 show ?thesis using excluded one by blast
qed

lemma personal_unity_for_each_bearer_does_not_require_one_bearer_for_all_the_unions:
  fixes father son :: "'person"
    and humanity :: "'nature"
    and perUnion :: "'person \<Rightarrow> 'nature \<Rightarrow> 'person"
    and unites :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes two: "father \<noteq> son"
    and allAssume: "(\<forall> p. unites p humanity)"
    and personal: "(\<forall> p n. unites p n \<longrightarrow> perUnion p n = p)"
  shows "((\<forall> p. perUnion p humanity = p)) \<and> \<not> ((\<exists> x. (\<forall> p. perUnion p humanity = x)))"
using assms by metis

lemma the_single_recipient_of_a_work_in_lombards_argument_is_a_condition_on_the_work:
  fixes father son :: "'person"
    and work :: "'person \<Rightarrow> 'work"
    and soleRecipient :: "'work \<Rightarrow> 'person"
    and serves :: "'work \<Rightarrow> 'person \<Rightarrow> bool"
  assumes different: "father \<noteq> son"
    and common: "work father = work son"
    and participants: "(\<forall> p. serves (work p) p)"
  shows "(serves (work father) father \<and> serves (work father) son) \<and> \<not> (soleRecipient (work father) = father \<and> soleRecipient (work son) = son)"
proof -
 have blocked: "\<not> (soleRecipient (work father) = father \<and> soleRecipient (work son) = son)"
  by (rule each_person_assuming_for_himself_would_divide_the_work_by_its_recipient[where father=father and son=son and work=work and recipient=soleRecipient, OF different common])
 show ?thesis using blocked common participants by metis
qed

lemma one_spirit_by_adherence_leaves_the_natures_of_the_adhering_spirits_distinct:
  fixes human divine :: "'spirit"
    and natureOf :: "'spirit \<Rightarrow> 'nature"
    and adheres oneSpirit :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes different: "natureOf human \<noteq> natureOf divine"
    and adherence: "adheres human divine"
    and verse: "(\<forall> x y. adheres x y \<longrightarrow> oneSpirit x y)"
  shows "(oneSpirit human divine \<and> human \<noteq> divine) \<and> \<not> ((\<forall> x y. oneSpirit x y \<longrightarrow> x = y))"
using assms by metis

lemma the_human_name_can_stand_for_the_father_without_carrying_his_personal_property_to_the_son:
  fixes father son :: "'person"
    and divine human begets unbegotten :: "'person \<Rightarrow> bool"
  assumes bothDivine: "divine father \<and> divine son"
    and bothHuman: "human father \<and> human son"
    and paternity: "begets father"
    and proper: "(\<forall> p. begets p \<longrightarrow> p = father)"
    and unoriginated: "unbegotten father"
    and origin: "\<not> unbegotten son"
    and different: "father \<noteq> son"
  shows "(((\<exists> p. human p \<and> unbegotten p)) \<and> \<not> ((\<forall> p. human p \<longrightarrow> unbegotten p))) \<and> (human son \<and> \<not> begets son)"
proof -
 have divFather: "divine father" using bothDivine by (rule conjunct1)
 have fixed: "\<forall>p. (divine p \<and> begets p) \<longleftrightarrow> p = father"
  by (rule the_concrete_name_supposes_for_a_person[where divine=divine and begets=begets and father=father, OF divFather paternity proper])
 have divineSon: "divine son" and humanSon: "human son" and humanFather: "human father" using bothDivine bothHuman by auto
 have restriction: "(divine son \<and> begets son) \<longleftrightarrow> son = father" using fixed by (rule spec)
 have noBegetting: "\<not> begets son" using divineSon restriction different by auto
 have witness: "\<exists>p. human p \<and> unbegotten p" using humanFather unoriginated by (intro exI[where x=father]) simp
 have noAll: "\<not> (\<forall>p. human p \<longrightarrow> unbegotten p)" using humanSon origin by auto
 show ?thesis using witness noAll humanSon noBegetting by simp
qed

lemma communicating_a_predicate_of_nature_and_communicating_a_personal_relation_have_different_conditions:
  fixes father son :: "'person"
    and humanity :: "'nature"
    and subsists :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and natural :: "'nature \<Rightarrow> 'attribute \<Rightarrow> bool"
    and predicated :: "'person \<Rightarrow> 'attribute \<Rightarrow> bool"
    and proper :: "'attribute"
  assumes shared: "subsists father humanity \<and> subsists son humanity"
    and transfer: "(\<forall> p n a. subsists p n \<longrightarrow> natural n a \<longrightarrow> predicated p a)"
    and personal: "predicated father proper \<and> \<not> predicated son proper"
  shows "((\<forall> a. natural humanity a \<longrightarrow> predicated father a \<and> predicated son a)) \<and> \<not> natural humanity proper"
using assms by blast

end
