theory Lombard_Generation_Dilemma_Arguments
  imports Lombard_Created_Vestige_Arguments
begin

lemma god_begetting_god_supplies_no_second_divine_nature:
  fixes father son :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes fatherGod: "divine father"
    and sonGod: "divine son"
    and generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and consubstantial: "\<forall>a b. begets a b \<longrightarrow> nature a = nature b"
  shows "\<exists>a b. divine a \<and> divine b \<and> begets a b \<and> \<not> (a = b \<or> nature a \<noteq> nature b)"
  using assms by metis

lemma assigning_the_shared_nature_cannot_distinguish_the_persons:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes personallyOther: "father \<noteq> son"
    and oneGod: "nature father = nature son"
  shows "\<not> (\<forall>a b. nature a = nature b \<longrightarrow> a = b)"
  using assms by metis

lemma the_personal_and_natural_denials_in_the_second_generation_dilemma_have_opposed_truth_values:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and same: "nature father = nature son"
  shows "(son \<noteq> father \<and> \<not> (nature son \<noteq> nature father)) \<and> \<not> (\<forall>a b. nature a = nature b \<longrightarrow> a = b)"
proof -
 have other: "father \<noteq> son" using generation noSelf by blast
 note collapse = assigning_the_shared_nature_cannot_distinguish_the_persons[where father=father and son=son and nature=nature, OF other same]
 show ?thesis using other same collapse by auto
qed

lemma predicating_one_nature_of_three_named_persons_requires_an_exhaustion_premise_to_convert_the_predication:
  fixes father son spirit outsider :: "'subject"
    and underName :: "'subject \<Rightarrow> bool"
  assumes three: "underName father \<and> underName son \<and> underName spirit"
    and possible: "underName outsider \<longrightarrow> outsider \<noteq> father \<and> outsider \<noteq> son \<and> outsider \<noteq> spirit"
  shows "(\<forall>p. (p = father \<or> p = son \<or> p = spirit) \<longrightarrow> underName p) \<and> ((underName outsider \<longrightarrow> \<not> (\<forall>p. underName p \<longrightarrow> p = father \<or> p = son \<or> p = spirit)) \<and> ((\<forall>p. underName p \<longrightarrow> p = father \<or> p = son \<or> p = spirit) \<longrightarrow> \<not> underName outsider))"
  using assms by auto

lemma the_two_paulinian_descriptions_distinguish_the_coming_of_christ_from_the_common_divine_title:
  fixes father son spirit :: "'person"
    and coming ruler :: "'expression"
    and properName applies :: "'expression \<Rightarrow> 'person \<Rightarrow> bool"
  assumes christ: "properName coming son"
    and unnamed: "\<forall>p. \<not> properName ruler p"
    and common: "\<forall>p. applies ruler p \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
  shows "(properName coming son \<and> \<not> properName ruler son) \<and> (applies ruler father \<and> applies ruler son \<and> applies ruler spirit) \<and> coming \<noteq> ruler"
  using assms by auto

lemma augustines_example_of_raising_the_dead_rules_out_restricting_the_sole_workers_wonders_to_the_father:
  fixes father son :: "'person"
    and resurrection :: "'work"
    and does :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and wonder :: "'work \<Rightarrow> bool"
  assumes works: "does father resurrection \<and> wonder resurrection"
    and shared: "\<forall>w. does father w \<longrightarrow> does son w"
    and persons: "son \<noteq> father"
  shows "does son resurrection \<and> \<not> (\<forall>p w. wonder w \<longrightarrow> does p w \<longrightarrow> p = father)"
  using assms by auto

lemma no_created_nature_outside_its_maker_supplies_an_independent_first_cause_in_augustines_creedal_summary:
  fixes divine creature :: "'nature"
    and fromGod independent visible :: "'nature \<Rightarrow> bool"
  assumes division: "\<forall>n. n = divine \<or> fromGod n"
    and dependency: "\<forall>n. fromGod n \<longrightarrow> \<not> independent n"
    and witness: "creature \<noteq> divine \<and> visible creature"
  shows "(fromGod creature \<and> visible creature \<and> \<not> independent creature) \<and> (\<forall>n. independent n \<longrightarrow> n = divine)"
  using assms by auto

lemma gods_presence_with_created_spirits_is_compatible_with_the_trinity_alone_being_god:
  fixes god spirit :: "'being"
    and withGod divine :: "'being \<Rightarrow> bool"
  assumes presence: "withGod spirit"
    and created: "spirit \<noteq> god"
    and exclusive: "\<forall>x. divine x \<longleftrightarrow> x = god"
  shows "divine god \<and> (\<exists>x. withGod x \<and> \<not> divine x) \<and> \<not> (\<forall>x. withGod x \<longrightarrow> divine x)"
  using assms by auto

lemma the_fathers_remaining_whole_in_begetting_rules_out_division_without_identifying_him_with_the_begotten:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and before after inSon :: "'measure"
    and less :: "'measure \<Rightarrow> 'measure \<Rightarrow> bool"
  assumes generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and one: "nature father = nature son"
    and whole: "after = before \<and> inSon = before"
    and strict: "\<forall>z. \<not> less z z"
  shows "(father \<noteq> son \<and> nature father = nature son) \<and> (after = inSon \<and> \<not> less after before \<and> \<not> less inSon before)"
using assms by auto

lemma the_confession_of_one_divine_name_with_three_exclusive_descriptions_does_not_make_any_one_person_the_whole_list:
  fixes father son spirit :: "'person"
    and name :: "'person \<Rightarrow> 'name"
  assumes common: "name father = name son \<and> name son = name spirit"
    and origin: "father \<noteq> son"
    and spiritProper: "spirit \<noteq> father \<and> spirit \<noteq> son"
  shows "(name father = name spirit \<and> father \<noteq> son \<and> spirit \<noteq> father \<and> spirit \<noteq> son) \<and> \<not> (\<exists>p. p = father \<and> p = son \<and> p = spirit)"
  using assms by auto

lemma the_same_essential_predicate_of_each_person_and_of_all_together_does_not_multiply_the_named_divine_reality:
  fixes father son spirit :: "'person"
    and divinity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and good :: "'nature \<Rightarrow> bool"
  assumes names: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and unity: "nature father = divinity \<and> nature son = divinity \<and> nature spirit = divinity"
    and goodness: "good divinity"
  shows "(\<forall>p. good (nature p)) \<and> (\<forall>p q. nature p = nature q)"
proof -
 note collective = one_god_collectively_names_the_three[where father=father and son=son and spirit=spirit and nature=nature and one=divinity]
 have members: "\<forall>p. nature p = divinity \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
   using collective[OF names[rule_format] unity[THEN conjunct1] unity[THEN conjunct2, THEN conjunct1] unity[THEN conjunct2, THEN conjunct2]] .
 have equal: "\<And>p. nature p = divinity" using names members by blast
 show ?thesis using goodness by (simp add: equal)
qed

end
