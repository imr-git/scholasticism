theory The_Man_Indicated_And_The_Ground_Of_The_Predicate
  imports Concrete_Predication Lombard_Adoration_And_Natural_Sonship_Arguments
begin

lemma this_man_can_be_divine_while_his_humanity_grounds_neither_deity_nor_eternal_sonship:
  fixes isHuman sonOfGod god :: "'p \<Rightarrow> bool" and birth :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and groundsDeity :: "'n \<Rightarrow> bool"
  assumes "thisMan = son" "isHuman son" "sonOfGod son" "birth son divine"
    "\<forall>n. birth son n \<longrightarrow> n = divine" "god son" "\<And>n. groundsDeity n \<Longrightarrow> n = divine" "human \<noteq> divine"
  shows "(\<exists>p. isHuman p \<and> sonOfGod p) \<and> god thisMan \<and> \<not> groundsDeity human \<and> \<not> birth son human"
proof -
  note lombard = predicating_sonship_of_the_man_does_not_make_humanity_its_formal_ground[where incarnate=son and human=human and eternalBirth=divine and sonOfGod=sonOfGod and isHuman=isHuman and ground=birth, OF assms(2-5,8)]
  note aquinas = deity_of_the_bearer_is_not_deity_by_human_nature[where man=thisMan and son=son and god=god and grounds_deity=groundsDeity and human=human and divine=divine, OF assms(1,6-8)]
  from lombard aquinas show ?thesis by blast
qed

lemma the_respect_that_receives_union_need_not_be_the_formal_ground_of_actual_deity:
  fixes receives grounds :: "'r \<Rightarrow> bool"
  assumes "receives human" "grounds divine" "\<forall>r. grounds r \<longrightarrow> r = divine" "human \<noteq> divine"
  shows "(\<exists>r. receives r) \<and> (\<exists>r. grounds r) \<and> \<not> (\<forall>r. receives r \<longrightarrow> grounds r)"
  using assms by blast

lemma one_act_of_forgiveness_can_have_a_human_instrument_and_a_divine_principal:
  fixes principal instrument :: "'n \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "principal divine pardoning" "instrument human pardoning"
    "\<forall>a. principal divine a \<longrightarrow> instrument human a \<longrightarrow> exercised a"
    "\<forall>n a. principal n a \<longrightarrow> n = divine" "human \<noteq> divine"
  shows "exercised pardoning \<and> \<not> principal human pardoning \<and>
    \<not> (\<forall>n a. instrument n a \<longrightarrow> principal n a)"
  using assms by blast

lemma a_human_bearer_without_deity_refutes_deity_as_a_common_human_perfection:
  fixes human god :: "'p \<Rightarrow> bool"
  assumes "human christ" "god christ" "human neighbor" "\<not> god neighbor"
  shows "(\<exists>p. human p \<and> god p) \<and> \<not> (\<forall>p. human p \<longrightarrow> god p) \<and> neighbor \<noteq> christ"
  using assms by blast

lemma confessing_a_rational_soul_and_a_personal_bearer_does_not_supply_a_second_personality:
  fixes constituted :: "'b \<Rightarrow> 'b \<Rightarrow> 'b \<Rightarrow> bool" and bodily rational independent person trulyHuman :: "'b \<Rightarrow> bool"
    and subsists :: "'b \<Rightarrow> 'n \<Rightarrow> bool" and separate ownsPerson :: "'n \<Rightarrow> bool"
  assumes "constituted christ soul flesh" "rational soul" "bodily flesh"
    "\<forall>p s f. constituted p s f \<longrightarrow> rational s \<longrightarrow> bodily f \<longrightarrow> trulyHuman p"
    "\<not> independent soul" "\<forall>b. person b \<longrightarrow> independent b" "subsists christ human"
    "\<And>p. subsists p human \<Longrightarrow> person p" "\<And>n. ownsPerson n \<Longrightarrow> separate n" "\<not> separate human"
  shows "(trulyHuman christ \<and> person christ) \<and> \<not> person soul \<and> \<not> ownsPerson human"
proof -
  note constitution = the_rational_soul_and_human_flesh_ground_a_true_human_confession_without_making_the_soul_a_second_person[where christ=christ and soul=soul and flesh=flesh and constitutedFrom=constituted and humanFlesh=bodily and rational=rational and independent=independent and person=person and trulyHuman=trulyHuman, OF assms(1-6)]
  note subsistence = subsisting_as_man_without_a_second_human_personality[where son=christ and human=human and subsists=subsists and person=person and owns_person=ownsPerson and separate=separate, OF assms(7-10)]
  from constitution subsistence show ?thesis by blast
qed

lemma an_additional_person_of_temporal_origin_is_excluded_by_unity_of_the_subject:
  fixes bears eternal :: "'p \<Rightarrow> bool"
  assumes "bears son" "eternal son" "\<forall>p q. bears p \<longrightarrow> bears q \<longrightarrow> p = q"
  shows "\<not> (\<exists>p. bears p \<and> \<not> eternal p)"
  using assms by blast

lemma changing_the_substantive_name_does_not_give_a_dependent_nature_separate_subsistence:
  fixes signifies :: "'name \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "\<forall>n. (n = person \<or> n = hypostasis \<or> n = supposit \<or> n = thing) \<longrightarrow>
    (\<forall>x. signifies n x \<longrightarrow> separate x)" "\<not> separate human"
  shows "\<not> signifies person human \<and> \<not> signifies hypostasis human \<and> \<not> signifies supposit human \<and> \<not> signifies thing human"
  using assms by blast

end
