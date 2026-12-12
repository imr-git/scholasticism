theory The_Divisions_Of_Law
  imports Moral_Kinds_Of_Law Moral_Old_Precepts
begin

lemma the_law_of_sin_can_be_named_in_the_division_without_becoming_a_rule_of_right_conduct:
  fixes fomes standard :: "'principle"
    and opposesReason direct penal named :: "'principle \<Rightarrow> bool"
  assumes rebellion: "opposesReason fomes"
    and penalty: "penal fomes"
    and norm: "(\<forall> x. direct x \<longrightarrow> \<not> opposesReason x)"
    and byPenalty: "(\<forall> x. penal x \<longrightarrow> named x)"
    and proper: "direct standard"
  shows "named fomes \<and> direct standard \<and> fomes \<noteq> standard \<and> \<not> ((\<forall> x. named x \<longrightarrow> direct x))"
proof -
  have "penal fomes \<and> \<not> direct fomes" by (rule the_fomes_has_the_name_of_law_only_under_a_penal_description[where fomes=fomes and opposesReason=opposesReason and directlyRational=direct and penalConsequence=penal, OF rebellion penalty norm])
  with byPenalty proper show ?thesis by blast
qed

lemma a_threefold_division_of_commands_leaves_room_for_reasons_given_for_observance:
  fixes exhortation :: "'passage"
    and included command natural worship civil moral ceremonial judicial :: "'passage \<Rightarrow> bool"
  assumes recognized: "included exhortation"
    and recommendation: "\<not> command exhortation"
    and division: "(\<forall> x. command x \<longrightarrow> natural x \<or> worship x \<or> civil x)"
    and nRule: "(\<forall> x. natural x \<longrightarrow> moral x)"
    and wRule: "(\<forall> x. worship x \<longrightarrow> ceremonial x)"
    and cRule: "(\<forall> x. civil x \<longrightarrow> judicial x)"
    and kinds: "(\<forall> x. moral x \<or> ceremonial x \<or> judicial x \<longrightarrow> command x)"
  shows "((\<forall> x. command x \<longrightarrow> moral x \<or> ceremonial x \<or> judicial x)) \<and> \<not> ((\<forall> x. included x \<longrightarrow> moral x \<or> ceremonial x \<or> judicial x))"
proof -
  have classified: "\<And>x. command x \<Longrightarrow> moral x \<or> ceremonial x \<or> judicial x"
  proof -
    fix x assume c: "command x"
    have div: "natural x \<or> worship x \<or> civil x" using division c by blast
    show "moral x \<or> ceremonial x \<or> judicial x" by (rule the_three_kinds_of_precept_follow_the_form_of_direction[where p=x and naturalRule=natural and worshipDetermination=worship and justiceDetermination=civil, OF div nRule wRule cRule])
  qed
  with recognized recommendation kinds show ?thesis by blast
qed

end
