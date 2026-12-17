theory Adoption_And_Predestination
  imports Moral_Merit Concrete_Predication
begin

lemma grace_makes_the_adopted_recipient_fit_for_the_inheritance:
  assumes gift: "graced p" and participation: "\<forall>x. graced x \<longrightarrow> adopted x"
    and inheritance: "\<forall>x. adopted x \<longrightarrow> heir x" and enabling: "\<And>x. graced x \<Longrightarrow> fit x"
  shows "adopted p \<and> fit p \<and> heir p"
proof -
  have "heir p" by (rule adoption_supplies_a_title_to_the_inheritance[OF gift participation inheritance])
  with gift participation enabling show ?thesis by blast
qed

lemma adoption_as_a_created_effect_is_common_to_the_three:
  assumes "works father = works son" "works father = works spirit" "works father adoption" "generates father" "\<not> generates son"
  shows "(works father adoption \<and> works son adoption \<and> works spirit adoption) \<and> father \<noteq> son" using assms by metis

lemma the_charity_of_adoption_exceeds_natural_intellectual_likeness:
  assumes "\<And>x. adopted x = (rational x \<and> charity x)" "\<And>x. rational x \<Longrightarrow> likeness x"
    "rational p" "\<not> charity p"
  shows "(\<forall>x. adopted x \<longrightarrow> rational x \<and> likeness x) \<and> likeness p \<and> \<not> adopted p" using assms by blast

lemma one_natural_son_cannot_be_adopted_under_another_designation:
  assumes "word = man" "natural word" "\<And>p. natural p \<Longrightarrow> \<not> participated p" "\<And>p. adopted p \<Longrightarrow> participated p"
  shows "natural man \<and> \<not> adopted man" using assms by blast

lemma the_temporal_grace_of_union_falls_under_prior_ordination:
  fixes union :: "'effect"
  assumes "ordered True union" "\<And>e. ordered True e \<Longrightarrow> ordered False e" "gracious union"
    "\<And>e. ordered False e \<Longrightarrow> gracious e \<Longrightarrow> predestined e"
  shows "ordered False union \<and> predestined union" using assms by blast

lemma the_gift_of_union_begins_in_the_human_respect:
  assumes eternal: "\<And>t. exists_at son t" and before: "\<not> human son False" and assumed: "human son True" and gift: graced
  shows "(begins_between (human son) \<and> graced) \<and> \<not> begins_between (exists_at son)"
proof -
  have "begins_between (human son) \<and> \<not> begins_between (exists_at son)"
    by (rule becoming_human_presupposes_no_beginning_of_the_subject[OF eternal before assumed])
  with gift show ?thesis by blast
qed

lemma one_divine_act_can_order_distinct_exemplar_and_image:
  assumes "decree christ = decree ours" "images ours christ" "\<And>x. \<not> images x x" "gracious christ" "gracious ours"
  shows "decree christ = decree ours \<and> christ \<noteq> ours \<and> images ours christ \<and> gracious christ \<and> gracious ours"
  using assms by blast

lemma temporal_means_can_cause_an_effect_under_one_decree:
  assumes "causes incarnation salvation" "decree incarnation = decree salvation" "\<And>d. \<not> grounds d d"
  shows "causes incarnation salvation \<and> \<not> grounds (decree incarnation) (decree salvation)" using assms by auto

end
