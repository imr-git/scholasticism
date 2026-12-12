theory Union_As_Result_And_Assumption_As_Act
  imports Personal_Union Lombard_Assumption_And_Complete_Humanity_Arguments
begin

lemma one_terminus_can_specify_an_act_and_its_result_under_different_descriptions:
  assumes "term act = son" "term result = son" "signifiesAction act" "\<not> signifiesAction result"
  shows "term act = term result \<and> act \<noteq> result" using assms by auto

lemma reciprocity_of_union_does_not_license_reversing_the_assuming_and_assumed:
  "\<exists>joined takes :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>a b. joined a b \<longleftrightarrow> joined b a) \<and>
   joined True False \<and> \<not> takes True False \<and> takes False True \<and> joined \<noteq> takes"
proof -
  from reciprocal_union_directional_assumption obtain t j where "t False True" "\<not> t True False"
    "\<forall>a b. j a b = j b a" "j True False" by blast
  then show ?thesis by (intro exI[of _ j] exI[of _ t]) auto
qed

lemma the_father_can_unite_to_the_son_without_being_the_person_who_assumes:
  assumes common: "\<forall>p. effects p son" and terminus: "\<forall>p q. effects p q \<longrightarrow> q = son"
    and distinct: "father \<noteq> son" and self: "\<forall>p. assumes p \<longleftrightarrow> effects p p"
  shows "(effects father son \<and> effects spirit son) \<and> \<not> assumes father \<and> assumes son"
proof -
  from all_three_can_effect_an_assumption_with_one_personal_recipient[where spirit=spirit
    and effectsUnion=effects and father=father and son=son, OF common terminus distinct]
  have f: "effects father son \<and> effects spirit son" by blast
  show ?thesis by (rule conjI[OF f]) (use self terminus distinct common in metis)
qed

lemma concrete_human_predication_does_not_identify_all_its_bearers_with_the_word:
  assumes "\<And>p. human p \<longleftrightarrow> hasNature p humanity" "hasNature son humanity"
    "hasNature another humanity" "another \<noteq> son"
  shows "human son \<and> \<not> (\<forall>p. human p \<longrightarrow> p = son)" using assms by blast

lemma naming_the_recipient_and_naming_the_nature_determine_different_features:
  assumes "p \<noteq> q" "flesh \<noteq> other"
  shows "\<exists>takesTo incarnate. takesTo (p,flesh) \<and> incarnate (p,flesh) \<and>
    takesTo (p,other) \<and> \<not> incarnate (p,other) \<and> \<not> takesTo (q,flesh) \<and> incarnate (q,flesh)"
  using assms by (intro exI[of _ "\<lambda>pair. fst pair = p"] exI[of _ "\<lambda>pair. snd pair = flesh"]) auto

end
