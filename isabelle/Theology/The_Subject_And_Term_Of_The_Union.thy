theory The_Subject_And_Term_Of_The_Union
  imports Personal_Union Aquinas_Names
begin

lemma a_new_attribution_of_union_does_not_entail_a_new_divine_state:
  fixes divineState :: "'t \<Rightarrow> 't"
  assumes earlier: "\<not> creatureUnited before" and later: "creatureUnited after"
    and naming: "\<forall>t. godCalledUnited t \<longleftrightarrow> creatureUnited t"
    and immutable: "divineState before = divineState after"
  shows "\<not> (\<forall>x y. \<not> godCalledUnited x \<longrightarrow> godCalledUnited y \<longrightarrow> divineState x \<noteq> divineState y)"
  using temporal_predication_from_a_changed_correlative[where earlier=before and later=after
    and creatureRelated=creatureUnited and titleApplies=godCalledUnited and divineState=divineState,
    OF earlier later naming immutable] by blast

lemma a_temporally_begun_union_and_an_uncreated_terminus_are_distinct:
  assumes "begins union" "\<And>x. begins x \<Longrightarrow> created x" "\<not> created son"
  shows "created union \<and> union \<noteq> son" using assms by auto

lemma the_uncreated_terminus_does_not_determine_the_created_status_of_its_relation:
  assumes e: "term union = divine" and h: "changes human" and d: "\<not> changes divine"
    and ground: "\<And>s. real_on union s \<longleftrightarrow> changes s" and creature: "created_side human"
    and dependence: "\<And>r s. real_on r s \<Longrightarrow> created_side s \<Longrightarrow> created r"
    and uncreated: "\<not> created_side divine"
  shows "created union \<and> \<not> (\<forall>r. created r \<longleftrightarrow> created_side (term r))"
proof -
  have facts: "real_on union human \<and> \<not> real_on union divine \<and> created union"
    by (rule created_reality_of_the_union[where union=union and changes=changes and humanity=human and divinity=divine and real_on=real_on and created_side=created_side and created=created, OF h d ground creature dependence])
  then show ?thesis using e uncreated by auto
qed

lemma what_licenses_naming_the_man_creator_need_not_itself_be_a_creator:
  assumes "isCreator (subjectOf man)" "grounds union man" "created union"
    and "\<And>x. created x \<Longrightarrow> \<not> isCreator x"
  shows "\<not> (\<forall>r x. grounds r x \<longrightarrow> isCreator (subjectOf x) \<longrightarrow> isCreator r)"
  using assms by blast

end
