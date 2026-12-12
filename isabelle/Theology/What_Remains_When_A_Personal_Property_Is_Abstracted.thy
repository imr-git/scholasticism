theory What_Remains_When_A_Personal_Property_Is_Abstracted
  imports Assuming_Person Aquinas_PersonalPredication
begin

lemma paternity_is_required_to_consider_the_father_as_father_but_the_nature_can_still_be_understood:
  fixes graspsFather graspsPaternity knowsEssence hasObject :: "'consideration \<Rightarrow> bool"
  assumes constitution: "(\<forall> k. graspsFather k \<longrightarrow> graspsPaternity k)"
    and abstracts: "(\<exists> k. knowsEssence k \<and> \<not> graspsPaternity k)"
    and object: "(\<forall> k. knowsEssence k \<longrightarrow> hasObject k)"
  shows "((\<exists> k. knowsEssence k \<and> hasObject k \<and> \<not> graspsFather k)) \<and> \<not> ((\<forall> k. \<not> graspsFather k \<longrightarrow> \<not> hasObject k))"
proof -
  have h: "\<exists>k. knowsEssence k \<and> \<not> graspsFather k" by (rule removing_the_constitutive_property_removes_the_personal_account[where graspsFather=graspsFather and graspsPaternity=graspsPaternity and knowsNature=knowsEssence, OF constitution abstracts])
  show ?thesis using h object by blast
qed

lemma not_noticing_a_colour_and_lacking_the_colour_required_for_visibility_are_different:
  fixes body :: "'thing"
    and coloured visible attendsColour :: "'thing \<Rightarrow> bool"
  assumes physical: "(\<forall> b. visible b \<longrightarrow> coloured b)"
    and seen: "visible body"
    and omitted: "\<not> attendsColour body"
  shows "(coloured body \<and> \<not> attendsColour body) \<and> ((\<forall> b. \<not> coloured b \<longrightarrow> \<not> visible b)) \<and> \<not> ((\<forall> b. \<not> attendsColour b \<longrightarrow> \<not> visible b))"
using assms by blast

lemma omnipotence_as_the_principle_of_the_incarnation_remains_an_intelligible_attribute:
  fixes consideration :: "'mode"
    and apprehendsPower attendsRelations graspsPossibility :: "'mode \<Rightarrow> bool"
  assumes power: "apprehendsPower consideration"
    and abstraction: "\<not> attendsRelations consideration"
    and powerRule: "(\<forall> m. apprehendsPower m \<longrightarrow> graspsPossibility m)"
  shows "(graspsPossibility consideration \<and> \<not> attendsRelations consideration) \<and> \<not> ((\<forall> m. graspsPossibility m \<longrightarrow> attendsRelations m))"
using assms by blast

lemma a_subsisting_intellectual_nature_can_supply_a_personal_term_in_the_order_of_consideration:
  fixes divine :: "'object"
    and consideredEssence subsists intellectual personal possibleTerm :: "'object \<Rightarrow> bool"
  assumes nature: "consideredEssence divine"
    and simplicity: "(\<forall> x. consideredEssence x \<longrightarrow> subsists x)"
    and intellectualBeing: "intellectual divine"
    and accountOfPerson: "(\<forall> x. subsists x \<longrightarrow> intellectual x \<longrightarrow> personal x)"
    and personalTerm: "(\<forall> x. personal x \<longrightarrow> possibleTerm x)"
  shows "subsists divine \<and> personal divine \<and> possibleTerm divine"
using assms by blast

lemma relations_requiring_one_another_cannot_be_removed_one_sidedly_in_reality:
  fixes paternity filiation :: "'relation"
    and present :: "'relation \<Rightarrow> bool"
    and considers :: "'mode \<Rightarrow> 'relation \<Rightarrow> bool"
    and knowsWisdom :: "'mode \<Rightarrow> bool"
    and conception :: "'mode"
  assumes correlation: "present paternity \<longleftrightarrow> present filiation"
    and wisdom: "knowsWisdom conception"
    and abstracted: "\<not> considers conception paternity \<and> \<not> considers conception filiation"
  shows "(\<not> (present paternity \<and> \<not> present filiation) \<and> \<not> (present filiation \<and> \<not> present paternity)) \<and> ((\<exists> m. knowsWisdom m \<and> \<not> considers m paternity \<and> \<not> considers m filiation))"
using assms by blast

end
