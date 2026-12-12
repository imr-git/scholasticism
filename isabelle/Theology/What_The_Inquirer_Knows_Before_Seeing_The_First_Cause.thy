theory What_The_Inquirer_Knows_Before_Seeing_The_First_Cause
  imports The_Object_Of_Vision
begin

lemma knowing_another_truth_about_the_first_cause_still_leaves_the_question_of_its_essence:
  fixes knows :: "'p \<Rightarrow> 'f \<Rightarrow> bool" and observes seeks fulfilled :: "'p \<Rightarrow> bool"
  assumes observed: "observes person" and cause: "\<And>p. observes p \<Longrightarrow> knows p existence"
    and missing: "\<not> knows person essence" and another: "knows person other" and different: "other \<noteq> existence"
    and wonder: "\<forall>p. knows p existence \<longrightarrow> \<not> knows p essence \<longrightarrow> seeks p"
    and rest: "\<forall>p. fulfilled p \<longrightarrow> \<not> seeks p"
  shows "knows person existence \<and> seeks person \<and> \<not> fulfilled person \<and> \<not> (\<forall>f. knows person f \<longrightarrow> f = existence)"
proof -
  have result: "(\<not> knows person essence \<longrightarrow> seeks person \<and> \<not> fulfilled person) \<and> (fulfilled person \<longrightarrow> knows person essence)"
    by (rule inquiry_from_a_created_effect_requires_vision_if_the_inquirer_is_perfectly_happy[where p=person and knows_effect=observes and knows_cause="\<lambda>p. knows p existence" and sees_essence="\<lambda>p. knows p essence" and seeks_essence=seeks and satisfied=fulfilled, OF observed cause wonder rest])
  show ?thesis using result missing another different cause[OF observed] by blast
qed

lemma being_a_principle_of_illumination_alone_does_not_distinguish_its_first_source_from_a_minister:
  fixes produces creates illuminates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes production: "\<exists>x. produces x soul" and mode: "\<forall>x. produces x soul \<longrightarrow> creates x soul"
    and first: "\<forall>x y. creates x y \<longrightarrow> x = god" and ministry: "illuminates angel soul"
    and distinct: "angel \<noteq> god" and source: "illuminates god soul"
  shows "produces god soul \<and> \<not> produces angel soul \<and>
    \<not> (\<forall>x. illuminates x soul \<longrightarrow> produces x soul) \<and>
    \<not> (\<forall>x y. illuminates x soul \<longrightarrow> illuminates y soul \<longrightarrow> x = y)"
proof -
  have origin: "produces god soul \<and> illuminates angel soul \<and> \<not> produces angel soul"
    by (rule angels_can_illuminate_the_soul_without_being_its_creative_origin[where god=god and angel=angel and soul=soul and produces=produces and creates=creates and illuminates=illuminates, OF production mode first ministry distinct])
  show ?thesis using origin source distinct by blast
qed

end
