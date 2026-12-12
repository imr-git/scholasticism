theory The_Body_And_The_Study_Of_The_Soul
  imports Aquinas_HumanKnowledge Aquinas_VitalPowers
begin

lemma theological_inquiry_into_a_bodily_operation_can_presuppose_the_composite_subject_that_performs_it:
  fixes person soul :: "'bearer"
    and seeing other :: "'topic"
    and carries :: "'bearer \<Rightarrow> 'topic \<Rightarrow> bool"
    and bearsOnUnion selectedHere :: "'topic \<Rightarrow> bool"
  assumes actualSight: "carries person seeing"
    and notSoulAlone: "\<not> carries soul seeing"
    and livingOperation: "(\<forall> t. carries person t \<longrightarrow> \<not> carries soul t \<longrightarrow> bearsOnUnion t)"
    and scope: "(\<forall> t. selectedHere t \<longleftrightarrow> bearsOnUnion t)"
    and otherRespect: "\<not> bearsOnUnion other"
  shows "person \<noteq> soul \<and> selectedHere seeing \<and> \<not> selectedHere other"
proof -
  have distinct: "person \<noteq> soul"
    by (rule the_subject_of_sensation_is_more_than_the_soul_alone[where person=person and soul=soul and sight=seeing and carries=carries, OF actualSight notSoulAlone])
  show ?thesis using distinct actualSight notSoulAlone livingOperation scope otherRespect by blast
qed

lemma retained_sensible_forms_supply_prerequisites_for_understanding_and_for_pursuing_an_absent_good:
  fixes learner seeker :: "'subject"
    and nature food :: "'object"
    and understands considersInParticular turnsToImage :: "'subject \<Rightarrow> 'object \<Rightarrow> bool"
    and pursues present represented retained :: "'subject \<Rightarrow> 'object \<Rightarrow> bool"
  assumes thinking: "understands learner nature"
    and embodied: "(\<forall> x f. understands x f \<longrightarrow> considersInParticular x f)"
    and access: "(\<forall> x f. considersInParticular x f \<longrightarrow> turnsToImage x f)"
    and seeking: "pursues seeker food"
    and absent: "\<not> present seeker food"
    and guidance: "(\<forall> x item. pursues x item \<longrightarrow> represented x item)"
    and memory: "(\<forall> x item. represented x item \<longrightarrow> \<not> present x item \<longrightarrow> retained x item)"
  shows "turnsToImage learner nature \<and> retained seeker food \<and> \<not> ((\<forall> x f. represented x f \<longrightarrow> present x f))"
proof -
  have imageUsed: "turnsToImage learner nature"
    by (rule embodied_understanding_requires_a_return_to_phantasms[where mind=learner and nature=nature and understands=understands and considersInParticular=considersInParticular and turnsToImage=turnsToImage, OF thinking embodied access])
  have remembered: "retained seeker food"
    by (rule pursuing_an_absent_object_requires_more_than_current_sensation[where animal=seeker and food=food and pursues=pursues and present=present and represented=represented and retains=retained, OF seeking absent guidance memory])
  show ?thesis using imageUsed remembered guidance seeking absent by blast
qed

end
