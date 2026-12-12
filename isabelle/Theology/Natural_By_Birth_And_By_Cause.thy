theory Natural_By_Birth_And_By_Cause
  imports Personal_Union Lombard_Incarnation
begin

lemma the_personal_terminus_and_natural_origin_of_a_gift_answer_different_questions:
  fixes union :: "'gift"
    and personal fromDivine atConception naturalByOrigin :: "'gift \<Rightarrow> bool"
  assumes termOfUnion: "personal union"
    and source: "fromDivine union"
    and beginning: "atConception union"
    and usage: "(\<forall> g. atConception g \<longrightarrow> naturalByOrigin g)"
  shows "(personal union \<and> fromDivine union \<and> naturalByOrigin union) \<and> \<not> ((\<forall> g. personal g \<longrightarrow> \<not> naturalByOrigin g))"
using assms by blast

lemma the_grace_present_from_conception_can_preclude_sin_without_being_an_achievement:
  fixes christ :: "'person"
    and givesUnion fromBeginning canSin naturalByBirth :: "'person \<Rightarrow> bool"
  assumes grace: "givesUnion christ"
    and firstInstant: "fromBeginning christ"
    and birth: "(\<forall> p. givesUnion p \<longrightarrow> fromBeginning p \<longrightarrow> naturalByBirth p)"
    and preservation: "(\<forall> p. givesUnion p \<longrightarrow> \<not> canSin p)"
  shows "naturalByBirth christ \<and> \<not> canSin christ"
using assms by blast

lemma both_habitual_grace_and_union_can_be_natural_from_birth_without_coming_from_human_principles:
  "\<exists>(fromBirth :: bool \<Rightarrow> bool) humanSource divineSource. (fromBirth False \<and> divineSource False \<and> \<not> humanSource False) \<and> (fromBirth True \<and> divineSource True \<and> \<not> humanSource True)"
using natural_from_birth_distinct_from_natural_by_cause by fast

lemma gratuitous_in_respect_of_merit_and_natural_in_respect_of_birth_can_coincide:
  fixes union :: "'gift"
    and earned given birth divineSource :: "'gift \<Rightarrow> bool"
  assumes merit: "\<not> earned union"
    and free: "(\<forall> g. \<not> earned g \<longrightarrow> given g)"
    and history: "birth union \<and> divineSource union"
  shows "(given union \<and> birth union \<and> divineSource union) \<and> \<not> ((\<forall> g. given g \<longrightarrow> \<not> birth g))"
using assms by blast

lemma a_common_divine_cause_does_not_make_the_graced_union_a_common_filial_condition:
  fixes word father :: "'person"
    and naturalSon adopted gracedUnion active :: "'person \<Rightarrow> bool"
  assumes eternal: "naturalSon word"
    and union: "gracedUnion word"
    and adoption: "(\<forall> p. adopted p \<longrightarrow> \<not> naturalSon p)"
    and common: "active word \<and> active father"
    and personal: "\<not> gracedUnion father"
  shows "(gracedUnion word \<and> \<not> adopted word) \<and> \<not> ((\<forall> p. active p \<longrightarrow> gracedUnion p))"
proof -
  have filial: "gracedUnion word \<and> \<not> adopted word"
    by (rule grace_of_union_does_not_make_the_son_adoptive[where naturalSon=naturalSon and adopted=adopted and gracedUnion=gracedUnion, OF eternal union adoption])
  show ?thesis by (rule conjI[OF filial]) (use common personal in blast)
qed

lemma what_christ_has_from_his_particular_birth_need_not_belong_to_every_human_being:
  fixes christ other :: "'person"
    and human hasUnion bySpecies fromConception :: "'person \<Rightarrow> bool"
  assumes both: "human christ \<and> human other"
    and christology: "hasUnion christ \<and> fromConception christ"
    and another: "\<not> hasUnion other"
    and necessary: "(\<forall> p. bySpecies p \<longrightarrow> (\<forall> q. human q \<longrightarrow> hasUnion q))"
  shows "fromConception christ \<and> \<not> bySpecies christ"
using assms by blast

end
