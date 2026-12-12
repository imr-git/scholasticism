theory The_Living_Body_That_The_Word_Assumes
  imports Personal_Union The_Individual_Humanity_Of_The_Word
begin

lemma the_animated_body_sung_by_the_church_requires_a_soul_really_joined_to_it:
  fixes body :: "'body"
    and animated assumed :: "'body \<Rightarrow> bool"
    and informs :: "'soul \<Rightarrow> 'body \<Rightarrow> bool"
  assumes antiphon: "assumed body \<and> animated body"
    and meaning: "(\<forall> b. animated b \<longrightarrow> (\<exists> s. informs s b))"
  shows "assumed body \<and> ((\<exists> s. informs s body)) \<and> \<not> ((\<forall> s. \<not> informs s body))"
using assms by blast

lemma univocal_humanity_entails_the_same_formal_animation_in_christ_and_in_another_human:
  fixes christ other :: "'person"
    and human :: "'person \<Rightarrow> bool"
    and soul :: "'person \<Rightarrow> 'soul"
    and body :: "'person \<Rightarrow> 'body"
    and forms actuates joined :: "'soul \<Rightarrow> 'body \<Rightarrow> bool"
  assumes species: "(\<forall> p. human p \<longrightarrow> forms (soul p) (body p))"
    and act: "(\<forall> s b. forms s b \<longrightarrow> actuates s b)"
    and union: "(\<forall> s b. actuates s b \<longrightarrow> joined s b)"
    and confession: "human christ"
    and otherHuman: "human other"
  shows "joined (soul christ) (body christ) \<and> joined (soul other) (body other)"
proof -
  have first: "joined (soul christ) (body christ)"
    by (rule genuine_humanity_includes_animation[where human=human and forms=forms and actualizes=actuates and united=joined]; use assms in blast)
  with assms show ?thesis by blast
qed

lemma the_union_of_soul_and_body_need_not_constitute_an_independently_subsisting_person:
  fixes ordinary assumed :: "'humanity"
    and animated independent borneByWord freshPerson :: "'humanity \<Rightarrow> bool"
  assumes ordinaryCase: "animated ordinary \<and> independent ordinary"
    and christ: "animated assumed \<and> borneByWord assumed"
    and subsistence: "(\<forall> x. borneByWord x \<longrightarrow> \<not> independent x)"
    and condition: "(\<forall> x. freshPerson x \<longrightarrow> independent x)"
  shows "(animated ordinary \<and> independent ordinary) \<and> (animated assumed \<and> \<not> freshPerson assumed) \<and> \<not> ((\<forall> x. animated x \<longrightarrow> freshPerson x))"
using assms by blast

lemma a_higher_completion_can_preserve_the_sensitive_power_without_a_second_ultimate_form:
  fixes brute human :: "'livingkind"
    and sensitiveCompletes rationalCompletes :: "'livingkind \<Rightarrow> bool"
    and rank :: "'livingkind \<Rightarrow> nat"
  assumes sensitive: "sensitiveCompletes brute"
    and rational: "rationalCompletes human"
    and lastForm: "(\<forall> k. rationalCompletes k \<longrightarrow> \<not> sensitiveCompletes k)"
    and higher: "rank brute < rank human"
  shows "(rank brute < rank human \<and> \<not> sensitiveCompletes human) \<and> \<not> ((\<forall> a b. rank a < rank b \<longrightarrow> sensitiveCompletes a \<longrightarrow> sensitiveCompletes b))"
proof -
  have h: "\<not> sensitiveCompletes human \<and> \<not> (\<forall>a b. rank a < rank b \<longrightarrow> sensitiveCompletes a \<longrightarrow> sensitiveCompletes b)"
    by (rule the_sensitive_power_can_rank_higher_where_it_does_not_complete_the_species[where brute=brute and human=human and rationalCompletes=rationalCompletes, OF sensitive rational lastForm higher])
  with higher show ?thesis by blast
qed

lemma the_flesh_and_bones_in_luke_exclude_a_merely_abstract_or_separate_object_of_assumption:
  fixes actual idea another :: "'object"
    and assumed fleshAndBones human merelyConceived :: "'object \<Rightarrow> bool"
  assumes witness: "assumed actual \<and> fleshAndBones actual"
    and thought: "(\<forall> x. merelyConceived x \<longrightarrow> \<not> fleshAndBones x)"
    and immaterial: "\<not> fleshAndBones idea"
    and otherHuman: "human another \<and> \<not> assumed another"
  shows "(actual \<noteq> idea \<and> \<not> merelyConceived actual) \<and> \<not> ((\<forall> x. human x \<longrightarrow> assumed x))"
using assms by metis

lemma excluding_a_common_kind_of_christ_does_not_remove_the_common_human_species:
  fixes christ other :: "'person"
    and human godAndMan :: "'person \<Rightarrow> bool"
  assumes both: "human christ \<and> human other"
    and unique: "(\<forall> x. godAndMan x \<longrightarrow> x = christ)"
    and christology: "godAndMan christ"
    and otherPerson: "other \<noteq> christ"
  shows "(human christ \<and> godAndMan christ \<and> human other \<and> \<not> godAndMan other) \<and> \<not> ((\<forall> x. human x \<longrightarrow> godAndMan x))"
using assms by blast

lemma the_source_of_life_as_efficient_cause_and_the_soul_as_living_form_can_coexist:
  fixes word soul :: "'principle"
    and body :: "'body"
    and living :: "'body \<Rightarrow> bool"
    and efficient formal :: "'principle \<Rightarrow> 'body \<Rightarrow> bool"
  assumes lives: "living body"
    and sourceOfLife: "(\<forall> b. living b \<longrightarrow> efficient word b)"
    and animation: "formal soul body"
    and immaterial: "\<not> formal word body"
  shows "(efficient word body \<and> formal soul body) \<and> \<not> ((\<forall> p b. efficient p b \<longrightarrow> formal p b))"
using assms by blast

end
