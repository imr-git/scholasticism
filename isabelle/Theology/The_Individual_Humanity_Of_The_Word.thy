theory The_Individual_Humanity_Of_The_Word
  imports Personal_Union
begin

lemma one_referent_can_bear_humanity_without_humanity_entering_its_divine_definition:
  fixes word essence :: "'reality"
    and humanity :: "'nature"
    and assumed borne intrinsic :: "'nature \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes oneReality: "word = essence"
    and incarnation: "assumed humanity word"
    and personal: "(\<forall> n p. assumed n p \<longrightarrow> borne n p)"
    and divineAccount: "\<not> intrinsic humanity essence"
  shows "(borne humanity essence \<and> \<not> intrinsic humanity word) \<and> \<not> ((\<forall> n r. borne n r \<longrightarrow> intrinsic n r))"
proof -
  have h: "borne humanity word \<and> \<not> intrinsic humanity word"
    by (rule humanity_belongs_to_the_person[where assumed=assumed])
       (use assms in auto)+
  with assms show ?thesis by blast
qed

lemma chalcedons_one_son_rules_out_a_second_bearer_of_the_assumed_humanity:
  fixes word humanBearer :: "'person"
    and subject :: "'person \<Rightarrow> bool"
  assumes son: "subject word"
    and single: "(\<forall> p q. subject p \<longrightarrow> subject q \<longrightarrow> p = q)"
  shows "(subject humanBearer \<longrightarrow> humanBearer = word) \<and> (humanBearer \<noteq> word \<longrightarrow> \<not> subject humanBearer)"
using assms by blast

lemma a_greater_dignity_does_not_transfer_independent_personal_subsistence:
  fixes ordinary assumed :: "'mode"
    and dignity :: "'mode \<Rightarrow> nat"
    and independent :: "'mode \<Rightarrow> bool"
  assumes higher: "dignity ordinary < dignity assumed"
    and usual: "independent ordinary"
    and inWord: "\<not> independent assumed"
  shows "dignity ordinary \<le> dignity assumed \<and> \<not> ((\<forall> a b. dignity a \<le> dignity b \<longrightarrow> independent a \<longrightarrow> independent b))"
using assms by (meson less_imp_le)

lemma the_sensitive_power_can_rank_higher_where_it_does_not_complete_the_species:
  fixes brute human :: "'livingkind"
    and sensitiveCompletes rationalCompletes :: "'livingkind \<Rightarrow> bool"
    and rank :: "'livingkind \<Rightarrow> nat"
  assumes animal: "sensitiveCompletes brute"
    and reason: "rationalCompletes human"
    and specific: "(\<forall> k. rationalCompletes k \<longrightarrow> \<not> sensitiveCompletes k)"
    and perfection: "rank brute < rank human"
  shows "\<not> sensitiveCompletes human \<and> \<not> ((\<forall> a b. rank a < rank b \<longrightarrow> sensitiveCompletes a \<longrightarrow> sensitiveCompletes b))"
using assms by blast

lemma if_universal_humanity_as_such_were_the_word_every_human_would_be_the_word:
  fixes christ another :: "'subject"
    and human isWord :: "'subject \<Rightarrow> bool"
  assumes assumed: "human christ \<and> isWord christ"
    and neighbor: "human another"
    and other: "\<not> isWord another"
  shows "(isWord christ \<and> christ \<noteq> another) \<and> \<not> ((\<forall> x. human x \<longrightarrow> isWord x))"
using assms by metis

lemma the_hand_and_the_assumed_nature_require_the_missing_condition_in_the_personal_definition:
  fixes hand humanity :: "'particular"
    and individual dependent independent rationalNature ownPerson :: "'particular \<Rightarrow> bool"
  assumes handOfSocrates: "individual hand \<and> dependent hand"
    and inWord: "individual humanity \<and> rationalnature humanity \<and> dependent humanity"
    and inAnother: "(\<forall> x. dependent x \<longrightarrow> \<not> independent x)"
    and personRule: "(\<forall> x. ownPerson x \<longrightarrow> independent x)"
  shows "(\<not> ownPerson hand \<and> \<not> ownPerson humanity) \<and> \<not> ((\<forall> x. individual x \<longrightarrow> rationalnature x \<longrightarrow> ownPerson x))"
using assms by blast

lemma the_objections_from_identity_dignity_and_individuation_require_three_distinct_bridges:
  fixes naturalUnion personalUnion personalHere ordinaryPersonal dignity rationalIndividual :: "bool"
  assumes excluded: "\<not> naturalUnion"
    and ordinary: "ordinaryPersonal"
    and comparison: "dignity"
    and particular: "rationalIndividual"
  shows "((personalUnion \<longrightarrow> naturalUnion) \<longrightarrow> \<not> personalUnion) \<and> ((ordinaryPersonal \<longrightarrow> dignity \<longrightarrow> personalHere) \<longrightarrow> personalHere) \<and> ((rationalIndividual \<longrightarrow> personalHere) \<longrightarrow> personalHere)"
using assms by blast

end
