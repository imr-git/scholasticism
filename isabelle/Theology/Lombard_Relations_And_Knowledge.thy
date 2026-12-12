theory Lombard_Relations_And_Knowledge
  imports Lombard_Personal_Names
begin

lemma nonbirth_is_weaker_than_absence_of_origin:
  fixes father son spirit :: "'person"
    and born :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes unique: "\<forall>p. born p \<longrightarrow> p = son"
    and spiritDistinct: "spirit \<noteq> son"
    and fromFather: "fromPerson spirit father"
    and unoriginate: "\<forall>p. \<not> fromPerson father p"
  shows "(\<exists>p. \<not> born p \<and> (\<exists>q. fromPerson p q)) \<and> \<not> fromPerson father spirit"
  using assms by metis

lemma common_spiration_excludes_two_private_notions:
  fixes father son :: "'person"
    and spiration paternity filiation :: "'notion"
    and bears :: "'person \<Rightarrow> 'notion \<Rightarrow> bool"
  assumes fatherSpirates: "bears father spiration"
    and sonSpirates: "bears son spiration"
    and noPaternity: "\<not> bears son paternity"
    and noFiliation: "\<not> bears father filiation"
  shows "spiration \<noteq> paternity \<and> spiration \<noteq> filiation"
  using assms by metis

lemma self_gift_changes_the_relation_to_a_recipient:
  fixes earlier later :: "'time"
    and donorState :: "'time \<Rightarrow> 'state"
    and receives givenToRecipient :: "'time \<Rightarrow> bool"
  assumes before: "\<not> receives earlier"
    and afterGift: "receives later"
    and denomination: "\<forall>t. givenToRecipient t \<longleftrightarrow> receives t"
    and immutable: "\<forall>t u. donorState t = donorState u"
  shows "\<not> givenToRecipient earlier \<and> givenToRecipient later \<and> donorState earlier = donorState later"
  using assms by metis

lemma reciprocal_equality_has_one_essential_ground:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and equalInPerfection :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes shared: "nature father = nature son"
    and ground: "\<forall>x y. nature x = nature y \<longrightarrow> equalInPerfection x y"
  shows "equalInPerfection son father \<and> equalInPerfection father son"
  using assms by metis

lemma begotten_wisdom_does_not_constitute_the_father:
  fixes father son :: "'person"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and dependsForWisdom :: "bool"
    and lovesEssentially :: "'person \<Rightarrow> bool"
  assumes substantialReading: "dependsForWisdom \<longrightarrow> fromPerson father son"
    and unoriginate: "\<forall>p. \<not> fromPerson father p"
    and essentialLove: "\<forall>p. lovesEssentially p"
  shows "\<not> dependsForWisdom \<and> lovesEssentially father \<and> lovesEssentially son"
  using assms by metis

lemma intrinsic_relation_determines_its_personal_bearer:
  fixes father son :: "'person"
    and paternity :: "'property"
    and reality :: "'person \<Rightarrow> 'reality"
    and signifies :: "'property \<Rightarrow> 'reality"
    and inheres :: "'property \<Rightarrow> 'person \<Rightarrow> bool"
  assumes hasPaternity: "inheres paternity father"
    and simple: "\<forall>r p. inheres r p \<longrightarrow> signifies r = reality p"
    and onlyFather: "\<forall>p. inheres paternity p \<longrightarrow> p = father"
    and distinct: "son \<noteq> father"
  shows "signifies paternity = reality father \<and> \<not> inheres paternity son"
  using assms by metis

lemma appropriation_leaves_common_perfections_entire:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and power wisdom :: "'nature \<Rightarrow> bool"
  assumes one: "nature father = nature son"
    and mighty: "power (nature father)"
    and wise: "wisdom (nature son)"
  shows "power (nature son) \<and> wisdom (nature father)"
  using assms by metis

lemma knowledge_can_remain_without_a_future_object:
  fixes god :: "'object"
    and known foreknown future :: "'object \<Rightarrow> bool"
  assumes selfKnowledge: "known god"
    and restriction: "\<forall>x. foreknown x \<longrightarrow> future x"
    and counterfactual: "\<forall>x. \<not> future x"
  shows "(\<exists>x. known x) \<and> \<not> (\<exists>x. foreknown x)"
  using assms by metis

lemma known_evil_is_not_a_prepared_product:
  fixes malice :: "'object"
    and known prepared good :: "'object \<Rightarrow> bool"
  assumes omniscience: "known malice"
    and privation: "\<not> good malice"
    and work: "\<forall>x. prepared x \<longrightarrow> good x"
  shows "\<exists>x. known x \<and> \<not> prepared x"
  using assms by metis

lemma from_god_is_wider_than_of_his_substance:
  fixes heavens :: "'being"
    and fromGod ofSubstance made :: "'being \<Rightarrow> bool"
  assumes creation: "made heavens"
    and maker: "\<forall>x. made x \<longrightarrow> fromGod x"
    and createdNature: "\<forall>x. made x \<longrightarrow> \<not> ofSubstance x"
    and generation: "\<forall>x. ofSubstance x \<longrightarrow> fromGod x"
  shows "(\<forall>x. ofSubstance x \<longrightarrow> fromGod x) \<and> (\<exists>x. fromGod x \<and> \<not> ofSubstance x)"
  using assms by metis

end
