theory Whom_Paul_Holds_In_His_Heart
  imports Moral_Love_Effects
begin

lemma the_species_lies_within_the_genus_in_instances_and_contains_its_defining_mark:
  shows "\<exists>(genus :: bool \<Rightarrow> bool) (species :: bool \<Rightarrow> bool) (genusMark :: bool \<Rightarrow> bool) (speciesMark :: bool \<Rightarrow> bool).
    (\<forall>x. species x \<longrightarrow> genus x) \<and> \<not> (\<forall>x. genus x \<longrightarrow> species x) \<and>
    (\<forall>m. genusMark m \<longrightarrow> speciesMark m) \<and> \<not> (\<forall>m. speciesMark m \<longrightarrow> genusMark m)"
  apply (rule exI[of _ "\<lambda>_::bool. True"])
  apply (rule exI[of _ "\<lambda>x::bool. x"])
  apply (rule exI[of _ "\<lambda>x::bool. \<not> x"])
  apply (rule exI[of _ "\<lambda>_::bool. True"])
  by auto

lemma inquiry_into_a_friends_concern_can_inform_affection_while_the_friend_stays_whole:
  assumes "soughtIn lover friend g" "presentIn friend g"
    "\<And>p q a. soughtIn p q a \<Longrightarrow> presentIn q a \<Longrightarrow> knows p a"
    "\<And>a. knows lover a \<Longrightarrow> presentIn friend a \<Longrightarrow> cares lover a" "whole friend"
  shows "(knows lover g \<and> cares lover g) \<and> \<not> (cares lover g \<longrightarrow> \<not> whole friend)"
  using assms by blast

lemma carrying_another_in_ones_heart_and_entering_his_concerns_do_not_entail_requital:
  shows "\<exists>loves inHeart entersConcern :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>a b. loves a b \<longrightarrow> inHeart b a \<and> entersConcern a b) \<and>
    (inHeart True False \<and> entersConcern False True) \<and> loves False True \<and> \<not> loves True False"
  by (rule exI[of _ "\<lambda>a b. \<not> a \<and> b"], rule exI[of _ "\<lambda>b a. \<not> a \<and> b"],
      rule exI[of _ "\<lambda>a b. \<not> a \<and> b"]) simp

lemma requited_friendship_makes_each_friends_good_an_object_of_the_others_concern:
  fixes friend anotherSelf :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and possesses cares :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes forward: "friend first second" and returned: "friend second first"
    and theirs: "possesses second g" and ours: "possesses first h"
    and asSelf: "\<forall>x y. friend x y \<longrightarrow> anotherSelf x y"
    and interest: "\<forall>x y z. anotherSelf x y \<longrightarrow> possesses y z \<longrightarrow> cares x z"
  shows "cares first g \<and> cares second h"
  using friend_goods_are_treated_as_ones_own[where friend=friend and anotherSelf=anotherSelf and
      possesses=possesses and caresFor=cares and p=first and q=second and g=g, OF forward theirs asSelf interest]
    friend_goods_are_treated_as_ones_own[where friend=friend and anotherSelf=anotherSelf and
      possesses=possesses and caresFor=cares and p=second and q=first and g=h, OF returned ours asSelf interest] by blast

lemma the_johannine_instance_requires_a_shared_reason_to_extend_to_every_kind_of_love:
  shows "(\<exists>indwells :: bool \<Rightarrow> bool. indwells True \<and> \<not> (\<forall>kind. indwells kind)) \<and>
    (\<forall>(love :: bool \<Rightarrow> bool) (rooted :: bool \<Rightarrow> bool) (seeksIntimate :: bool \<Rightarrow> bool).
      (\<forall>k. love k \<longrightarrow> rooted k) \<longrightarrow> (\<forall>k. rooted k \<longrightarrow> love k \<longrightarrow> seeksIntimate k) \<longrightarrow>
      (\<forall>k. love k \<longrightarrow> rooted k \<and> seeksIntimate k))"
proof
  show "\<exists>indwells :: bool \<Rightarrow> bool. indwells True \<and> \<not> (\<forall>kind. indwells kind)"
    by (rule exI[of _ "\<lambda>k::bool. k"], simp, rule exI[of _ False], simp)
qed blast

end
