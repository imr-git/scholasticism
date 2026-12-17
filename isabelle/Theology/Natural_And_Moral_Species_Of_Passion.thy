theory Natural_And_Moral_Species_Of_Passion
  imports Moral_Measured_Passion
begin

lemma sharing_the_natural_kind_of_sorrow_does_not_imply_sharing_envys_moral_species:
  fixes kind :: "'a \<Rightarrow> 'k" and envies sadAtGoodQuaGood defective :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and othersGood :: "'g \<Rightarrow> bool"
  assumes "kind envy = kind lament" "envies envy prosperity"
    "\<forall>a g. envies a g \<longrightarrow> sadAtGoodQuaGood a g \<and> othersGood g"
    "\<forall>a g. sadAtGoodQuaGood a g \<longrightarrow> othersGood g \<longrightarrow> defective a g"
    "\<not> defective lament prosperity"
  shows "kind envy = kind lament \<and> defective envy prosperity \<and>
    \<not> (\<forall>a b. kind a = kind b \<longrightarrow> (defective a prosperity = defective b prosperity))"
proof -
  have defect: "defective envy prosperity"
    by (rule envy_has_a_disordered_formal_object[where envies=envies and sadAt=sadAtGoodQuaGood and moralDefect=defective and othersGood=othersGood and a=envy and g=prosperity, OF assms(2-4)])
  from defect assms(1,5) show ?thesis by blast
qed

lemma judging_pursuit_and_flight_requires_both_direction_and_the_objects_true_value:
  shows "\<exists>fitting :: bool \<Rightarrow> bool \<Rightarrow> bool.
    fitting True True \<and> fitting False False \<and> \<not> fitting True False \<and> \<not> fitting False True \<and>
    \<not> (\<forall>approaches good. fitting approaches good = (approaches = True))"
  by (rule exI[where x="\<lambda>approaches good. approaches = good"], auto)

lemma praise_of_shame_does_not_require_every_praiseworthy_affection_to_be_a_virtue:
  fixes fearsDisgrace ordered praised habit virtue :: "'s \<Rightarrow> bool"
  assumes "fearsDisgrace shame" "ordered shame"
    "\<forall>s. fearsDisgrace s \<longrightarrow> ordered s \<longrightarrow> praised s"
    "\<forall>s. virtue s \<longrightarrow> habit s" "\<not> habit shame"
  shows "praised shame \<and> \<not> virtue shame \<and> \<not> (\<forall>s. praised s \<longrightarrow> virtue s)"
  using assms by blast

lemma direction_by_natural_estimation_can_ground_a_likeness_without_rational_agency:
  fixes estimates governed resembles deliberates moral :: "'a \<Rightarrow> bool"
  assumes "estimates brute" "\<forall>x. estimates x \<longrightarrow> governed x"
    "\<forall>x. estimates x \<longrightarrow> governed x \<longrightarrow> resembles x" "\<not> deliberates brute"
    "\<forall>x. moral x \<longrightarrow> deliberates x"
  shows "resembles brute \<and> \<not> moral brute \<and> \<not> (\<forall>x. resembles x \<longrightarrow> moral x)"
  using assms by blast

end
