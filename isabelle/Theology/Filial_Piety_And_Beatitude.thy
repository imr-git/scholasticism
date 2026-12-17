theory Filial_Piety_And_Beatitude
  imports Equity_And_The_Letter
begin

lemma filial_reverence_moved_by_the_spirit_falls_under_the_account_of_a_gift:
  fixes filialReverenceBySpirit responsiveToSpirit exemplifiesGift :: "'a \<Rightarrow> bool"
    and worship :: "'a"
  assumes "filialReverenceBySpirit worship"
    "\<forall> a. filialReverenceBySpirit a \<longrightarrow> responsiveToSpirit a"
    "\<forall> a. responsiveToSpirit a \<longrightarrow> exemplifiesGift a"
  shows "exemplifiesGift worship"
  using assms by blast

lemma a_beatitude_can_suit_piety_by_removing_an_obstacle:
  fixes removesObstacleToPiety assistsPiety hasPietysImmediateObject :: "'a \<Rightarrow> bool"
    and meekness :: "'a"
  assumes "removesObstacleToPiety meekness"
    "\<forall> a. removesObstacleToPiety a \<longrightarrow> assistsPiety a"
    "\<not> hasPietysImmediateObject meekness"
  shows "\<exists> a. assistsPiety a \<and> \<not> hasPietysImmediateObject a"
  using assms by blast

end
