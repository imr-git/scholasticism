theory Praise_And_Song
  imports Adjuration_And_Authority
begin

lemma spoken_praise_can_move_a_hearer_without_informing_god:
  fixes heard stirsReverence informsGod :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "heard praise"
    "\<forall> a. heard a \<longrightarrow> stirsReverence a"
    "\<not> informsGod praise"
  shows "\<exists> a. stirsReverence a \<and> \<not> informsGod a"
  using assms by blast

lemma song_can_serve_the_end_of_praise_through_its_effect_on_affection:
  fixes disposesToDevotion servesPraisesEnd suitableForWorship :: "'m \<Rightarrow> bool"
    and melody :: "'m"
  assumes "disposesToDevotion melody"
    "\<forall> m. disposesToDevotion m \<longrightarrow> servesPraisesEnd m"
    "\<forall> m. servesPraisesEnd m \<longrightarrow> suitableForWorship m"
  shows "suitableForWorship melody"
  using assms by blast

end
