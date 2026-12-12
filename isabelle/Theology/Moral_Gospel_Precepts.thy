theory Moral_Gospel_Precepts
  imports Moral_Law_Fulfillment
begin

lemma some_outward_determinations_are_left_to_human_judgment:
  fixes fixedByGospel necessaryToGrace openForDecision :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "\<not> necessaryToGrace practice"
    "\<forall> x. fixedByGospel x \<longrightarrow> necessaryToGrace x"
    "\<forall> x. \<not> fixedByGospel x \<longrightarrow> openForDecision x"
  shows "openForDecision practice"
  using assms by blast

lemma exterior_commands_are_explained_by_entry_into_and_use_of_grace:
  fixes introducesGrace requiredByVirtue determined :: "'a \<Rightarrow> bool"
    and sacrament moralAct :: "'a"
  assumes "introducesGrace sacrament"
    "requiredByVirtue moralAct"
    "\<forall> x. introducesGrace x \<or> requiredByVirtue x \<longrightarrow> determined x"
  shows "determined sacrament \<and> determined moralAct"
  using assms by blast

lemma hearing_the_sermon_alone_falls_short_of_fulfilling_it:
  fixes hears performs fulfills :: "'a \<Rightarrow> bool"
    and listener :: "'a"
  assumes "hears listener"
    "\<not> performs listener"
    "\<forall> x. fulfills x \<longrightarrow> performs x"
  shows "\<not> (\<forall> x. hears x \<longrightarrow> fulfills x)"
  using assms by blast

lemma evangelical_counsel_respects_the_distinction_from_necessity:
  fixes expedites obligatory counsel :: "'a \<Rightarrow> bool"
    and renunciation :: "'a"
  assumes "expedites renunciation"
    "\<not> obligatory renunciation"
    "\<forall> x. expedites x \<longrightarrow> \<not> obligatory x \<longrightarrow> counsel x"
  shows "counsel renunciation \<and> \<not> obligatory renunciation"
  using assms by blast

end
