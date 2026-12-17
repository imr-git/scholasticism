theory Moral_Last_End
  imports Main
begin

lemma human_act_for_an_end:
  assumes "human a" "\<And>x. human x \<Longrightarrow> deliberate x"
    "\<And>x. deliberate x \<Longrightarrow> \<exists>g. elicited x g"
    "\<And>x g. elicited x g \<Longrightarrow> intended x g"
  shows "\<exists>g. intended a g"
  using assms by blast

lemma nonrational_directed:
  assumes "acts a" "\<not> rational a" "\<And>x. acts x \<Longrightarrow> \<exists>e. determined x e"
    "\<And>x e. determined x e \<Longrightarrow> by_choice x e \<or> by_inclination x e"
    "\<And>x e. by_choice x e \<Longrightarrow> rational x"
  shows "\<exists>e. determined a e \<and> by_inclination a e"
  using assms by blast

lemma specification_by_end:
  assumes "principle a = intended a" "terminus a = intended a"
    "active a = formal_species (principle a)" "passive a = formal_species (terminus a)"
  shows "active a = formal_species (intended a) \<and> passive a = formal_species (intended a)"
  using assms by simp

lemma first_in_both_orders:
  assumes "\<not> (\<exists>e. ultimate e) \<Longrightarrow> \<not> desire" "\<not> (\<exists>e. first_means (e :: 'a)) \<Longrightarrow> \<not> begins"
    "desire" "begins"
  shows "(\<exists>e :: 'a. ultimate e) \<and> (\<exists>e. first_means e)"
  using assms by blast

lemma no_independent_last_ends:
  assumes "\<And>g. ultimate g \<Longrightarrow> desired g"
    "\<And>g x. ultimate g \<Longrightarrow> desired x \<Longrightarrow> within_good x g" "ultimate x" "\<not> within_good y x"
  shows "\<not> ultimate y"
  using assms by blast

lemma every_desire_for_last_end:
  assumes "\<And>g. desired g \<Longrightarrow> g = last_good \<or> incipient g"
    "\<And>g. incipient g \<Longrightarrow> for_sake g last_good" "for_sake last_good last_good" "desired g"
  shows "for_sake g last_good"
  using assms by auto

lemma common_aspect_different_objects:
  assumes "\<And>p. as_chosen p (chosen p) = fullness"
    "chosen rich = wealth" "chosen pleasure_seeker = pleasure" "wealth \<noteq> pleasure"
  shows "as_chosen rich (chosen rich) = as_chosen pleasure_seeker (chosen pleasure_seeker)
    \<and> chosen rich \<noteq> chosen pleasure_seeker"
  using assms by auto

lemma common_object_distinct_attainment:
  assumes "\<And>b. last_object b = god" "\<And>b. knows_and_loves b \<Longrightarrow> rational b"
    "knows_and_loves human" "\<not> rational other"
  shows "last_object human = last_object other \<and> knows_and_loves human \<and> \<not> knows_and_loves other"
  using assms by auto

end
