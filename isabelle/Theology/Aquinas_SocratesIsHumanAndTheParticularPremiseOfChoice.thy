theory Aquinas_SocratesIsHumanAndTheParticularPremiseOfChoice
  imports Aquinas_TheUndividedLineThePointAndTheUnitOfNumber
begin

lemma judging_that_socrates_is_human_requires_access_to_both_terms_without_determining_the_mode_of_access:
  fixes socrates human :: "'term"
    and judges :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
    and known direct :: "'term \<Rightarrow> bool"
  assumes "judges socrates human"
    "\<forall> s p. judges s p \<longrightarrow> known s \<and> known p"
    "\<not> direct socrates"
  shows "(known socrates \<and> known human) \<and> \<not> (\<forall> s p. judges s p \<longrightarrow> direct s)"
  using assms by blast

lemma directing_a_deed_requires_some_apprehension_of_its_individual_object:
  fixes aid :: "'deed"
    and recipient :: "'object"
    and directs :: "'deed \<Rightarrow> bool"
    and concerns :: "'deed \<Rightarrow> 'object \<Rightarrow> bool"
    and apprehends singular :: "'object \<Rightarrow> bool"
  assumes "directs aid \<and> concerns aid recipient \<and> singular recipient"
    "\<forall> d x. directs d \<longrightarrow> concerns d x \<longrightarrow> apprehends x"
  shows "(\<exists> x. singular x \<and> apprehends x) \<and> \<not> (\<forall> x. singular x \<longrightarrow> \<not> apprehends x)"
  using assms by blast

lemma an_individual_intellect_which_knows_itself_supplies_a_singular_object_of_knowledge:
  fixes mind :: "'subject"
    and reflection :: "'act"
    and exercises :: "'subject \<Rightarrow> 'act \<Rightarrow> bool"
    and apprehends :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and individual :: "'subject \<Rightarrow> bool"
  assumes "exercises mind reflection"
    "\<forall> x t. exercises x t \<longrightarrow> individual x"
    "apprehends mind mind"
  shows "(\<exists> x. individual x \<and> apprehends mind x) \<and> \<not> (\<forall> x. individual x \<longrightarrow> \<not> apprehends mind x)"
  using assms by blast

lemma a_transfer_of_every_sensory_power_in_its_same_mode_would_give_direct_intellectual_knowledge_of_this_individual:
  fixes thing :: "'object"
    and concrete abstracted :: "'mode"
    and sense intellect :: "'object \<Rightarrow> 'mode \<Rightarrow> bool"
  assumes "sense thing concrete"
    "intellect thing abstracted \<and> \<not> intellect thing concrete"
  shows "((\<forall> x m. sense x m \<longrightarrow> intellect x m) \<longrightarrow> intellect thing concrete) \<and> (\<exists> m. intellect thing m) \<and> \<not> (\<forall> x m. sense x m \<longrightarrow> intellect x m)"
  using assms by blast

lemma explaining_dense_and_rare_through_a_more_general_contrariety_reverses_the_perceptual_order:
  fixes generalPair denseRare :: "'pair"
    and clearerToReason clearerToSense :: "'pair \<Rightarrow> 'pair \<Rightarrow> bool"
  assumes "clearerToReason generalPair denseRare"
    "clearerToSense denseRare generalPair"
    "\<forall> x y. clearerToSense x y \<longrightarrow> \<not> clearerToSense y x"
  shows "(clearerToReason generalPair denseRare \<and> \<not> clearerToSense generalPair denseRare) \<and> \<not> (\<forall> x y. clearerToReason x y \<longrightarrow> clearerToSense x y)"
  using assms by blast

lemma abstraction_preserves_the_nature_shared_by_socrates_and_plato_while_the_image_supplies_a_distinct_singular_reference:
  fixes socrates plato :: "'subject"
    and human :: "'form"
    and image :: "'image"
    and nature :: "'subject \<Rightarrow> 'form"
    and depicts :: "'image \<Rightarrow> 'subject \<Rightarrow> bool"
    and consulted :: "'image \<Rightarrow> bool"
    and indirect directUniversal individual :: "'subject \<Rightarrow> bool"
  assumes "nature socrates = human \<and> nature plato = human"
    "socrates \<noteq> plato"
    "depicts image socrates"
    "consulted image"
    "\<forall> i x. consulted i \<longrightarrow> depicts i x \<longrightarrow> indirect x"
    "individual socrates"
    "\<forall> x. individual x \<longrightarrow> \<not> directUniversal x"
  shows "(indirect socrates \<and> \<not> directUniversal socrates) \<and> (nature socrates = human \<and> \<not> (\<forall> x. nature x = human \<longrightarrow> x = socrates))"
  proof -
  note h = indirect_singular_knowledge_through_a_return_to_the_image[where socrates=socrates and image=image and depicts=depicts and consulted=consulted and indirectlyKnown=indirect and directlyUniversal=directUniversal and singular=individual, OF assms(3-7)]
  show ?thesis using h assms(1,2) by blast
qed

lemma the_sweet_thing_actually_tasted_requires_a_singular_practical_minor_and_an_unimpeded_agent:
  fixes morsel :: "'food"
    and sweet oughtToTaste tastes :: "'food \<Rightarrow> bool"
    and canAct unimpeded :: "bool"
  assumes "\<forall> x. sweet x \<longrightarrow> oughtToTaste x"
    "sweet morsel"
    "\<forall> x. oughtToTaste x \<longrightarrow> canAct \<longrightarrow> unimpeded \<longrightarrow> tastes x"
    "canAct \<and> unimpeded"
  shows "(oughtToTaste morsel \<and> tastes morsel) \<and> \<not> (\<forall> p q. (\<forall> x. p x \<longrightarrow> q x) \<longrightarrow> q morsel)"
  proof -
  have outcome: "oughtToTaste morsel \<and> tastes morsel" using assms by blast
  have bad: "\<not> (\<forall>p q. (\<forall>x. p x \<longrightarrow> q x) \<longrightarrow> q morsel)" by auto
  show ?thesis using outcome bad by blast
qed

lemma the_intelligibility_of_this_immaterial_intellect_disproves_an_exclusion_of_all_singulars:
  fixes mind :: "'object"
    and singular material directlyIntelligible :: "'object \<Rightarrow> bool"
  assumes "singular mind \<and> directlyIntelligible mind"
    "\<forall> x. singular x \<longrightarrow> material x \<longrightarrow> \<not> directlyIntelligible x"
  shows "\<not> material mind \<and> \<not> (\<forall> x. singular x \<longrightarrow> \<not> directlyIntelligible x)"
  using assms by blast

lemma two_distinct_individuals_can_be_sensed_separately_and_understood_under_the_same_abstract_account:
  fixes first second :: "'object"
    and sensed :: "'object \<Rightarrow> bool"
    and account :: "'object \<Rightarrow> 'form"
  assumes "first \<noteq> second"
    "sensed first \<and> sensed second"
    "account first = account second"
  shows "(\<exists> x y. sensed x \<and> sensed y \<and> x \<noteq> y \<and> account x = account y) \<and> \<not> (\<forall> x y. account x = account y \<longrightarrow> x = y)"
  using assms by blast

end
