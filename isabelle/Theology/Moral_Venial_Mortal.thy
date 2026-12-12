theory Moral_Venial_Mortal
  imports Moral_Penal_Debt
begin

lemma reparability_is_relative_to_an_internal_principle:
  fixes losesEnd internallyReparable divinelyReparable :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "losesEnd a"
    "\<forall> x. losesEnd x \<longrightarrow> \<not> internallyReparable x"
    "divinelyReparable a"
  shows "\<not> internallyReparable a \<and> divinelyReparable a"
  using assms by blast

lemma an_end_can_give_a_light_act_a_grave_orientation:
  fixes lightByObject forGraveEnd aversion :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "lightByObject speech"
    "forGraveEnd speech"
    "\<forall> x. forGraveEnd x \<longrightarrow> aversion x"
  shows "\<exists> x. lightByObject x \<and> aversion x"
  using assms by blast

lemma habitual_small_disorders_can_remove_a_restraint:
  fixes accustomedToOmit weakensRestraint disposedToGrave :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "accustomedToOmit a"
    "\<forall> x. accustomedToOmit x \<longrightarrow> weakensRestraint x"
    "\<forall> x. weakensRestraint x \<longrightarrow> disposedToGrave x"
  shows "disposedToGrave a"
  using assms by blast

lemma aggregation_alone_cannot_supply_aversion_from_the_end:
  fixes present retainsEnd aversion :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. present a \<longrightarrow> retainsEnd a"
    "\<forall> a. retainsEnd a \<longrightarrow> \<not> aversion a"
  shows "\<not> (\<exists> a. present a \<and> aversion a)"
  using assms by blast

lemma a_species_changing_condition_exceeds_a_mere_circumstance:
  fixes merelyCircumstantial newSpecificDifference introducesAversion :: "'c \<Rightarrow> bool"
    and c :: "'c"
  assumes "introducesAversion c"
    "\<forall> x. introducesAversion x \<longrightarrow> newSpecificDifference x"
    "\<forall> x. merelyCircumstantial x \<longrightarrow> \<not> newSpecificDifference x"
  shows "\<not> merelyCircumstantial c"
  using assms by blast

lemma lack_of_deliberation_prevents_full_mortal_imputation:
  fixes graveKind deliberate fullyMortal :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "graveKind a"
    "\<not> deliberate a"
    "\<forall> x. fullyMortal x \<longrightarrow> deliberate x"
  shows "graveKind a \<and> \<not> fullyMortal a"
  using assms by blast

end
