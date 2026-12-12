theory Substances29
  imports Main
begin

text \<open>The dispute separates three claims with different burdens of proof. There is an unproduced being,
  one source accounts for the observable world, and there could be only one such independent
  being.\<close>

text \<open>DM XXIX.1, paragraphs 18--32, 38--42.\<close>
theorem uncaused_source_from_dependence:
  fixes RealBeing CausesEntireOrder :: "'a \<Rightarrow> bool"
    and Produces :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes external_source_principle: "(\<forall> x. RealBeing x \<longrightarrow> (\<exists> y. Produces y x)) \<longrightarrow> (\<exists> z. \<not> RealBeing z \<and> CausesEntireOrder z)"
      and causes_are_real: "\<forall> z. CausesEntireOrder z \<longrightarrow> RealBeing z"
  shows "\<exists> x. RealBeing x \<and> \<not> (\<exists> y. Produces y x)"
  using assms by blast

text \<open>DM XXIX.1, paragraphs 26--34.\<close>
theorem intermediate_causes_with_a_first_source:
  fixes Produces CausallyDerivesFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and Intermediate :: "'a \<Rightarrow> bool"
    and g :: 'a
  assumes first_unproduced: "\<not> (\<exists> y. Produces y g)"
      and intermediate_derivation: "\<forall> x. Intermediate x \<longrightarrow> CausallyDerivesFrom x g"
      and intermediate_production: "\<forall> x. Intermediate x \<longrightarrow> (\<exists> y. Produces y x)"
  shows "\<exists> z. (\<not> (\<exists> y. Produces y z)) \<and> (\<not> Intermediate z) \<and> (\<forall> x. Intermediate x \<longrightarrow> CausallyDerivesFrom x z)"
  using assms by blast

text \<open>DM XXIX.1, paragraphs 26--29.\<close>
theorem the_totality_of_dependent_beings:
  fixes RealBeing DependentTotality :: "'a \<Rightarrow> bool"
    and InTotality EfficientCauseOf CauseOfTotality :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and t :: 'a
  assumes nonempty: "\<exists> x. RealBeing x"
      and exhaustive_membership: "\<forall> x. InTotality x t \<longleftrightarrow> RealBeing x"
      and collective_dependence: "(\<exists> x. InTotality x t) \<longrightarrow> (\<forall> x. InTotality x t \<longrightarrow> (\<exists> c. EfficientCauseOf c x)) \<longrightarrow> DependentTotality t"
      and external_source: "DependentTotality t \<longrightarrow> (\<exists> c. CauseOfTotality c t \<and> \<not> InTotality c t)"
      and causes_are_real: "\<forall> c. CauseOfTotality c t \<longrightarrow> RealBeing c"
  shows "\<exists> x. RealBeing x \<and> \<not> (\<exists> c. EfficientCauseOf c x)"
  using assms by blast

text \<open>DM XXIX.2, paragraphs 4--7, 18--30, 32--37.\<close>
theorem one_source_of_the_ordered_universe:
  fixes Produces :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and WithinNaturalInquiry BelongsToCreatedOrder :: "'a \<Rightarrow> bool"
    and g :: 'a
  assumes first_unproduced: "\<not> (\<exists> y. Produces y g)"
      and domain_restriction: "\<forall> x. WithinNaturalInquiry x \<longrightarrow> x \<noteq> g \<longrightarrow> BelongsToCreatedOrder x"
      and common_origin: "\<forall> x. BelongsToCreatedOrder x \<longrightarrow> Produces g x"
  shows "\<forall> x. WithinNaturalInquiry x \<longrightarrow> ((\<not> (\<exists> y. Produces y x)) \<longleftrightarrow> x = g)"
  using assms by (metis)

text \<open>DM XXIX.2, paragraphs 18--30.\<close>
theorem interlocking_orders_exclude_independent_local_sources:
  fixes IndependentSourceOf OrdersInterdependent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b u v :: 'a
  assumes first_source: "IndependentSourceOf a u"
      and second_source: "IndependentSourceOf b v"
      and interdependence: "OrdersInterdependent u v"
      and independent_sources_have_separate_domains: "\<forall> i j p q. IndependentSourceOf i p \<longrightarrow> IndependentSourceOf j q \<longrightarrow> i \<noteq> j \<longrightarrow> \<not> OrdersInterdependent p q"
  shows "a = b"
  using assms by (metis)

text \<open>DM XXIX.3, paragraphs 1--2, 8--14, 24--32.\<close>
theorem uniqueness_after_an_existence_proof:
  fixes ExistsNecessarilyThroughItself :: "'a \<Rightarrow> bool"
    and GroundsIndividualDifferenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes independent_existence: "ExistsNecessarilyThroughItself g"
      and differentiation_requires_ground: "\<forall> x. ExistsNecessarilyThroughItself x \<longrightarrow> x \<noteq> g \<longrightarrow> (\<exists> y. GroundsIndividualDifferenceOf y x)"
      and independence_excludes_ground: "\<forall> x y. ExistsNecessarilyThroughItself x \<longrightarrow> \<not> GroundsIndividualDifferenceOf y x"
  shows "\<exists> z. ExistsNecessarilyThroughItself z \<and> (\<forall> x. ExistsNecessarilyThroughItself x \<longrightarrow> x = z)"
  using assms by (metis)

text \<open>DM XXIX.3, paragraphs 8--14.\<close>
theorem intrinsic_singularity_excludes_multiplication:
  fixes ExistsByEssence EssentiallyThisIndividual :: "'a \<Rightarrow> bool"
    and SameNatureAs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes essential_existence: "ExistsByEssence g"
      and individual_identity_essential: "\<forall> x. ExistsByEssence x \<longrightarrow> EssentiallyThisIndividual x"
      and shared_nature_excludes_essential_individuality: "\<forall> x. (\<exists> y. SameNatureAs y x \<and> y \<noteq> x) \<longrightarrow> \<not> EssentiallyThisIndividual x"
  shows "\<forall> y. SameNatureAs y g \<longrightarrow> y = g"
  using assms by (metis)

end
