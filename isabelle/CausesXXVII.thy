theory CausesXXVII
  imports Main
begin

text \<open>DM XXVII.1, paragraphs 2–9. Form gives matter its determinate substantial character, which is
    why Suárez ranks form above matter in that respect. A good can move an agent to act and so
    have priority where purposes are concerned. The highest degree of productive causation and
    the highest degree of final causation can belong to the same being.\<close>
lemma dm_27_01_orders_of_causal_perfection:
    fixes substantialActOf ranksHigherAsConstituent movesToAct priorInIntention sameSupremeBeingCanExercise :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and form matter intendedGood agent :: "'a"
    assumes premise_actualization: "substantialActOf form matter"
      and premise_perfection: "substantialActOf form matter \<longrightarrow> ranksHigherAsConstituent form matter"
      and premise_attraction: "movesToAct intendedGood agent"
      and premise_order: "movesToAct intendedGood agent \<longrightarrow> priorInIntention intendedGood agent"
      and premise_supreme: "sameSupremeBeingCanExercise intendedGood agent"
    shows "ranksHigherAsConstituent form matter \<and> priorInIntention intendedGood agent \<and> sameSupremeBeingCanExercise intendedGood agent"
  using assms by blast

text \<open>DM XXVII.2, paragraphs 4–7, 15–19, 24. An intended work can explain why the maker acts, and
    the maker can produce that very work. The work has priority in intention and the maker in
    production. Suárez also allows reciprocal dependence between matter and form in different
    respects. Strict priority in a single respect would rule out a causal circle in that respect.\<close>
lemma dm_27_02_reciprocal_causes:
    fixes movesToAct realizes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and priorIn :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and intendedGood agent intention execution :: "'a"
    assumes premise_finality: "movesToAct intendedGood agent"
      and premise_efficiency: "realizes agent intendedGood"
      and premise_first: "movesToAct intendedGood agent \<longrightarrow> priorIn intendedGood agent intention"
      and premise_second: "realizes agent intendedGood \<longrightarrow> priorIn agent intendedGood execution"
      and premise_asymmetry: "\<forall> r. priorIn intendedGood agent r \<longrightarrow> \<not> priorIn agent intendedGood r"
    shows "priorIn intendedGood agent intention \<and> priorIn agent intendedGood execution \<and> intention \<noteq> execution"
  using assms by metis

text \<open>DM XXVII.2, paragraphs 4–6, 15–19, 24. A material form needs matter as its bearer. Matter
    needs the form to have this particular substantial character. Each dependence has its own
    object, so neither makes something prior to itself in the same respect. A rational soul needs
    matter to exercise its role as the body’s form, which limits how far the example extends.\<close>
lemma dm_27_02_reciprocal_intrinsic_dependence:
    fixes educedMaterialFormOf dependsForInherence substantialActOf dependsForItsDeterminateForm survivesAsAConstituentAfterLoss receivesItsExistenceAsConstituentFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and f m :: "'a"
    assumes premise_reception: "educedMaterialFormOf f m \<longrightarrow> dependsForInherence f m"
      and premise_actualization: "substantialActOf f m \<longrightarrow> dependsForItsDeterminateForm m f"
      and premise_united: "educedMaterialFormOf f m \<and> substantialActOf f m"
      and premise_persistence: "survivesAsAConstituentAfterLoss m f"
      and premise_continuity: "survivesAsAConstituentAfterLoss m f \<longrightarrow> \<not> receivesItsExistenceAsConstituentFrom m f"
    shows "dependsForInherence f m \<and> dependsForItsDeterminateForm m f \<and> \<not> receivesItsExistenceAsConstituentFrom m f"
  using assms by blast

end
