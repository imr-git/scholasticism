theory CausesXXVI
  imports Main
begin

text \<open>DM XXVI.1, paragraphs 3–5, 8–9. The effect cannot exceed what all its constituents together
    constitute or what the complete principal cause has the power to produce. A single instrument
    may contribute to something more perfect than itself. Particular chosen goals can also be
    inferior to what pursues them, though the rightly ordered ultimate end surpasses what is
    ordered to it.\<close>
lemma dm_26_01_perfection_of_cause_and_effect:
    fixes producesAsCompletePrincipalCause hasPowerAdequateToEffect surpasses contributesBeyondItsOwnPower canBeLessPerfect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and e total instrument :: "'a"
    assumes premise_adequacy: "producesAsCompletePrincipalCause total e"
      and premise_containment: "producesAsCompletePrincipalCause total e \<longrightarrow> hasPowerAdequateToEffect total e"
      and premise_limit: "hasPowerAdequateToEffect total e \<longrightarrow> \<not> surpasses e total"
      and premise_instrumental: "contributesBeyondItsOwnPower instrument e"
      and premise_elevation: "contributesBeyondItsOwnPower instrument e \<longrightarrow> canBeLessPerfect instrument e"
    shows "\<not> surpasses e total \<and> canBeLessPerfect instrument e"
  using assms by blast

text \<open>DM XXVI.2, paragraphs 3–8, 13–15. If the effect depends on the cause, the cause has
    explanatory priority in that respect. Acting as a cause need not begin earlier in time. A
    form and the substance it constitutes can exist together, even though an agent may possess
    its productive power before exercising it.\<close>
lemma dm_26_02_causal_priority:
    fixes currentlyGivesFormTo dependsOnItsConstitutingForm priorAsGroundOfDependence simultaneousInTime temporallyPrior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and f e :: "'a"
    assumes premise_constitution: "currentlyGivesFormTo f e"
      and premise_dependence: "currentlyGivesFormTo f e \<longrightarrow> dependsOnItsConstitutingForm e f"
      and premise_priority: "dependsOnItsConstitutingForm e f \<longrightarrow> priorAsGroundOfDependence f e"
      and premise_simultaneous: "currentlyGivesFormTo f e \<longrightarrow> simultaneousInTime f e"
      and premise_time: "simultaneousInTime f e \<longrightarrow> \<not> temporallyPrior f e"
    shows "priorAsGroundOfDependence f e \<and> \<not> temporallyPrior f e"
  using assms by blast

text \<open>DM XXVI.3, paragraphs 3–7, 9–13. An effect has a producer, and the producer acts for an end.
    Producing the effect and making it worth producing are therefore distinct causal roles even
    if one thing fills both. Several agents can also cooperate at different levels without there
    being several complete intrinsic forms of the same thing.\<close>
lemma dm_26_03_several_causes:
    fixes caused :: "'a \<Rightarrow> bool"
      and efficientlyProduces finalCauseOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and actsFor :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and e :: "'a"
    assumes premise_effect: "caused e"
      and premise_source: "caused e \<longrightarrow> (\<exists> a. efficientlyProduces a e)"
      and premise_order: "\<forall> a. efficientlyProduces a e \<longrightarrow> (\<exists> g. actsFor a e g)"
      and premise_finality: "\<forall> a g. actsFor a e g \<longrightarrow> finalCauseOf g e"
    shows "\<exists> a g. efficientlyProduces a e \<and> finalCauseOf g e"
  using assms by blast

text \<open>DM XXVI.4, paragraphs 9–14, 17–19. Two agents acting at the same level can each have enough
    power to produce the whole effect. In an ordinary shared action, each nevertheless
    contributes only part of its production. Suárez allows an extraordinary case of two complete
    causes acting through distinct actions. One and the same dependence cannot belong wholly and
    independently to both.\<close>
lemma dm_26_04_simultaneous_total_causes:
    fixes distinctAgentsAtSameLevel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and naturallyJointlyProduce sharedAction partialContributors independentlyCompleteCausesOfOneAction :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a b e :: "'a"
    assumes premise_coordinate: "distinctAgentsAtSameLevel a b"
      and premise_natural: "naturallyJointlyProduce a b e \<longrightarrow> sharedAction a b e"
      and premise_partial_action: "distinctAgentsAtSameLevel a b \<and> sharedAction a b e \<longrightarrow> partialContributors a b e"
      and premise_total: "independentlyCompleteCausesOfOneAction a b e \<longrightarrow> \<not> sharedAction a b e"
    shows "naturallyJointlyProduce a b e \<longrightarrow> partialContributors a b e \<and> \<not> independentlyCompleteCausesOfOneAction a b e"
  using assms by blast

text \<open>DM XXVI.4, paragraphs 9–14, 17–19. Suárez allows, as a metaphysical possibility beyond
    ordinary nature, two distinct productive actions that each account fully for the same
    individual effect in their respective orders. The fact that the effect is numerically one
    therefore cannot by itself establish that there was only one action.\<close>
lemma dm_26_04_extraordinary_double_production:
    fixes totalDependence :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a b actA actB e :: "'a"
    assumes premise_first: "totalDependence actA e a"
      and premise_second: "totalDependence actB e b"
      and premise_coordinate: "a \<noteq> b"
      and premise_source: "\<forall> x y z. totalDependence x e y \<and> totalDependence x e z \<longrightarrow> y = z"
    shows "actA \<noteq> actB \<and> (\<exists> x. totalDependence x e a) \<and> (\<exists> y. totalDependence y e b)"
  using assms by metis

text \<open>DM XXVI.5, paragraphs 14–19, 23–28. Suárez judges it more probable that the same individual
    effect could alternatively have been produced by numerically different agents. Which agent
    actually produces it depends on which power is exercised with divine cooperation. The
    conclusion concerns alternative possibilities for one effect.\<close>
lemma dm_26_05_alternative_total_causes:
    fixes canSupplyFullPerfection canActInAlternativeCircumstances couldProduceAlone :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a b e :: "'a"
    assumes premise_alternatives: "canSupplyFullPerfection a e \<and> canSupplyFullPerfection b e"
      and premise_circumstances: "canActInAlternativeCircumstances a e \<and> canActInAlternativeCircumstances b e"
      and premise_production: "\<forall> x. canSupplyFullPerfection x e \<and> canActInAlternativeCircumstances x e \<longrightarrow> couldProduceAlone x e"
      and premise_distinct: "a \<noteq> b"
    shows "\<exists> x y. x \<noteq> y \<and> couldProduceAlone x e \<and> couldProduceAlone y e"
  using assms by blast

text \<open>DM XXVI.6, paragraphs 2–7, 10–14. One power can produce several partial effects or produce
    different effects successively. A free agent can choose between contrary outcomes. The same
    recipient can acquire contrary forms successively, although incompatible forms cannot
    characterize it at once in the same respect. Each form supplies its own determinate
    character.\<close>
lemma dm_26_06_plurality_and_contraries:
    fixes freeToChooseOpposedOutcomes presentInSubjectAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and canProduce contraries :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a p q s t :: "'a"
    assumes premise_liberty: "freeToChooseOpposedOutcomes a p q"
      and premise_options: "freeToChooseOpposedOutcomes a p q \<longrightarrow> canProduce a p \<and> canProduce a q"
      and premise_opposition: "contraries p q"
      and premise_incompatibility: "contraries p q \<longrightarrow> \<not> (presentInSubjectAt p s t \<and> presentInSubjectAt q s t)"
    shows "canProduce a p \<and> canProduce a q \<and> \<not> (presentInSubjectAt p s t \<and> presentInSubjectAt q s t)"
  using assms by blast

end
