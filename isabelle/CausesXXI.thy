theory CausesXXI
  imports Main
begin

text \<open>DM XXI.1, paragraphs 5–6, 13–15. A creature owes its existence to a source at every instant
    at which it exists. If this dependence continues, God must actively sustain it throughout its
    existence. Permission to continue on its own would leave that present dependence unexplained.\<close>
lemma dm_21_01_continuous_divine_influx:
    fixes created :: "'a \<Rightarrow> bool"
      and existsAt hasReceivedExistenceAt needsGodsCurrentSustainingAction permittedToContinueUnaidedAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and x t :: "'a"
    assumes premise_creature: "created x \<and> existsAt x t"
      and premise_participation: "created x \<and> existsAt x t \<longrightarrow> hasReceivedExistenceAt x t"
      and premise_dependence: "hasReceivedExistenceAt x t \<longrightarrow> needsGodsCurrentSustainingAction x t"
      and premise_permission: "permittedToContinueUnaidedAt x t \<longrightarrow> \<not> needsGodsCurrentSustainingAction x t"
    shows "needsGodsCurrentSustainingAction x t \<and> \<not> permittedToContinueUnaidedAt x t"
  using assms by blast

text \<open>DM XXI.2, paragraphs 3–8. If the same agent continues the same contribution under the same
    conditions of material dependence, producing a thing and sustaining it can be a single
    continuing action. A change of agent or of material support can give a real ground for
    distinguishing the later action.\<close>
lemma dm_21_02_continued_production:
    fixes sameAgent sameMaterialDependence oneContinuingCausalContribution sameRealAction diverseAgents :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and production conservation :: "'a"
    assumes premise_continuity: "sameAgent production conservation \<and> sameMaterialDependence production conservation"
      and premise_influx: "sameAgent production conservation \<and> sameMaterialDependence production conservation \<longrightarrow> oneContinuingCausalContribution production conservation"
      and premise_act: "oneContinuingCausalContribution production conservation \<longrightarrow> sameRealAction production conservation"
      and premise_distinction: "sameRealAction production conservation \<longrightarrow> \<not> diverseAgents production conservation"
    shows "sameRealAction production conservation \<and> \<not> diverseAgents production conservation"
  using assms by blast

text \<open>DM XXI.2, paragraphs 8–10. Suppose the original producer ceases to act, or the effect’s
    dependence on matter changes. The later sustaining action can then differ from the original
    production, even though both account for the existence of the very same thing.\<close>
lemma dm_21_02_change_of_conserver:
    fixes differentEfficientSource differentMaterialContribution distinctCausalActions producesBeingOf maintainsBeingOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and givesAndSustainsSameExistence :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and first later e :: "'a"
    assumes premise_difference: "differentEfficientSource first later \<or> differentMaterialContribution first later"
      and premise_distinction: "differentEfficientSource first later \<or> differentMaterialContribution first later \<longrightarrow> distinctCausalActions first later"
      and premise_continuation: "producesBeingOf first e \<and> maintainsBeingOf later e"
      and premise_terminus: "producesBeingOf first e \<and> maintainsBeingOf later e \<longrightarrow> givesAndSustainsSameExistence first later e"
    shows "distinctCausalActions first later \<and> givesAndSustainsSameExistence first later e"
  using assms by blast

text \<open>DM XXI.3, paragraphs 2–6, 9–10, 14–19. A substance can outlast what generated it. Suárez
    argues that God sustains its existence as a substance. Some properties also survive the
    withdrawal of their producers. Light gives his counterexample to a general rule about
    properties. It depends on continuing illumination as well as on God.\<close>
lemma dm_21_03_created_conservers:
    fixes subsistsAfterWithdrawal needsContinuedActionOf dependsOnContinuedIllumination :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and createdAccident conservedByGod :: "'a \<Rightarrow> bool"
      and substance generator light sun :: "'a"
    assumes premise_substantial: "subsistsAfterWithdrawal substance generator"
      and premise_criterion: "\<forall> x y. needsContinuedActionOf x y \<longrightarrow> \<not> subsistsAfterWithdrawal x y"
      and premise_light_rule: "dependsOnContinuedIllumination light sun"
      and premise_illumination: "dependsOnContinuedIllumination light sun \<longrightarrow> needsContinuedActionOf light sun"
      and premise_divine: "createdAccident light \<and> (createdAccident light \<longrightarrow> conservedByGod light)"
    shows "\<not> needsContinuedActionOf substance generator \<and> needsContinuedActionOf light sun \<and> conservedByGod light"
  using assms by blast

text \<open>DM XXI.3, paragraphs 4–10. A substance can persist after a producer of its own kind has
    ceased to act. Suárez also rules out a different kind of secondary agent as its direct
    sustainer simply in respect of its substantial existence. The conclusion singles out God’s
    productive role and leaves intact the substance’s dependence on matter and form.\<close>
lemma dm_21_03_substantial_conservation:
    fixes createdSubstance :: "'a \<Rightarrow> bool"
      and perSeConservesSubstance univocalSecondary equivocalSecondary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and x god :: "'a"
    assumes premise_substance: "createdSubstance x"
      and premise_first: "createdSubstance x \<longrightarrow> perSeConservesSubstance god x"
      and premise_alternatives: "\<forall> a. perSeConservesSubstance a x \<longrightarrow> a = god \<or> univocalSecondary a x \<or> equivocalSecondary a x"
      and premise_univocal: "\<forall> a. univocalSecondary a x \<longrightarrow> \<not> perSeConservesSubstance a x"
      and premise_equivocal: "\<forall> a. equivocalSecondary a x \<longrightarrow> \<not> perSeConservesSubstance a x"
    shows "perSeConservesSubstance god x \<and> (\<forall> a. perSeConservesSubstance a x \<longrightarrow> a = god)"
  using assms by blast

end
