theory CausesXXIII
  imports Main
begin

text \<open>DM XXIII.1, paragraphs 7–14. A sculptor can desire a figure before it has been carved. The
    good as the sculptor understands it can already explain the desire. This is a real dependence
    of the act on its end. Suárez calls the end’s attraction a metaphorical motion because it
    moves the will through the good as understood.\<close>
lemma dm_23_01_reality_of_final_causation:
    fixes motivatedByGood dependsOnGoodAsIntended finalCause :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and alreadyAttained :: "'a \<Rightarrow> bool"
      and intendedGood desire :: "'a"
    assumes premise_elicitation: "motivatedByGood desire intendedGood"
      and premise_dependence: "motivatedByGood desire intendedGood \<longrightarrow> dependsOnGoodAsIntended desire intendedGood"
      and premise_cause: "dependsOnGoodAsIntended desire intendedGood \<longrightarrow> finalCause intendedGood desire"
      and premise_execution: "\<not> alreadyAttained intendedGood"
    shows "finalCause intendedGood desire \<and> \<not> alreadyAttained intendedGood"
  using assms by blast

text \<open>DM XXIII.2, paragraphs 2–9. In seeking someone’s health, both health and the person whose
    health it is can move the will. The two can form a single aim. Which has priority depends on
    the agent’s love, including whether the good is sought for the agent or disinterestedly for
    another.\<close>
lemma dm_23_02_good_and_beneficiary:
    fixes pursuesForItsGood lovesForOwnSake attractsWill servesAsEnd :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and health person act :: "'a"
    assumes premise_restoration: "pursuesForItsGood act health"
      and premise_beneficiary: "lovesForOwnSake act person"
      and premise_motive: "\<forall> x. pursuesForItsGood act x \<or> lovesForOwnSake act x \<longrightarrow> attractsWill x act"
      and premise_end_role: "\<forall> x. attractsWill x act \<longrightarrow> servesAsEnd x act"
    shows "servesAsEnd health act \<and> servesAsEnd person act"
  using assms by blast

text \<open>DM XXIII.2, paragraphs 9–13. An agent can seek a good that already exists. What the agent
    does may attain the good without producing it. Suárez uses this distinction to explain how
    God can be the object of creaturely striving while the creature’s act of attainment is
    something it brings about.\<close>
lemma dm_23_02_object_and_attainment:
    fixes seeksExistingGood producesBySeeking actOfAttainmentFor goodSoughtBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and attainsBy :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a g operation :: "'a"
    assumes premise_objective: "seeksExistingGood a g"
      and premise_existing: "seeksExistingGood a g \<longrightarrow> \<not> producesBySeeking a g"
      and premise_attainment: "attainsBy a g operation"
      and premise_formal: "seeksExistingGood a g \<and> attainsBy a g operation \<longrightarrow> actOfAttainmentFor operation a"
      and premise_object: "seeksExistingGood a g \<longrightarrow> goodSoughtBy g a"
    shows "goodSoughtBy g a \<and> actOfAttainmentFor operation a \<and> \<not> producesBySeeking a g"
  using assms by blast

text \<open>DM XXIII.3, paragraphs 5–8, 14–16. A valued good can explain the decision to pursue it, the
    choice and use of means, and the delight taken in attaining it. These acts differ, yet each
    depends in its own way on the same good. The end can thus explain both what the agent intends
    and what the agent does.\<close>
lemma dm_23_03_effects_of_the_end:
    fixes forSakeOf attractedBy explainedByEnd :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and intendedGood use choice love joy :: "'a"
    assumes premise_execution: "forSakeOf use intendedGood \<and> forSakeOf choice intendedGood"
      and premise_affection: "attractedBy love intendedGood \<and> attractedBy joy intendedGood"
      and premise_finality: "\<forall> x. forSakeOf x intendedGood \<or> attractedBy x intendedGood \<longrightarrow> explainedByEnd x intendedGood"
    shows "explainedByEnd use intendedGood \<and> explainedByEnd choice intendedGood \<and> explainedByEnd love intendedGood \<and> explainedByEnd joy intendedGood"
  using assms by blast

text \<open>DM XXIII.4, paragraphs 8–12. The end exercises its attraction when the agent actually wills
    something because it appears good. One and the same act has a producer, the will that
    chooses, and an end, the good that makes the choice intelligible. These explanations can both
    apply to one choice.\<close>
lemma dm_23_04_exercise_of_attraction:
    fixes elicits attractedBy efficientSource goodActuallyMotivates actuallyWills :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w act g :: "'a"
    assumes premise_act_rule: "elicits w act \<and> attractedBy act g"
      and premise_efficiency: "elicits w act \<longrightarrow> efficientSource w act"
      and premise_finality: "attractedBy act g \<longrightarrow> goodActuallyMotivates g act"
      and premise_exercise: "goodActuallyMotivates g act \<longrightarrow> actuallyWills w act"
    shows "efficientSource w act \<and> goodActuallyMotivates g act \<and> actuallyWills w act"
  using assms by blast

text \<open>DM XXIII.5, paragraphs 7–9, 12–16. A person can take something harmful to be fitting and
    desirable for its own sake. That error can explain the choice because it presents the object
    as good. Evil considered solely as evil offers no such motive. A purely useful means draws
    its appeal from the further good it serves.\<close>
lemma dm_23_05_apparent_good:
    fixes judgedWorthwhileInItself canMotivateAsAnEnd trulyGoodFor merelyUsefulAsSuch :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a g :: "'a"
    assumes premise_appearance: "judgedWorthwhileInItself a g"
      and premise_goodness: "judgedWorthwhileInItself a g \<longrightarrow> canMotivateAsAnEnd g a"
      and premise_error: "\<not> trulyGoodFor g a"
      and premise_criterion: "merelyUsefulAsSuch g a \<longrightarrow> \<not> judgedWorthwhileInItself a g"
    shows "canMotivateAsAnEnd g a \<and> \<not> trulyGoodFor g a \<and> \<not> merelyUsefulAsSuch g a"
  using assms by blast

text \<open>DM XXIII.6, paragraphs 5–12, 16–18. When an agent wants something solely for its usefulness,
    its appeal depends on a further good. The same thing may also attract the agent for a quality
    valued in its own right. The object chosen can therefore be a means, even though what moves
    the will is the good the agent sees in choosing it.\<close>
lemma dm_23_06_means_and_ends:
    fixes solelyForFurtherGood lovedForItselfUnder canServeAsEndUnder :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and x useful valued :: "'a"
    assumes premise_means: "solelyForFurtherGood x useful"
      and premise_borrowed: "solelyForFurtherGood x useful \<longrightarrow> \<not> lovedForItselfUnder x useful"
      and premise_motive: "\<forall> r. canServeAsEndUnder x r \<longleftrightarrow> lovedForItselfUnder x r"
      and premise_other_aspect: "lovedForItselfUnder x valued"
    shows "\<not> canServeAsEndUnder x useful \<and> canServeAsEndUnder x valued"
  using assms by blast

text \<open>DM XXIII.7, paragraphs 2–4, 7–11. An object can move the will as an end only if the agent
    recognizes some good in it. Judging that the object is worth choosing can supply that
    condition while leaving the agent free to refrain. A judgment that compels this particular
    choice would close the alternative.\<close>
lemma dm_23_07_knowledge_of_the_end:
    fixes movesWillAsEnd presentedAsGood understood canWithhold determinesChoiceByJudgment :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and g a :: "'a"
    assumes premise_attraction: "movesWillAsEnd g a \<longrightarrow> presentedAsGood g a"
      and premise_knowledge: "presentedAsGood g a \<longrightarrow> understood g a"
      and premise_indifference: "movesWillAsEnd g a \<and> canWithhold a g"
      and premise_necessitation: "determinesChoiceByJudgment a g \<longrightarrow> \<not> canWithhold a g"
    shows "understood g a \<and> \<not> determinesChoiceByJudgment a g"
  using assms by blast

text \<open>DM XXIII.8, paragraphs 7–10, 13. The agent wants the thing presented as fitting, and must
    grasp its apparent fittingness for it to motivate action. The object can therefore attract
    the agent before it exists outside thought or before the agent has attained it.\<close>
lemma dm_23_08_goodness_and_apprehension:
    fixes movedByEnd understandsAsFitting wantsTheThingItself cognitivelyPresent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and externallyExistsYet :: "'a \<Rightarrow> bool"
      and a g :: "'a"
    assumes premise_attraction: "movedByEnd a g"
      and premise_application: "movedByEnd a g \<longrightarrow> understandsAsFitting a g \<and> wantsTheThingItself a g"
      and premise_condition: "understandsAsFitting a g \<longrightarrow> cognitivelyPresent a g"
      and premise_unattained: "\<not> externallyExistsYet g"
    shows "cognitivelyPresent a g \<and> wantsTheThingItself a g \<and> \<not> externallyExistsYet g"
  using assms by blast

text \<open>DM XXIII.9, paragraphs 3–4, 8–10. Divine goodness can explain the ordering of the effects God
    produces. Suárez denies that an end causes God’s own act of willing, since such a cause would
    make that act intrinsically dependent. He can therefore give created effects a purpose
    without positing a prior cause that moves the divine will.\<close>
lemma dm_23_09_ends_in_divine_action:
    fixes dependsForOwnRealityOn causesGodsWilling finalCauseOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and producesForSakeOf :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and god goodness act effect :: "'a"
    assumes premise_sufficiency: "\<not> dependsForOwnRealityOn god goodness"
      and premise_immanent: "causesGodsWilling goodness act \<longrightarrow> dependsForOwnRealityOn god goodness"
      and premise_outward: "producesForSakeOf god effect goodness"
      and premise_order: "producesForSakeOf god effect goodness \<longrightarrow> finalCauseOf goodness effect"
    shows "\<not> causesGodsWilling goodness act \<and> finalCauseOf goodness effect"
  using assms by blast

text \<open>DM XXIII.10, paragraphs 4–12, 14–15. For an inanimate process to have a goal, Suárez assigns
    its direction to an ordering intellect. An obstacle can prevent the process from reaching its
    goal and still presuppose that direction. Animals can themselves perceive and desire a
    sensible good without reasoning about a means as a means to an end.\<close>
lemma dm_23_10_direction_of_natural_agents:
    fixes orderedToByIntellect actsForEnd perceivesSomeGood activelyDesires actsUnderAttractionOfGood comparesMeansAsMeans :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and natural animal g :: "'a"
    assumes premise_direction: "orderedToByIntellect natural g"
      and premise_order: "orderedToByIntellect natural g \<longrightarrow> actsForEnd natural g"
      and premise_animal_rule: "perceivesSomeGood animal g \<and> activelyDesires animal g"
      and premise_attraction: "perceivesSomeGood animal g \<and> activelyDesires animal g \<longrightarrow> actsUnderAttractionOfGood animal g"
      and premise_comparison: "\<not> comparesMeansAsMeans animal g"
    shows "actsForEnd natural g \<and> actsUnderAttractionOfGood animal g \<and> \<not> comparesMeansAsMeans animal g"
  using assms by blast

end
