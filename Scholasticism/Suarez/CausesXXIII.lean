import Aesop

namespace Suarez.Causes

/-- DM XXIII.1, §§7–14. A sculptor can desire a figure before it has been carved. The good as the
    sculptor understands it can already explain the desire. This is a real dependence of the act
    on its end. Suárez calls the end’s attraction a metaphorical motion because it moves the will
    through the good as understood. -/
theorem dm_23_01_reality_of_final_causation {α : Type u}
    (motivatedByGood dependsOnGoodAsIntended finalCause : α → α → Prop)
    (alreadyAttained : α → Prop)
    (intendedGood desire : α)
    (elicitation : motivatedByGood desire intendedGood)
    (dependence : motivatedByGood desire intendedGood → dependsOnGoodAsIntended desire intendedGood)
    (cause : dependsOnGoodAsIntended desire intendedGood → finalCause intendedGood desire)
    (execution : ¬ alreadyAttained intendedGood) :
    finalCause intendedGood desire ∧ ¬ alreadyAttained intendedGood := by
  aesop

/-- DM XXIII.2, §§2–9. In seeking someone’s health, both health and the person whose health it is
    can move the will. The two can form a single aim. Which has priority depends on the agent’s
    love, including whether the good is sought for the agent or disinterestedly for another. -/
theorem dm_23_02_good_and_beneficiary {α : Type u}
    (pursuesForItsGood lovesForOwnSake attractsWill servesAsEnd : α → α → Prop)
    (health person act : α)
    (restoration : pursuesForItsGood act health)
    (beneficiary : lovesForOwnSake act person)
    (motive : ∀ x, pursuesForItsGood act x ∨ lovesForOwnSake act x → attractsWill x act)
    (end_role : ∀ x, attractsWill x act → servesAsEnd x act) :
    servesAsEnd health act ∧ servesAsEnd person act := by
  aesop

/-- DM XXIII.2, §§9–13. An agent can seek a good that already exists. What the agent does may
    attain the good without producing it. Suárez uses this distinction to explain how God can be
    the object of creaturely striving while the creature’s act of attainment is something it
    brings about. -/
theorem dm_23_02_object_and_attainment {α : Type u}
    (seeksExistingGood producesBySeeking actOfAttainmentFor goodSoughtBy : α → α → Prop)
    (attainsBy : α → α → α → Prop)
    (a g operation : α)
    (objective : seeksExistingGood a g)
    (existing : seeksExistingGood a g → ¬ producesBySeeking a g)
    (attainment : attainsBy a g operation)
    (formal : seeksExistingGood a g ∧ attainsBy a g operation → actOfAttainmentFor operation a)
    (object : seeksExistingGood a g → goodSoughtBy g a) :
    goodSoughtBy g a ∧ actOfAttainmentFor operation a ∧ ¬ producesBySeeking a g := by
  aesop

/-- DM XXIII.3, §§5–8, 14–16. A valued good can explain the decision to pursue it, the choice and
    use of means, and the delight taken in attaining it. These acts differ, yet each depends in
    its own way on the same good. The end can thus explain both what the agent intends and what
    the agent does. -/
theorem dm_23_03_effects_of_the_end {α : Type u}
    (forSakeOf attractedBy explainedByEnd : α → α → Prop)
    (intendedGood use choice love joy : α)
    (execution : forSakeOf use intendedGood ∧ forSakeOf choice intendedGood)
    (affection : attractedBy love intendedGood ∧ attractedBy joy intendedGood)
    (finality : ∀ x, forSakeOf x intendedGood ∨ attractedBy x intendedGood → explainedByEnd x intendedGood) :
    explainedByEnd use intendedGood ∧ explainedByEnd choice intendedGood ∧ explainedByEnd love intendedGood ∧ explainedByEnd joy intendedGood := by
  aesop

/-- DM XXIII.4, §§8–12. The end exercises its attraction when the agent actually wills something
    because it appears good. One and the same act has a producer, the will that chooses, and an
    end, the good that makes the choice intelligible. These explanations can both apply to one
    choice. -/
theorem dm_23_04_exercise_of_attraction {α : Type u}
    (elicits attractedBy efficientSource goodActuallyMotivates actuallyWills : α → α → Prop)
    (w act g : α)
    (act_rule : elicits w act ∧ attractedBy act g)
    (efficiency : elicits w act → efficientSource w act)
    (finality : attractedBy act g → goodActuallyMotivates g act)
    (exercise : goodActuallyMotivates g act → actuallyWills w act) :
    efficientSource w act ∧ goodActuallyMotivates g act ∧ actuallyWills w act := by
  aesop

/-- DM XXIII.5, §§7–9, 12–16. A person can take something harmful to be fitting and desirable for
    its own sake. That error can explain the choice because it presents the object as good. Evil
    considered solely as evil offers no such motive. A purely useful means draws its appeal from
    the further good it serves. -/
theorem dm_23_05_apparent_good {α : Type u}
    (judgedWorthwhileInItself canMotivateAsAnEnd trulyGoodFor merelyUsefulAsSuch : α → α → Prop)
    (a g : α)
    (appearance : judgedWorthwhileInItself a g)
    (goodness : judgedWorthwhileInItself a g → canMotivateAsAnEnd g a)
    (error : ¬ trulyGoodFor g a)
    (criterion : merelyUsefulAsSuch g a → ¬ judgedWorthwhileInItself a g) :
    canMotivateAsAnEnd g a ∧ ¬ trulyGoodFor g a ∧ ¬ merelyUsefulAsSuch g a := by
  aesop

/-- DM XXIII.6, §§5–12, 16–18. When an agent wants something solely for its usefulness, its
    appeal depends on a further good. The same thing may also attract the agent for a quality
    valued in its own right. The object chosen can therefore be a means, even though what moves
    the will is the good the agent sees in choosing it. -/
theorem dm_23_06_means_and_ends {α : Type u}
    (solelyForFurtherGood lovedForItselfUnder canServeAsEndUnder : α → α → Prop)
    (x useful valued : α)
    (means : solelyForFurtherGood x useful)
    (borrowed : solelyForFurtherGood x useful → ¬ lovedForItselfUnder x useful)
    (motive : ∀ r, canServeAsEndUnder x r ↔ lovedForItselfUnder x r)
    (other_aspect : lovedForItselfUnder x valued) :
    ¬ canServeAsEndUnder x useful ∧ canServeAsEndUnder x valued := by
  aesop

/-- DM XXIII.7, §§2–4, 7–11. An object can move the will as an end only if the agent recognizes
    some good in it. Judging that the object is worth choosing can supply that condition while
    leaving the agent free to refrain. A judgment that compels this particular choice would close
    the alternative. -/
theorem dm_23_07_knowledge_of_the_end {α : Type u}
    (movesWillAsEnd presentedAsGood understood canWithhold determinesChoiceByJudgment : α → α → Prop)
    (g a : α)
    (attraction : movesWillAsEnd g a → presentedAsGood g a)
    (knowledge : presentedAsGood g a → understood g a)
    (indifference : movesWillAsEnd g a ∧ canWithhold a g)
    (necessitation : determinesChoiceByJudgment a g → ¬ canWithhold a g) :
    understood g a ∧ ¬ determinesChoiceByJudgment a g := by
  aesop

/-- DM XXIII.8, §§7–10, 13. The agent wants the thing presented as fitting, and must grasp its
    apparent fittingness for it to motivate action. The object can therefore attract the agent
    before it exists outside thought or before the agent has attained it. -/
theorem dm_23_08_goodness_and_apprehension {α : Type u}
    (movedByEnd understandsAsFitting wantsTheThingItself cognitivelyPresent : α → α → Prop)
    (externallyExistsYet : α → Prop)
    (a g : α)
    (attraction : movedByEnd a g)
    (application : movedByEnd a g → understandsAsFitting a g ∧ wantsTheThingItself a g)
    (condition : understandsAsFitting a g → cognitivelyPresent a g)
    (unattained : ¬ externallyExistsYet g) :
    cognitivelyPresent a g ∧ wantsTheThingItself a g ∧ ¬ externallyExistsYet g := by
  aesop

/-- DM XXIII.9, §§3–4, 8–10. Divine goodness can explain the ordering of the effects God
    produces. Suárez denies that an end causes God’s own act of willing, since such a cause would
    make that act intrinsically dependent. He can therefore give created effects a purpose
    without positing a prior cause that moves the divine will. -/
theorem dm_23_09_ends_in_divine_action {α : Type u}
    (dependsForOwnRealityOn causesGodsWilling finalCauseOf : α → α → Prop)
    (producesForSakeOf : α → α → α → Prop)
    (god goodness act effect : α)
    (sufficiency : ¬ dependsForOwnRealityOn god goodness)
    (immanent : causesGodsWilling goodness act → dependsForOwnRealityOn god goodness)
    (outward : producesForSakeOf god effect goodness)
    (order : producesForSakeOf god effect goodness → finalCauseOf goodness effect) :
    ¬ causesGodsWilling goodness act ∧ finalCauseOf goodness effect := by
  aesop

/-- DM XXIII.10, §§4–12, 14–15. For an inanimate process to have a goal, Suárez assigns its
    direction to an ordering intellect. An obstacle can prevent the process from reaching its
    goal and still presuppose that direction. Animals can themselves perceive and desire a
    sensible good without reasoning about a means as a means to an end. -/
theorem dm_23_10_direction_of_natural_agents {α : Type u}
    (orderedToByIntellect actsForEnd perceivesSomeGood activelyDesires actsUnderAttractionOfGood comparesMeansAsMeans : α → α → Prop)
    (natural animal g : α)
    (direction : orderedToByIntellect natural g)
    (order : orderedToByIntellect natural g → actsForEnd natural g)
    (animal_rule : perceivesSomeGood animal g ∧ activelyDesires animal g)
    (attraction : perceivesSomeGood animal g ∧ activelyDesires animal g → actsUnderAttractionOfGood animal g)
    (comparison : ¬ comparesMeansAsMeans animal g) :
    actsForEnd natural g ∧ actsUnderAttractionOfGood animal g ∧ ¬ comparesMeansAsMeans animal g := by
  aesop

end Suarez.Causes
