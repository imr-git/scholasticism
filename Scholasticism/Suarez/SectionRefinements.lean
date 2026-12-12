import Scholasticism.Suarez.Foundations01
import Scholasticism.Suarez.Foundations02
import Scholasticism.Suarez.Foundations04
import Scholasticism.Suarez.Foundations05
import Scholasticism.Suarez.Foundations06
import Scholasticism.Suarez.Foundations07
import Scholasticism.Suarez.Foundations08
import Scholasticism.Suarez.Foundations09
import Scholasticism.Suarez.Foundations10
import Scholasticism.Suarez.Foundations11
import Scholasticism.Suarez.CausesXII
import Scholasticism.Suarez.CausesXIII
import Scholasticism.Suarez.CausesXV
import Scholasticism.Suarez.CausesXVI
import Scholasticism.Suarez.CausesXVII
import Scholasticism.Suarez.CausesXVIII
import Scholasticism.Suarez.CausesXIX
import Scholasticism.Suarez.CausesXX
import Scholasticism.Suarez.CausesXXI
import Scholasticism.Suarez.CausesXXII
import Scholasticism.Suarez.CausesXXIII
import Scholasticism.Suarez.CausesXXV
import Scholasticism.Suarez.CausesXXVI
import Scholasticism.Suarez.CausesXXVII
import Scholasticism.Suarez.Substances28
import Scholasticism.Suarez.Substances30
import Scholasticism.Suarez.Substances31
import Scholasticism.Suarez.Substances32
import Scholasticism.Suarez.Substances33
import Scholasticism.Suarez.Substances34
import Scholasticism.Suarez.Substances35
import Scholasticism.Suarez.Substances36
import Scholasticism.Suarez.Substances37
import Scholasticism.Suarez.Substances38
import Scholasticism.Suarez.Substances39
import Scholasticism.Suarez.AccidentsXL
import Scholasticism.Suarez.AccidentsXLIII
import Scholasticism.Suarez.AccidentsXLIV
import Scholasticism.Suarez.AccidentsXLV
import Scholasticism.Suarez.AccidentsXLVII
import Scholasticism.Suarez.AccidentsXLVIII
import Scholasticism.Suarez.AccidentsL
import Scholasticism.Suarez.AccidentsLIV

/-! Section conclusions with jointly weakened premises. Each declaration keeps the
original objects and conclusion. The accompanying table lists the old and new inputs. -/

/-- DM 1.2. -/
theorem Suarez.proper_aspects_of_metaphysics.withReducedPremises
    {α : Type u}
    (substanceAspect materialSpecies : α)
    (canBeIndependentOfMatter needed investigated : α → Prop)
    (scope : (canBeIndependentOfMatter substanceAspect ∨ needed substanceAspect → investigated substanceAspect) ∧
      (investigated materialSpecies → canBeIndependentOfMatter materialSpecies ∨ needed materialSpecies))
    (substanceAbstracts : canBeIndependentOfMatter substanceAspect)
    (materialAsSuch : ¬ canBeIndependentOfMatter materialSpecies ∧ ¬ needed materialSpecies)
    : investigated substanceAspect ∧ ¬ investigated materialSpecies := by
  aesop

/-- DM 1.3. -/
theorem Suarez.unity_of_metaphysics.withReducedPremises
    {α : Type u} {β : Type v}
    (inquiryIntoImmaterialSubstances inquiryIntoUniversalAttributes : α)
    (respectOfInquiry species : α → β)
    (sameAbstraction : respectOfInquiry inquiryIntoImmaterialSubstances = respectOfInquiry inquiryIntoUniversalAttributes)
    (criterionOfIdentity : respectOfInquiry inquiryIntoImmaterialSubstances = respectOfInquiry
      inquiryIntoUniversalAttributes → species inquiryIntoImmaterialSubstances = species
      inquiryIntoUniversalAttributes)
    : ∃ k, species inquiryIntoImmaterialSubstances = k ∧ species inquiryIntoUniversalAttributes = k := by
  aesop

/-- DM 1.4. -/
theorem Suarez.contemplation_and_service.withReducedPremises
    {α : Type u} {β : Type v}
    (metaphysics another : α)
    (immediateAim : α → β)
    (truth : β)
    (aimsAtPractice : α → Prop)
    (defends assists : α → α → Prop)
    (endsInTruth : immediateAim metaphysics = truth)
    (contemplation : immediateAim metaphysics = truth → ¬aimsAtPractice metaphysics)
    (defence : defends metaphysics another)
    (help : defends metaphysics another → assists metaphysics another)
    : ¬ aimsAtPractice metaphysics ∧ assists metaphysics another := by
  aesop

/-- DM 1.5. -/
theorem Suarez.metaphysics_as_wisdom.withReducedPremises
    {α : Type u}
    (metaphysics another : α)
    (truthForItself firstPrinciples firstCauses speculative wise independent subalternated : α → Prop)
    (marks : truthForItself metaphysics ∧ firstPrinciples metaphysics ∧ firstCauses metaphysics)
    (speculation : truthForItself metaphysics → speculative metaphysics)
    (wisdom : speculative metaphysics → firstPrinciples metaphysics → firstCauses metaphysics → wise metaphysics)
    (ownEvidence : independent another)
    (subalternation : subalternated another → ¬independent another)
    : speculative metaphysics ∧ wise metaphysics ∧ ¬ subalternated another := by
  aesop

/-- DM 1.6. -/
theorem Suarez.natural_desire_for_wisdom.withReducedPremises
    {α : Type u}
    (wisdom : α)
    (science speculative : α → Prop)
    (atLeastAsDesirable : α → α → Prop)
    (highestSpeculative : ∀ x, speculative x → atLeastAsDesirable wisdom x)
    (priorityForUnderstanding : ∀ x, science x → ∃ y, speculative y ∧ atLeastAsDesirable y x)
    (transitive : ∀ (y z : α), atLeastAsDesirable wisdom y → atLeastAsDesirable y z → atLeastAsDesirable wisdom z)
    : ∀ x, science x → atLeastAsDesirable wisdom x := by
  intro x scienceOfX
  obtain ⟨y, speculativeY, atLeastX⟩ := priorityForUnderstanding x scienceOfX
  exact transitive y x (highestSpeculative y speculativeY) atLeastX

/-- DM 2.1. -/
theorem Suarez.one_formal_concept.withReducedPremises
    {α : Type u} {β : Type v}
    (act : α)
    (substance accident : β)
    (conceivesAsBeing : α → β → Prop)
    (thoughtOfOnlyOneCategory : α → Prop)
    (commonAct : conceivesAsBeing act substance ∧ conceivesAsBeing act accident)
    (excludesGeneralThought : thoughtOfOnlyOneCategory act → ¬(conceivesAsBeing act substance ∧ conceivesAsBeing
      act accident))
    : ∃ a, conceivesAsBeing a substance ∧ conceivesAsBeing a accident ∧ ¬ thoughtOfOnlyOneCategory a := by
  aesop

/-- DM 2.2. -/
theorem Suarez.unity_of_objective_concept.withReducedPremises
    {α : Type u} {β : Type v}
    (beingAspect : β)
    (realBeing : α → Prop)
    (agreesIn fallsUnder : α → β → Prop)
    (commonRespect : ∀ x, realBeing x → agreesIn x beingAspect)
    (abstraction : (∀ (x : α), realBeing x → agreesIn x beingAspect) → ∀ (x : α), realBeing x → fallsUnder x beingAspect)
    : ∃ a, ∀ x, realBeing x → fallsUnder x a := by
  aesop

/-- DM 2.3. -/
theorem Suarez.no_separate_constituent_of_being.withReducedPremises
    {α : Type u} {β : Type v}
    (god : α)
    (beingAspect divineAspect : β)
    (abstractsFrom : β → β → Prop)
    (reallyDistinctIn : α → β → β → Prop)
    (precision : abstractsFrom beingAspect divineAspect)
    (simplicity : ¬reallyDistinctIn god beingAspect divineAspect)
    : ¬ (∀ a b, abstractsFrom a b → reallyDistinctIn god a b) := by
  aesop

/-- DM 4.1. -/
theorem Suarez.unity_adds_indivision.withReducedPremises
    {α : Type u}
    (being divided one : α → Prop)
    (x y : α)
    (unit : (being x ∧ ¬divided x → one x) ∧ (being y ∧ ¬divided y → one y))
    (individuals : being x ∧ being y)
    (undivided : ¬ divided x ∧ ¬ divided y)
    (distinct : x ≠ y)
    : one x ∧ one y ∧ x ≠ y := by
  aesop

/-- DM 4.2. -/
theorem Suarez.one_signifies_undivided_being.withReducedPremises
    {α : Type u}
    (being divided one : α → Prop)
    (emptyCaseObject : α)
    (account : one emptyCaseObject → being emptyCaseObject)
    (emptyCase : ¬ being emptyCaseObject ∧ ¬ divided emptyCaseObject)
    : ¬ (∀ x, one x ↔ ¬ divided x) := by
  exact Suarez.bare_indivision_fails_with_real_bearers account emptyCase

/-- DM 4.3. -/
theorem Suarez.intrinsic_and_accidental_unity.withReducedPremises
    {α : Type u}
    (whole heap : α)
    (intrinsicallyComplete unified oneInItsOwnRight unifiedByArrangement : α → Prop)
    (criterion : (intrinsicallyComplete whole ∧ unified whole → oneInItsOwnRight whole) ∧ (oneInItsOwnRight heap →
      unified heap))
    (composite : intrinsicallyComplete whole ∧ unified whole)
    (collection : ¬unified heap)
    : oneInItsOwnRight whole ∧ ¬ oneInItsOwnRight heap := by
  clear unifiedByArrangement
  aesop

/-- DM 4.5. -/
theorem Suarez.analogy_of_one.withReducedPremises
    {α : Type u}
    (god creature : α)
    (sameSenseOfOne sameSenseOfBeing commonNegation : α → α → Prop)
    (foundation : sameSenseOfOne god creature → sameSenseOfBeing god creature)
    (analogy : ¬ sameSenseOfBeing god creature)
    (negationShared : commonNegation god creature)
    : commonNegation god creature ∧ ¬ sameSenseOfOne god creature := by
  aesop

/-- DM 4.7. -/
theorem Suarez.priority_of_unity.withReducedPremises
    {α : Type u}
    (unity plurality division indivision : α)
    (presupposesInThings presupposesInThought ontologicallyPrior priorInUnderstanding : α → α → Prop)
    (unitsFirst : presupposesInThings plurality unity)
    (negationAfter : presupposesInThought indivision division)
    (realOrder : presupposesInThings plurality unity → ontologicallyPrior unity plurality)
    (cognitiveOrder : presupposesInThought indivision division → priorInUnderstanding division indivision)
    : ontologicallyPrior unity plurality ∧ priorInUnderstanding division indivision := by
  aesop

/-- DM 4.8. -/
theorem Suarez.priority_among_divisions.withReducedPremises
    {α : Type u}
    (being finiteOrInfinite oneOrMany : α → Prop)
    (essentialDivision unityDivision beingAspect unityAspect : α)
    (directlyDetermines firstRelativeTo : α → α → Prop)
    (essentialScope : ∀ x, finiteOrInfinite x ↔ being x)
    (unityScope : ∀ x, oneOrMany x ↔ being x)
    (respects : directlyDetermines essentialDivision beingAspect ∧ directlyDetermines unityDivision unityAspect)
    (formality : (directlyDetermines essentialDivision beingAspect → firstRelativeTo essentialDivision
      beingAspect) ∧ (directlyDetermines unityDivision unityAspect → firstRelativeTo unityDivision unityAspect))
    : (∀ x, finiteOrInfinite x ↔ oneOrMany x) ∧ firstRelativeTo essentialDivision beingAspect ∧ firstRelativeTo
      unityDivision unityAspect := by
  aesop

/-- DM 4.9. -/
theorem Suarez.transcendental_and_quantitative_unity.withReducedPremises
    {α : Type u}
    (spirit : α)
    (realBeing divided one quantitative material : α → Prop)
    (immaterialCase : realBeing spirit ∧ ¬ divided spirit ∧ ¬ material spirit)
    (transcendental : realBeing spirit → ¬divided spirit → one spirit)
    (quantityRequiresBody : quantitative spirit → material spirit)
    : ∃ x, one x ∧ ¬ quantitative x := by
  aesop

/-- DM 5.3. -/
theorem Suarez.designated_matter.withReducedPremises
    {α : Type u}
    (dimensions subject : α)
    (presupposes constitutes indicates : α → α → Prop)
    (quantityDepends : presupposes dimensions subject)
    (constitutivePriority : constitutes dimensions subject → ¬presupposes dimensions subject)
    (evidenceOfIdentity : indicates dimensions subject)
    : indicates dimensions subject ∧ ¬ constitutes dimensions subject := by
  aesop

/-- DM 5.5. -/
theorem Suarez.existence_presupposes_this_essence.withReducedPremises
    {α : Type u}
    (act essence : α)
    (presupposes constitutes : α → α → Prop)
    (distinctCase : act ≠ essence → presupposes act essence)
    (orderOfGround : presupposes act essence → ¬constitutes act essence)
    : ¬ (act ≠ essence ∧ constitutes act essence) := by
  aesop

/-- DM 6.1. -/
theorem Suarez.formal_and_individual_unity.withReducedPremises
    {α : Type u} {β : Type v}
    (peter paul : α)
    (natureOf unityOfInstantiatedNature : α → β)
    (bearer : β → α)
    (distinctIndividuals : peter ≠ paul)
    (inItsBearer : bearer (natureOf paul) = paul ∧ bearer (natureOf peter) = peter)
    (unityFollowsNature : unityOfInstantiatedNature peter = unityOfInstantiatedNature paul → natureOf peter = natureOf paul)
    : unityOfInstantiatedNature peter ≠ unityOfInstantiatedNature paul := by
  aesop

/-- DM 6.3. -/
theorem Suarez.no_separate_unity_of_precision.withReducedPremises
    {α : Type u}
    (humanNature peter : α)
    (instantiates : α → α → Prop)
    (abstractByItsOwnNature abstractedFromIndividuals : α → Prop)
    (instantiation : instantiates peter humanNature)
    (inheritance : instantiates peter humanNature → abstractByItsOwnNature humanNature → abstractedFromIndividuals peter)
    (contraction : ¬ abstractedFromIndividuals peter)
    : ¬ abstractByItsOwnNature humanNature := by
  aesop

/-- DM 6.4. -/
theorem Suarez.aptitude_for_many.withReducedPremises
    {α : Type u}
    (nature : α)
    (abstracted grounded individuallyDeterminate hasGeneralApplication : α → Prop)
    (commonAccount : hasGeneralApplication nature ↔ abstracted nature ∧ grounded nature)
    (individual : individuallyDeterminate nature → ¬abstracted nature)
    (foundation : grounded nature)
    : (abstracted nature → hasGeneralApplication nature) ∧ (individuallyDeterminate nature → ¬
      hasGeneralApplication nature) := by
  aesop

/-- DM 6.5. -/
theorem Suarez.universal_from_real_similarity.withReducedPremises
    {α : Type u} {β : Type v}
    (peter paul : α)
    (humanity : β)
    (resembles : α → α → Prop)
    (abstractsAs : α → β → Prop)
    (predicableOf : β → α → Prop)
    (similarity : resembles peter paul)
    (abstraction : resembles peter paul → abstractsAs peter humanity ∧ abstractsAs paul humanity)
    (predication : (abstractsAs peter humanity → predicableOf humanity peter) ∧ (abstractsAs paul humanity →
      predicableOf humanity paul))
    : ∃ a, predicableOf a peter ∧ predicableOf a paul := by
  aesop

/-- DM 6.6. -/
theorem Suarez.abstraction_and_comparison.withReducedPremises
    {α : Type u}
    (directAct : α)
    (abstracts compares commonContent explicitRelation : α → Prop)
    (abstraction : abstracts directAct → commonContent directAct)
    (reflection : explicitRelation directAct → compares directAct)
    (directOnly : abstracts directAct ∧ ¬ compares directAct)
    : commonContent directAct ∧ ¬ explicitRelation directAct := by
  aesop

/-- DM 6.7. -/
theorem Suarez.nature_and_its_universality.withReducedPremises
    {α : Type u}
    (humanity relation : α)
    (realizedInAnIndividual bodily foundedOnComparison realRelation : α → Prop)
    (embodied : realizedInAnIndividual humanity)
    (body : realizedInAnIndividual humanity → bodily humanity)
    (comparison : foundedOnComparison relation)
    (mentalRelation : foundedOnComparison relation → ¬realRelation relation)
    : bodily humanity ∧ ¬ realRelation relation := by
  aesop

/-- DM 6.11. -/
theorem Suarez.foundation_of_genus_and_difference.withReducedPremises
    {α : Type u}
    (angel : α)
    (finite hasMatter sharesGrade determinableByDifference : α → Prop)
    (immaterial : finite angel ∧ ¬ hasMatter angel)
    (commonGrade : sharesGrade angel)
    (conceptualComposition : finite angel → sharesGrade angel → determinableByDifference angel)
    : ∃ x, determinableByDifference x ∧ ¬ hasMatter x := by
  aesop

/-- DM 7.1. -/
theorem Suarez.a_mode_is_distinct_from_its_bearer.withReducedPremises
    {α : Type u}
    (quantity inherence : α)
    (persists existsInItsOwnRight mode : α → Prop)
    (separation : persists quantity ∧ ¬ persists inherence)
    (asMode : mode inherence)
    (dependence : mode inherence → ¬existsInItsOwnRight inherence)
    : inherence ≠ quantity ∧ ¬ existsInItsOwnRight inherence := by
  aesop

/-- DM 8.2. -/
theorem Suarez.truth_connotes_the_object.withReducedPremises
    {α : Type u} {β : Type v}
    (atFirst atSecond : α)
    (intrinsicCharacter : α → β)
    (objectIsAsRepresented trueJudgment : α → Prop)
    (sameAct : intrinsicCharacter atFirst = intrinsicCharacter atSecond)
    (change : objectIsAsRepresented atFirst ∧ ¬ objectIsAsRepresented atSecond)
    (truthCondition : (objectIsAsRepresented atFirst → trueJudgment atFirst) ∧ (trueJudgment atSecond →
      objectIsAsRepresented atSecond))
    : ¬ (∀ x y, intrinsicCharacter x = intrinsicCharacter y → (trueJudgment x ↔ trueJudgment y)) := by
  aesop

/-- DM 8.3. -/
theorem Suarez.simple_and_complex_truth.withReducedPremises
    {α : Type u}
    (nonassertiveThought judgmentAct : α)
    (faithful asserts correctRepresentation trueAsAssertion : α → Prop)
    (instances : faithful nonassertiveThought ∧ ¬ asserts nonassertiveThought ∧ faithful judgmentAct ∧ asserts judgmentAct)
    (representation : faithful nonassertiveThought → correctRepresentation nonassertiveThought)
    (judgmental : (trueAsAssertion nonassertiveThought → asserts nonassertiveThought) ∧ (faithful judgmentAct ∧
      asserts judgmentAct → trueAsAssertion judgmentAct))
    : correctRepresentation nonassertiveThought ∧ ¬ trueAsAssertion nonassertiveThought ∧ trueAsAssertion judgmentAct := by
  aesop

/-- DM 8.4. -/
theorem Suarez.truth_requires_judgment.withReducedPremises
    {α : Type u}
    (entertaining : α)
    (hasJudgment judgesTruly falseJudgment : α → Prop)
    (suspension : ¬ hasJudgment entertaining)
    (truthRequiresJudgment : judgesTruly entertaining → hasJudgment entertaining)
    (errorRequiresAct : falseJudgment entertaining → hasJudgment entertaining)
    : ¬ judgesTruly entertaining ∧ ¬ falseJudgment entertaining := by
  aesop

/-- DM 8.5. -/
theorem Suarez.practical_truth_and_exemplar.withReducedPremises
    {α : Type u}
    (plan house : α)
    (represents isDesignFor assessedAgainstObject assessedAgainstDesign : α → α → Prop)
    (art : represents plan house ∧ isDesignFor plan house)
    (cognitiveMeasure : represents plan house → assessedAgainstObject plan house)
    (productiveMeasure : isDesignFor plan house → assessedAgainstDesign house plan)
    : assessedAgainstObject plan house ∧ assessedAgainstDesign house plan := by
  aesop

/-- DM 8.6. -/
theorem Suarez.truth_belongs_equally_to_denial.withReducedPremises
    {α : Type u}
    (s : α)
    (predicateHolds trueAffirmation trueDenial : α → Prop)
    (affirming : trueAffirmation s ↔ predicateHolds s)
    (denying : trueDenial s ↔ ¬predicateHolds s)
    : trueDenial s ↔ ¬ trueAffirmation s := by
  aesop

/-- DM 8.8. -/
theorem Suarez.two_senses_of_truth.withReducedPremises
    {α : Type u}
    (judgmentAct : α)
    (realAct trueThing judgesTruly agrees : α → Prop)
    (realJudgment : realAct judgmentAct)
    (entityTruth : realAct judgmentAct → trueThing judgmentAct)
    (discordance : ¬ agrees judgmentAct)
    (cognitiveTruth : judgesTruly judgmentAct → agrees judgmentAct)
    : ∃ x, trueThing x ∧ ¬ judgesTruly x := by
  aesop

/-- DM 9.1. -/
theorem Suarez.falsity_in_judgment.withReducedPremises
    {α : Type u}
    (assertion appearance : α)
    (asserts agrees isFalseJudgment : α → Prop)
    (account : (asserts assertion ∧ ¬agrees assertion → isFalseJudgment assertion) ∧ (isFalseJudgment appearance →
      asserts appearance))
    (inaccurateAssertion : asserts assertion ∧ ¬ agrees assertion)
    (mereAppearance : ¬ asserts appearance)
    : isFalseJudgment assertion ∧ ¬ isFalseJudgment appearance := by
  aesop

/-- DM 9.3. -/
theorem Suarez.disproportion_in_knowing.withReducedPremises
    {α : Type u}
    (higher lower : α)
    (exceedsCapacity tooIndeterminate disproportion hardForUs : α → Prop)
    (casesInQuestion : exceedsCapacity higher ∧ tooIndeterminate lower)
    (excess : exceedsCapacity higher → disproportion higher)
    (defect : tooIndeterminate lower → disproportion lower)
    (difficulty : (disproportion higher → hardForUs higher) ∧ (disproportion lower → hardForUs lower))
    : hardForUs higher ∧ hardForUs lower := by
  aesop

/-- DM 10.1. -/
theorem Suarez.suitability_and_appetibility.withReducedPremises
    {α : Type u}
    (perfection bearer : α)
    (suitable goodFor desirableFor isDesiredBy : α → α → Prop)
    (fitting : suitable perfection bearer)
    (goodness : suitable perfection bearer → goodFor perfection bearer)
    (suitabilityMakesDesirable : suitable perfection bearer → desirableFor perfection bearer)
    (withoutDesire : ¬ isDesiredBy perfection bearer)
    : goodFor perfection bearer ∧ desirableFor perfection bearer ∧ ¬ isDesiredBy perfection bearer := by
  aesop

/-- DM 11.1. -/
theorem Suarez.evil_as_privation.withReducedPremises
    {α : Type u} {β : Type v}
    (subject : α)
    (dueToSubject present : α → β → Prop)
    (hasIntrinsicDefect : α → Prop)
    (privation : hasIntrinsicDefect subject → ∃ p, dueToSubject subject p ∧ ¬present subject p)
    (integrity : ∀ p, dueToSubject subject p → present subject p)
    : ¬ hasIntrinsicDefect subject := by
  aesop

/-- DM 12.1. -/
theorem Suarez.Causes.dm_12_01_priority_and_causation.withReducedPremises {α : Type u}
    (causes principle contributesToExistence : α → α → Prop)
    (p change : α)
    (cause_principle : ∀ x y, causes x y → principle x y)
    (communication : causes p change → contributesToExistence p change)
    (starting_point : principle p change)
    (privation : ¬ contributesToExistence p change) :
    (∀ x y, causes x y → principle x y) ∧ (∃ x, principle x change ∧ ¬ causes x change) := by
  aesop

/-- DM 12.2. -/
theorem Suarez.Causes.dm_12_02_dependence_in_being.withReducedPremises {α : Type u}
    (causes principle contributesToExistence dependsForExistenceOn distinctBeing : α → α → Prop)
    (x y : α)
    (definition : causes x y → contributesToExistence x y)
    (participation : contributesToExistence x y → dependsForExistenceOn y x)
    (correlation_only : ¬ dependsForExistenceOn y x) :
    ¬ causes x y := by
  clear principle distinctBeing
  aesop

/-- DM 13.5. -/
theorem Suarez.Causes.dm_13_05_pure_receptive_potency.withReducedPremises {α : Type u}
    (realSubject onlyReceivesForm actuallyExists contributesOnlyCapacityToReceiveForm : α → Prop)
    (intrinsicallyIncludesAct : α → α → Prop)
    (m : α)
    (matter : realSubject m ∧ onlyReceivesForm m)
    (reality : realSubject m → actuallyExists m)
    (receptivity : onlyReceivesForm m → ¬ (∃ f, intrinsicallyIncludesAct m f))
    (purity : (onlyReceivesForm m ∧ ¬∃ f, intrinsicallyIncludesAct m f) → contributesOnlyCapacityToReceiveForm m) :
    actuallyExists m ∧ contributesOnlyCapacityToReceiveForm m := by
  aesop

/-- DM 13.7. -/
theorem Suarez.Causes.dm_13_07_effects_of_matter.withReducedPremises {α : Type u}
    (inheresIn producedFromSubject isMaterialConstituentOf materiallyCauses : α → α → Prop)
    (m g f whole : α)
    (generation : inheresIn g m)
    (form : producedFromSubject f m)
    (composition : isMaterialConstituentOf m whole)
    (support : (inheresIn g m ∨ producedFromSubject g m ∨ isMaterialConstituentOf m g → materiallyCauses m g) ∧
      (inheresIn f m ∨ producedFromSubject f m ∨ isMaterialConstituentOf m f → materiallyCauses m f) ∧ (inheresIn
      whole m ∨ producedFromSubject whole m ∨ isMaterialConstituentOf m whole → materiallyCauses m whole)) :
    materiallyCauses m g ∧ materiallyCauses m f ∧ materiallyCauses m whole := by
  aesop

/-- DM 15.2. -/
theorem Suarez.Causes.dm_15_02_eduction_and_creation.withReducedPremises {α : Type u}
    (producedIn dependsInBecoming producedFromMatter : α → α → Prop)
    (created : α → Prop)
    (f m soul : α)
    (material_origin : producedIn f m ∧ dependsInBecoming f m)
    (eduction : (producedIn f m ∧ dependsInBecoming f m → producedFromMatter f m) ∧ (producedFromMatter soul m →
      dependsInBecoming soul m))
    (soul_rule : ¬ dependsInBecoming soul m)
    (production : created soul ∨ producedFromMatter soul m) :
    producedFromMatter f m ∧ created soul ∧ ¬ producedFromMatter soul m := by
  aesop

/-- DM 15.6. -/
theorem Suarez.Causes.dm_15_06_union_as_formal_causality.withReducedPremises {α : Type u}
    (formallyCauses actuallyGivesFormTo unitedTo : α → α → Prop)
    (formExists : α → Prop)
    (f m : α)
    (exercise : formallyCauses f m → actuallyGivesFormTo f m)
    (union : actuallyGivesFormTo f m → unitedTo f m)
    (separated : formExists f ∧ ¬ unitedTo f m) :
    (formallyCauses f m ↔ unitedTo f m) ∧ formExists f ∧ ¬ formallyCauses f m := by
  aesop

/-- DM 15.11. -/
theorem Suarez.Causes.dm_15_11_metaphysical_form.withReducedPremises {α : Type u}
    (physicallyInforms givesFormToDistinctSubject completeEssenceOf specificDifferenceOf : α → α → Prop)
    (nature difference thing : α)
    (physical : (physicallyInforms nature thing → givesFormToDistinctSubject nature thing) ∧ (physicallyInforms
      difference thing → givesFormToDistinctSubject difference thing))
    (whole : ¬givesFormToDistinctSubject nature thing)
    (logical : ¬givesFormToDistinctSubject difference thing) :
    ¬ physicallyInforms nature thing ∧ ¬ physicallyInforms difference thing := by
  clear completeEssenceOf specificDifferenceOf
  aesop

/-- DM 16.1. -/
theorem Suarez.Causes.dm_16_01_accidental_information.withReducedPremises {α : Type u}
    (propertyUnitedToBearer directlyModifiesBearer makesAnInternalDifferenceTo : α → α → Prop)
    (f mode label s : α)
    (full : propertyUnitedToBearer f s)
    (modal : directlyModifiesBearer mode s)
    (external : ¬ propertyUnitedToBearer label s ∧ ¬ directlyModifiesBearer label s)
    (formal : (propertyUnitedToBearer f s ∨ directlyModifiesBearer f s → makesAnInternalDifferenceTo f s) ∧
      (propertyUnitedToBearer mode s ∨ directlyModifiesBearer mode s → makesAnInternalDifferenceTo mode s) ∧
      (makesAnInternalDifferenceTo label s → propertyUnitedToBearer label s ∨ directlyModifiesBearer label s)) :
    makesAnInternalDifferenceTo f s ∧ makesAnInternalDifferenceTo mode s ∧ ¬ makesAnInternalDifferenceTo label s := by
  aesop

/-- DM 17.1. -/
theorem Suarez.Causes.dm_17_01_efficient_origin.withReducedPremises {α : Type u}
    (activeSourceOfEffect actionPerformedBy produces efficientCause : α → α → Prop)
    (agent subject effect : α)
    (origin : activeSourceOfEffect agent effect)
    (action : (activeSourceOfEffect agent effect → ∃ a, actionPerformedBy a agent ∧ produces a effect) ∧ ((∃ a,
      actionPerformedBy a subject ∧ produces a effect) → activeSourceOfEffect subject effect))
    (efficiency : ((∃ a, actionPerformedBy a agent ∧ produces a effect) → efficientCause agent effect) ∧
      (efficientCause subject effect → ∃ a, actionPerformedBy a subject ∧ produces a effect))
    (receptivity : ¬ activeSourceOfEffect subject effect) :
    efficientCause agent effect ∧ ¬ efficientCause subject effect := by
  aesop

/-- DM 17.2. -/
theorem Suarez.Causes.dm_17_02_principal_and_instrumental.withReducedPremises {α : Type u}
    (principalAgent reallyProduces proportionatePower strictInstrument : α → α → Prop)
    (subordinateToFirst : α → Prop)
    (a e : α)
    (principal : reallyProduces a e ∧ proportionatePower a e → principalAgent a e)
    (instrument : strictInstrument a e → ¬ proportionatePower a e)
    (secondary : subordinateToFirst a ∧ reallyProduces a e ∧ proportionatePower a e) :
    subordinateToFirst a ∧ principalAgent a e ∧ ¬ strictInstrument a e := by
  aesop

/-- DM 18.10. -/
theorem Suarez.Causes.dm_18_10_action_is_causality.withReducedPremises {α : Type u}
    (directlyConnectsProducerAndEffect : α → α → α → Prop)
    (a e act c : α)
    (action : directlyConnectsProducerAndEffect act a e)
    (causality : directlyConnectsProducerAndEffect c a e)
    (unity : directlyConnectsProducerAndEffect c a e ∧ directlyConnectsProducerAndEffect act a e → c = act) :
    c = act := by
  aesop

/-- DM 19.5. -/
theorem Suarez.Causes.dm_19_05_will_and_intellect.withReducedPremises {α : Type u}
    (presentsAlternatives makesTheChoice rootOfFreedom facultyThatMakesTheChoice : α → α → Prop)
    (reason will a : α)
    (presentation : presentsAlternatives reason a ∧ ¬ makesTheChoice reason a)
    (choice : makesTheChoice will a)
    (root : presentsAlternatives reason a → rootOfFreedom reason a)
    (seat : (makesTheChoice will a → facultyThatMakesTheChoice will a) ∧ (facultyThatMakesTheChoice reason a →
      makesTheChoice reason a)) :
    rootOfFreedom reason a ∧ facultyThatMakesTheChoice will a ∧ ¬ facultyThatMakesTheChoice reason a := by
  aesop

/-- DM 19.10. -/
theorem Suarez.Causes.dm_19_10_relative_and_absolute_contingency.withReducedPremises {α : Type u}
    (canFreelyWithholdApplication mustApplyCauseForEffect : α → α → Prop)
    (canFailInWholeOrder canOccurInWholeOrder contingentInWholeOrder : α → Prop)
    (e a : α)
    (application : canFreelyWithholdApplication a e)
    (dependence : mustApplyCauseForEffect a e)
    (alternatives : canFreelyWithholdApplication a e ∧ mustApplyCauseForEffect a e → canFailInWholeOrder e)
    (possibility : canOccurInWholeOrder e)
    (contingency : canOccurInWholeOrder e ∧ canFailInWholeOrder e → contingentInWholeOrder e) :
    contingentInWholeOrder e := by
  aesop

/-- DM 19.12. -/
theorem Suarez.Causes.dm_19_12_chance_and_fortune.withReducedPremises {α : Type u}
    (accompaniesIntendedOutcome intendedBy chanceFor fortuneFor : α → α → Prop)
    (rationalPurposiveAgent foreseenByGod : α → Prop)
    (a e : α)
    (conjunction : accompaniesIntendedOutcome a e ∧ ¬ intendedBy e a)
    (chance : accompaniesIntendedOutcome a e ∧ ¬intendedBy e a → chanceFor e a)
    (purpose : rationalPurposiveAgent a)
    (fortune : chanceFor e a ∧ rationalPurposiveAgent a → fortuneFor e a)
    (providence : foreseenByGod e) :
    fortuneFor e a ∧ foreseenByGod e := by
  aesop

/-- DM 20.5. -/
theorem Suarez.Causes.dm_20_05_novelty_of_creation.withReducedPremises {α : Type u}
    (created receivesBeingWithoutSubject freelyProducedWithoutTemporalBeginning beginsInTime
      eternalByItsOwnNecessity : α → Prop)
    (e : α)
    (dependence : receivesBeingWithoutSubject e → created e)
    (hypothesis : freelyProducedWithoutTemporalBeginning e)
    (eternal : freelyProducedWithoutTemporalBeginning e → receivesBeingWithoutSubject e ∧ ¬ beginsInTime e)
    (intrinsic : eternalByItsOwnNecessity e → ¬ receivesBeingWithoutSubject e) :
    created e ∧ ¬ beginsInTime e ∧ ¬ eternalByItsOwnNecessity e := by
  aesop

/-- DM 21.3. -/
theorem Suarez.Causes.dm_21_03_created_conservers.withReducedPremises {α : Type u}
    (subsistsAfterWithdrawal needsContinuedActionOf dependsOnContinuedIllumination : α → α → Prop)
    (createdAccident conservedByGod : α → Prop)
    (substance generator light sun : α)
    (substantial : subsistsAfterWithdrawal substance generator)
    (criterion : needsContinuedActionOf substance generator → ¬subsistsAfterWithdrawal substance generator)
    (light_rule : dependsOnContinuedIllumination light sun)
    (illumination : dependsOnContinuedIllumination light sun → needsContinuedActionOf light sun)
    (divine : createdAccident light ∧ (createdAccident light → conservedByGod light)) :
    ¬ needsContinuedActionOf substance generator ∧ needsContinuedActionOf light sun ∧ conservedByGod light := by
  aesop

/-- DM 22.4. -/
theorem Suarez.Causes.dm_22_04_offer_of_concurrence.withReducedPremises {α : Type u}
    (sufficientCooperationOffered actualJointAct chooses : α → α → Prop)
    (w a b : α)
    (free_offer : sufficientCooperationOffered w a ∧ sufficientCooperationOffered w b)
    (efficacy : (sufficientCooperationOffered w a ∧ chooses w a → actualJointAct w a) ∧ (actualJointAct w b → chooses w b))
    (election : chooses w a ∧ ¬ chooses w b) :
    actualJointAct w a ∧ sufficientCooperationOffered w b ∧ ¬ actualJointAct w b := by
  aesop

/-- DM 23.2. -/
theorem Suarez.Causes.dm_23_02_good_and_beneficiary.withReducedPremises {α : Type u}
    (pursuesForItsGood lovesForOwnSake attractsWill servesAsEnd : α → α → Prop)
    (health person act : α)
    (restoration : pursuesForItsGood act health)
    (beneficiary : lovesForOwnSake act person)
    (motive : (pursuesForItsGood act health ∨ lovesForOwnSake act health → attractsWill health act) ∧
      (pursuesForItsGood act person ∨ lovesForOwnSake act person → attractsWill person act))
    (end_role : (attractsWill health act → servesAsEnd health act) ∧ (attractsWill person act → servesAsEnd person act)) :
    servesAsEnd health act ∧ servesAsEnd person act := by
  aesop

/-- DM 23.3. -/
theorem Suarez.Causes.dm_23_03_effects_of_the_end.withReducedPremises {α : Type u}
    (forSakeOf attractedBy explainedByEnd : α → α → Prop)
    (intendedGood use choice love joy : α)
    (execution : forSakeOf use intendedGood ∧ forSakeOf choice intendedGood)
    (affection : attractedBy love intendedGood ∧ attractedBy joy intendedGood)
    (finality : (forSakeOf use intendedGood ∨ attractedBy use intendedGood → explainedByEnd use intendedGood) ∧
      (forSakeOf choice intendedGood ∨ attractedBy choice intendedGood → explainedByEnd choice intendedGood) ∧
      (forSakeOf love intendedGood ∨ attractedBy love intendedGood → explainedByEnd love intendedGood) ∧
      (forSakeOf joy intendedGood ∨ attractedBy joy intendedGood → explainedByEnd joy intendedGood)) :
    explainedByEnd use intendedGood ∧ explainedByEnd choice intendedGood ∧ explainedByEnd love intendedGood ∧
      explainedByEnd joy intendedGood := by
  aesop

/-- DM 23.6. -/
theorem Suarez.Causes.dm_23_06_means_and_ends.withReducedPremises {α : Type u}
    (solelyForFurtherGood lovedForItselfUnder canServeAsEndUnder : α → α → Prop)
    (x useful valued : α)
    (means : solelyForFurtherGood x useful)
    (borrowed : solelyForFurtherGood x useful → ¬ lovedForItselfUnder x useful)
    (motive : (canServeAsEndUnder x useful → lovedForItselfUnder x useful) ∧ (lovedForItselfUnder x valued →
      canServeAsEndUnder x valued))
    (other_aspect : lovedForItselfUnder x valued) :
    ¬ canServeAsEndUnder x useful ∧ canServeAsEndUnder x valued := by
  aesop

/-- DM 25.1. -/
theorem Suarez.Causes.dm_25_01_intellectual_exemplar.withReducedPremises {α : Type u}
    (promptsFormationOfDesign guidingConceptionOf directsProduction exemplarFor explicitlyThinksAbout : α → α → Prop)
    (maker image plan work : α)
    (external : promptsFormationOfDesign image plan)
    (plan_rule : guidingConceptionOf plan maker ∧ directsProduction plan work)
    (criterion : guidingConceptionOf plan maker ∧ directsProduction plan work → exemplarFor plan work)
    (reflection : ¬ explicitlyThinksAbout maker plan) :
    exemplarFor plan work ∧ promptsFormationOfDesign image plan ∧ ¬ explicitlyThinksAbout maker plan := by
  aesop

/-- DM 26.5. -/
theorem Suarez.Causes.dm_26_05_alternative_total_causes.withReducedPremises {α : Type u}
    (canSupplyFullPerfection canActInAlternativeCircumstances couldProduceAlone : α → α → Prop)
    (a b e : α)
    (alternatives : canSupplyFullPerfection a e ∧ canSupplyFullPerfection b e)
    (circumstances : canActInAlternativeCircumstances a e ∧ canActInAlternativeCircumstances b e)
    (production : (canSupplyFullPerfection a e ∧ canActInAlternativeCircumstances a e → couldProduceAlone a e) ∧
      (canSupplyFullPerfection b e ∧ canActInAlternativeCircumstances b e → couldProduceAlone b e))
    (distinct : a ≠ b) :
    ∃ x y, x ≠ y ∧ couldProduceAlone x e ∧ couldProduceAlone y e := by
  exact ⟨a, b, distinct, production.1 ⟨alternatives.1, circumstances.1⟩,
    production.2 ⟨alternatives.2, circumstances.2⟩⟩

/-- DM 27.2. -/
theorem Suarez.Causes.dm_27_02_reciprocal_causes.withReducedPremises {α : Type u}
    (movesToAct realizes : α → α → Prop)
    (priorIn : α → α → α → Prop)
    (intendedGood agent intention execution : α)
    (finality : movesToAct intendedGood agent)
    (efficiency : realizes agent intendedGood)
    (first : movesToAct intendedGood agent → priorIn intendedGood agent intention)
    (second : realizes agent intendedGood → priorIn agent intendedGood execution)
    (asymmetry : priorIn intendedGood agent intention → ¬priorIn agent intendedGood intention) :
    priorIn intendedGood agent intention ∧ priorIn agent intendedGood execution ∧ intention ≠ execution := by
  aesop

/-- DM 28.3. -/
theorem Suarez.DMXXVIII.intrinsic_but_ordered_attribution.withReducedPremises {α : Type u}
    (ExistsIntrinsically : α → Prop)
    (DependsForExistenceOn : α → α → Prop)
    (g c : α)
    (source_exists : ExistsIntrinsically g)
    (creature_exists : ExistsIntrinsically c)
    (creature_depends : DependsForExistenceOn c g)
    (source_independent : ¬DependsForExistenceOn g c) :
    (ExistsIntrinsically g ∧ ExistsIntrinsically c) ∧ (DependsForExistenceOn c g ∧ ¬ DependsForExistenceOn g c) := by
  aesop

/-- DM 30.9. -/
theorem Suarez.DMXXX.free_termination_without_intrinsic_change.withReducedPremises {α : Type u}
    (IntrinsicActInScenario ChoiceInScenarioIncludes : α → α → Prop)
    (u v a c : α)
    (act_in_each_case : IntrinsicActInScenario u a ∧ IntrinsicActInScenario v a)
    (chosen_in_one_case : ChoiceInScenarioIncludes u c)
    (omitted_in_other_case : ¬ ChoiceInScenarioIncludes v c)
    (unique_intrinsic_act : (∀ (x : α), IntrinsicActInScenario u x → x = a) ∧ ∀ (x : α), IntrinsicActInScenario v
      x → x = a) :
    (IntrinsicActInScenario u a ∧ IntrinsicActInScenario v a) ∧ (ChoiceInScenarioIncludes u c ∧ ¬
      ChoiceInScenarioIncludes v c) ∧ (∀ x y, IntrinsicActInScenario u x → IntrinsicActInScenario v y → x = y) :=
      by
  aesop

/-- DM 30.14. -/
theorem Suarez.DMXXX.self_sufficient_intellectual_life.withReducedPremises {α : Type u}
    (UnderstandsItself EngagesInIntellectualActivity FullyActualWithoutReceptivePotential
      IntellectualInItsVeryNature SupremeGood
      : α → Prop)
    (NeedsForCompleteHappiness : α → α → Prop)
    (g : α)
    (self_knowledge : UnderstandsItself g)
    (understanding_is_living : UnderstandsItself g → EngagesInIntellectualActivity g)
    (simplicity_of_understanding : EngagesInIntellectualActivity g → FullyActualWithoutReceptivePotential g →
      IntellectualInItsVeryNature g)
    (no_unrealized_capacity : FullyActualWithoutReceptivePotential g)
    (self_sufficiency : SupremeGood g → ¬∃ y, NeedsForCompleteHappiness g y)
    (supreme_goodness : SupremeGood g) :
    IntellectualInItsVeryNature g ∧ ¬ (∃ y, NeedsForCompleteHappiness g y) := by
  aesop

/-- DM 30.16. -/
theorem Suarez.DMXXX.necessary_self_love_and_free_creaturely_objects.withReducedPremises {α : Type u}
    (SupremeGood Creature : α → Prop)
    (NecessarilyLoves RequiredForCompleteHappinessOf NecessarilyWillsProduction : α → α → Prop)
    (g : α)
    (supreme_goodness : SupremeGood g)
    (necessary_self_love : SupremeGood g → NecessarilyLoves g g)
    (no_creature_required : ∀ c, Creature c → ¬ RequiredForCompleteHappinessOf c g)
    (necessity_requires_good : ∀ c, Creature c → NecessarilyWillsProduction g c → RequiredForCompleteHappinessOf c g) :
    NecessarilyLoves g g ∧ (∀ c, Creature c → ¬ NecessarilyWillsProduction g c) := by
  aesop

/-- DM 31.4. -/
theorem Suarez.DMXXXI.the_intrinsic_act_is_existence.withReducedPremises {α : Type u}
    (ConstitutesActualEssence ActuallyExistsInVirtueOf : α → α → Prop)
    (a e x : α)
    (identity_with_entity : ConstitutesActualEssence a x → a = x)
    (actuality_in_its_own_right : ConstitutesActualEssence a x → ActuallyExistsInVirtueOf x a)
    (uniqueness_of_existence : ActuallyExistsInVirtueOf x a → a = e)
    (actual_constitution : ConstitutesActualEssence a x) :
    a = x ∧ a = e := by
  aesop

/-- DM 31.6. -/
theorem Suarez.DMXXXI.distinct_accounts_of_one_actuality.withReducedPremises {α : Type u}
    (RepresentsWhatSomethingIs AssertsActuality AbstractsFromExistence : α → α → Prop)
    (e a x c : α)
    (essence_identity : e = x)
    (existence_identity : a = x)
    (grasps_nature : RepresentsWhatSomethingIs c x)
    (leaves_existence_open : ¬ AssertsActuality c x)
    (abstraction_condition : RepresentsWhatSomethingIs c x → ¬AssertsActuality c x → AbstractsFromExistence c x) :
    e = a ∧ (∃ k, AbstractsFromExistence k x) := by
  aesop

/-- DM 31.9. -/
theorem Suarez.DMXXXI.secondary_agents_give_existence.withReducedPremises {α : Type u}
    (Generates DirectlyProduces ExistenceOf : α → α → Prop)
    (CoactsInProductionBy : α → α → α → Prop)
    (a x e g : α)
    (generation_produces : Generates a x → DirectlyProduces a x)
    (generation : Generates a x)
    (identity_with_entity : ExistenceOf e x → e = x)
    (existence_of_effect : ExistenceOf e x)
    (divine_cooperation : DirectlyProduces a x → CoactsInProductionBy g a x) :
    DirectlyProduces a e ∧ CoactsInProductionBy g a e := by
  aesop

/-- DM 32.2. -/
theorem Suarez.DMXXXII.the_priority_internal_to_attribution.withReducedPremises {α : Type u}
    (RealAccidentOf DependsByNatureOnBearer : α → α → Prop)
    (ExistsIntrinsically : α → Prop)
    (a s : α)
    (accident_of_bearer : RealAccidentOf a s)
    (intrinsic_being_and_orientation : RealAccidentOf a s → ExistsIntrinsically a ∧ DependsByNatureOnBearer a s)
    (dependence_asymmetric : DependsByNatureOnBearer a s → ¬DependsByNatureOnBearer s a)
    (bearer_exists : ExistsIntrinsically s) :
    (ExistsIntrinsically a ∧ ExistsIntrinsically s) ∧ (DependsByNatureOnBearer a s ∧ ¬ DependsByNatureOnBearer s a) := by
  aesop

/-- DM 33.1. -/
theorem Suarez.DMXXXIII.two_respects_of_substantial_completeness.withReducedPremises {α : Type u}
    (GenusOrSpecies DesignatesAWholeIndividual DenotesAWholeInPredication SpecificDifference
      DesignatesOnlyAConstituent
      : α → Prop)
    (k d : α)
    (kind_term : GenusOrSpecies k)
    (kinds_designate_wholes : GenusOrSpecies k → DesignatesAWholeIndividual k)
    (whole_criterion : DesignatesAWholeIndividual k → DenotesAWholeInPredication k)
    (differentiating_feature : SpecificDifference d)
    (difference_is_partial : SpecificDifference d → DesignatesOnlyAConstituent d)
    (partiality_excludes_completeness : DesignatesOnlyAConstituent d → ¬DenotesAWholeInPredication d) :
    DenotesAWholeInPredication k ∧ ¬ DenotesAWholeInPredication d := by
  aesop

/-- DM 33.2. -/
theorem Suarez.DMXXXIII.priority_of_singular_substances.withReducedPremises {α : Type u}
    (ImmediatelySubsists Singular SecondSubstance ActuallyRealized : α → Prop)
    (Instantiates : α → α → Prop)
    (k : α)
    (individuals_subsist : ImmediatelySubsists k → Singular k)
    (kinds_are_general : SecondSubstance k → ¬Singular k)
    (substantial_kind : SecondSubstance k)
    (realization_requires_instance : SecondSubstance k → ActuallyRealized k → ∃ i, Singular i ∧ Instantiates i k) :
    (¬ ImmediatelySubsists k) ∧ (ActuallyRealized k → (∃ i, Singular i ∧ Instantiates i k)) := by
  aesop

/-- DM 34.2. -/
theorem Suarez.DMXXXIV.subsistence_adds_a_positive_determination.withReducedPremises {α : Type u}
    (NatureAt OwnSubsistenceAt ConstitutesSubsistenceOfNature : α → α → Prop)
    (PositiveConstitutingFeature : α → Prop)
    (n m w : α)
    (nature_present : NatureAt n w)
    (own_subsistence_absent : ¬ OwnSubsistenceAt m w)
    (identity_requires_coexistence : m = n → (NatureAt n w → OwnSubsistenceAt m w))
    (constitutes_subjecthood : ConstitutesSubsistenceOfNature m n)
    (positive_contribution : ConstitutesSubsistenceOfNature m n → PositiveConstitutingFeature m) :
    m ≠ n ∧ PositiveConstitutingFeature m := by
  aesop

/-- DM 34.3. -/
theorem Suarez.DMXXXIV.individuality_and_accidents_do_not_supply_personality.withReducedPremises {α : Type u}
    (SpiritualIndividual : α → Prop)
    (IndividuatedAt PersonallySustainedByAnotherAt HasOwnPersonalSubsistenceAt NonessentialFeatureOf
      PresupposesIndividualSubject ConstitutesIndividualSubject
      : α → α → Prop)
    (n w : α)
    (spiritual_nature : SpiritualIndividual n)
    (individual_identity : IndividuatedAt n w)
    (subsistence_in_another : PersonallySustainedByAnotherAt n w)
    (assumption_excludes_own_personhood : PersonallySustainedByAnotherAt n w → ¬HasOwnPersonalSubsistenceAt n w)
    (accident_requires_subject : ∀ a x, NonessentialFeatureOf a x → PresupposesIndividualSubject a x)
    (prior_subject_cannot_be_constituted : ∀ a x, PresupposesIndividualSubject a x → ¬ ConstitutesIndividualSubject a x) :
    (SpiritualIndividual n ∧ IndividuatedAt n w ∧ ¬ HasOwnPersonalSubsistenceAt n w) ∧ (∀ a, NonessentialFeatureOf
      a n → ¬ ConstitutesIndividualSubject a n) := by
  aesop

/-- DM 34.5. -/
theorem Suarez.DMXXXIV.partial_subsistence_and_incommunicability.withReducedPremises {α : Type u}
    (IntegralPartOfSubsistence IntegralPartOfNature CompletesTheSubsistenceOf : α → α → Prop)
    (CompleteCreatedSubjecthood InheresInAnotherSubject : α → Prop)
    (s m p : α)
    (subsistence_follows_physical_parts : ∀ (y : α), IntegralPartOfSubsistence y s → ∃ n, IntegralPartOfNature n s
      ∧ CompletesTheSubsistenceOf y n)
    (spirit_lacks_parts : ∀ y, ¬ IntegralPartOfNature y s)
    (material_part : IntegralPartOfNature p m)
    (partial_subsistence : IntegralPartOfNature p m → ∃ z, IntegralPartOfSubsistence z m)
    (complete_subject_independent : CompleteCreatedSubjecthood m → ¬InheresInAnotherSubject m) :
    (¬ (∃ z, IntegralPartOfSubsistence z s)) ∧ (∃ z, IntegralPartOfSubsistence z m) ∧ (CompleteCreatedSubjecthood
      m → ¬ InheresInAnotherSubject m) := by
  aesop

/-- DM 34.7. -/
theorem Suarez.DMXXXIV.the_supposit_acts_through_its_nature.withReducedPremises {α : Type u}
    (ActsThroughNature : α → α → α → Prop)
    (AttributedTo DirectSourceOfActivity : α → α → Prop)
    (HasPowerToProduceEffects : α → Prop)
    (s n m e : α)
    (subject_acts_through_nature : ActsThroughNature s n e)
    (attribution_and_source : ActsThroughNature s n e → AttributedTo e s ∧ DirectSourceOfActivity n e)
    (direct_source_requires_power : DirectSourceOfActivity m e → HasPowerToProduceEffects m)
    (mode_lacks_power : ¬ HasPowerToProduceEffects m) :
    (AttributedTo e s ∧ DirectSourceOfActivity n e) ∧ ¬ DirectSourceOfActivity m e := by
  aesop

/-- DM 34.8. -/
theorem Suarez.DMXXXIV.concrete_and_abstract_in_second_substances.withReducedPremises {α : Type u}
    (AppliesToConcreteIndividual : α → α → Prop)
    (SignifiesAnUnspecifiedIndividual DesignatesOnlyTheNature ClassifiesWholeSubstances : α → Prop)
    (c a p : α)
    (concrete_predication : AppliesToConcreteIndividual c p)
    (concrete_term_includes_subject : AppliesToConcreteIndividual c p → SignifiesAnUnspecifiedIndividual c)
    (abstract_term : DesignatesOnlyTheNature a)
    (abstraction_excludes_subject : DesignatesOnlyTheNature a → ¬SignifiesAnUnspecifiedIndividual a)
    (classification_of_concrete_term : AppliesToConcreteIndividual c p → ClassifiesWholeSubstances c) :
    c ≠ a ∧ ClassifiesWholeSubstances c := by
  aesop

/-- DM 35.1. -/
theorem Suarez.DMXXXV.possible_and_actual_separate_intelligences.withReducedPremises {α : Type u}
    (CoherentKindOfCreature CreatableKind PerfectCreatedOrder : α → Prop)
    (RequiresInstancesOfKind : α → α → Prop)
    (RealizesIn : α → α → α → Prop)
    (k u : α)
    (kind_coherent : CoherentKindOfCreature k)
    (coherent_kinds_creatable : CoherentKindOfCreature k → CreatableKind k)
    (complete_order : PerfectCreatedOrder u)
    (completeness_requires_kind : PerfectCreatedOrder u → RequiresInstancesOfKind u k)
    (required_kinds_instantiated : RequiresInstancesOfKind u k → ∃ a, RealizesIn a k u) :
    CreatableKind k ∧ (∃ a, RealizesIn a k u) := by
  aesop

/-- DM 35.2. -/
theorem Suarez.DMXXXV.knowledge_in_the_embodied_state.withReducedPremises {α : Type u}
    (NaturallyGraspsEssenceWhileEmbodied AdequateLikenessOf UnderCommonConcept HasNonspecificKnowledgeOf
      : α → α → Prop)
    (SensibleRepresentation : α → Prop)
    (i a : α)
    (adequate_representation_required : NaturallyGraspsEssenceWhileEmbodied i a →
      (∃ s, SensibleRepresentation s ∧ AdequateLikenessOf s a))
    (senses_cannot_supply_it : ∀ s, SensibleRepresentation s → ¬ AdequateLikenessOf s a)
    (common_description : UnderCommonConcept i a)
    (common_description_conveys_knowledge : UnderCommonConcept i a → HasNonspecificKnowledgeOf i a) :
    (¬ NaturallyGraspsEssenceWhileEmbodied i a) ∧ HasNonspecificKnowledgeOf i a := by
  aesop

/-- DM 35.5. -/
theorem Suarez.DMXXXV.free_spiritual_appetite.withReducedPremises {α : Type u}
    (IntellectualJudgment CapacityForFreeChoice MorallyDefective ClearlySeesSupremeGood : α → Prop)
    (AppearsGoodTo CanChoose NecessarilyLovesAboveAll : α → α → Prop)
    (a g x : α)
    (intellectual_judgment : IntellectualJudgment a)
    (judgment_permits_choice : IntellectualJudgment a → CapacityForFreeChoice a)
    (appears_good : AppearsGoodTo x a)
    (available_choice : CapacityForFreeChoice a → AppearsGoodTo x a → CanChoose a x)
    (defective_option : MorallyDefective x)
    (necessary_love_requires_vision : NecessarilyLovesAboveAll a g → ClearlySeesSupremeGood a)
    (vision_absent : ¬ ClearlySeesSupremeGood a) :
    CapacityForFreeChoice a ∧ (∃ z, CanChoose a z ∧ MorallyDefective z) ∧ ¬ NecessarilyLovesAboveAll a g := by
  aesop

/-- DM 35.6. -/
theorem Suarez.DMXXXV.transitive_power_of_created_intelligences.withReducedPremises {α : Type u}
    (DirectlyBringsSubstanceIntoExistence Creates ProducesSubstantialFormFromMatter HasPowerToMove
      CanChangeLocationOf
      : α → α → Prop)
    (a b : α)
    (routes_of_direct_production : DirectlyBringsSubstanceIntoExistence a b →
      Creates a b ∨ ProducesSubstantialFormFromMatter a b)
    (no_creation : ¬ Creates a b)
    (no_immediate_generation : ¬ ProducesSubstantialFormFromMatter a b)
    (power_of_motion : HasPowerToMove a b)
    (movement_within_power : HasPowerToMove a b → CanChangeLocationOf a b) :
    (¬ DirectlyBringsSubstanceIntoExistence a b) ∧ CanChangeLocationOf a b := by
  aesop

/-- DM 36.2. -/
theorem Suarez.DMXXXVI.matter_belongs_to_the_essential_whole.withReducedPremises {α : Type u}
    (MatterOf FormOf IntrinsicPrinciple EssentialPart : α → α → Prop)
    (m f x : α)
    (material_part : MatterOf m x)
    (formal_part : FormOf f x)
    (distinct_principles : m ≠ f)
    (matter_is_intrinsic : MatterOf m x → IntrinsicPrinciple m x)
    (form_is_intrinsic : FormOf f x → IntrinsicPrinciple f x)
    (intrinsic_parts_essential : (IntrinsicPrinciple m x → EssentialPart m x) ∧ (IntrinsicPrinciple f x →
      EssentialPart f x)) :
    EssentialPart m x ∧ EssentialPart f x ∧ ¬ (∀ p, EssentialPart p x → p = f) := by
  aesop

/-- DM 37.1. -/
theorem Suarez.DMXXXVII.physical_and_predicamental_accident.withReducedPremises {α : Type u}
    (PhysicalAccident IntrinsicNonessentialDetermination AccidentalCategoryMember : α → Prop)
    (q : α)
    (intrinsic_criterion : ∀ (x : α), PhysicalAccident x → IntrinsicNonessentialDetermination x)
    (category_membership : AccidentalCategoryMember q)
    (intrinsic_change_absent : ¬ IntrinsicNonessentialDetermination q) :
    (∀ x, PhysicalAccident x → IntrinsicNonessentialDetermination x) ∧ ¬ (∀ x, AccidentalCategoryMember x →
      PhysicalAccident x) := by
  aesop

/-- DM 37.2. -/
theorem Suarez.DMXXXVII.actual_and_aptitudinal_inherence.withReducedPremises {α : Type u}
    (AccidentExistingApartFrom SuitedToInhereIn ActuallyInheres ModalAccident ActuallyJoinedToBearer
      CharacterizesOnlyExternally
      : α → α → Prop)
    (e m s d : α)
    (separation : AccidentExistingApartFrom e s)
    (aptitude_persists : AccidentExistingApartFrom e s → SuitedToInhereIn e s ∧ ¬ActuallyInheres e s)
    (dependent_mode : ModalAccident m s)
    (mode_requires_bearer : ModalAccident m s → ActuallyJoinedToBearer m s)
    (external_description : CharacterizesOnlyExternally d s)
    (no_inherence_required : CharacterizesOnlyExternally d s → ¬ActuallyInheres d s) :
    (SuitedToInhereIn e s ∧ ¬ ActuallyInheres e s) ∧ ActuallyJoinedToBearer m s ∧ ¬ ActuallyInheres d s := by
  aesop

/-- DM 38.1. -/
theorem Suarez.DMXXXVIII.possible_priority_and_coeval_accidents.withReducedPremises {α : Type u}
    (PresentAt Earlier : α → α → Prop)
    (s a b t u : α)
    (subject_present : PresentAt s t)
    (feature_initially_absent : ¬ PresentAt a t)
    (feature_later_present : PresentAt a u)
    (time_order : Earlier t u)
    (accompanying_feature : ∀ (v : α), PresentAt s v → PresentAt b v) :
    (∃ v w, Earlier v w ∧ PresentAt s v ∧ ¬ PresentAt a v ∧ PresentAt a w) ∧ ¬ (∃ v, PresentAt s v ∧ ¬ PresentAt b v) := by
  aesop

/-- DM 38.2. -/
theorem Suarez.DMXXXVIII.orders_of_knowing_substance_and_accident.withReducedPremises {α : Type u}
    (FullyKnowsAsAccidentAt UnderstandsSubstrateAt PerceivesConcreteFeatureAt ApprehendsAt : α → α → α → Prop)
    (i a s t : α)
    (full_knowledge_requires_bearer : FullyKnowsAsAccidentAt i a t → UnderstandsSubstrateAt i s t)
    (perceives_feature : PerceivesConcreteFeatureAt i a t)
    (bearer_not_yet_understood : ¬ UnderstandsSubstrateAt i s t)
    (perception_enables_recognition : PerceivesConcreteFeatureAt i a t → ApprehendsAt i a t) :
    ApprehendsAt i a t ∧ ¬ FullyKnowsAsAccidentAt i a t := by
  aesop

/-- DM 39.2. -/
theorem Suarez.DMXXXIX.inductive_sufficiency_of_the_nine_genera.withReducedPremises {α : Type u}
    (CategoricalAccident IntrinsicForm ExternallyGroundedDescription Quantity Quality Relation
      FallsUnderRemainingSixCategories Acts Undergoes Where When Position WearingOrEquipment
      : α → Prop)
    (initial_survey : ∀ x, CategoricalAccident x → IntrinsicForm x ∨ ExternallyGroundedDescription x)
    (intrinsic_inventory : ∀ x, IntrinsicForm x → Quantity x ∨ Quality x ∨ Relation x ∨ FallsUnderRemainingSixCategories x)
    (external_inventory : ∀ x, CategoricalAccident x →
      ExternallyGroundedDescription x → Quantity x ∨ Quality x ∨ Relation x ∨ FallsUnderRemainingSixCategories x)
    (remaining_six : ∀ (x : α), FallsUnderRemainingSixCategories x → Acts x ∨ Undergoes x ∨ Where x ∨ When x ∨
      Position x ∨ WearingOrEquipment x) :
    ∀ x, CategoricalAccident x → Quantity x ∨ Quality x ∨ Relation x ∨ Acts x ∨ Undergoes x ∨ Where x ∨ When x ∨
      Position x ∨ WearingOrEquipment x := by
  intro x categorical
  have covered := (initial_survey x categorical).elim (intrinsic_inventory x) (external_inventory x categorical)
  rcases covered with quantity | quality | relation | other
  · exact Or.inl quantity
  · exact Or.inr (Or.inl quality)
  · exact Or.inr (Or.inr (Or.inl relation))
  · exact Or.inr (Or.inr (Or.inr (remaining_six x other)))

/-- DM 39.3. -/
theorem Suarez.DMXXXIX.analogy_across_all_genera_and_local_univocity.withReducedPremises {α : Type u}
    (SameSenseAcrossAllCategories : Prop)
    (CategoricalAccident IntrinsicallyModifiesBearer : α → Prop)
    (BothIntrinsicallyModifyABearer SameSenseAsIntrinsicModification : α → α → Prop)
    (a b q k : α)
    (uniformity_test : SameSenseAcrossAllCategories → ∀ (x y : α), CategoricalAccident x → CategoricalAccident y →
      IntrinsicallyModifiesBearer x → IntrinsicallyModifiesBearer y)
    (intrinsic_example : CategoricalAccident a)
    (external_example : CategoricalAccident b)
    (intrinsic_determination : IntrinsicallyModifiesBearer a)
    (external_determination : ¬ IntrinsicallyModifiesBearer b)
    (two_intrinsic_forms : BothIntrinsicallyModifyABearer q k)
    (restricted_common_sense : BothIntrinsicallyModifyABearer q k → SameSenseAsIntrinsicModification q k) :
    (¬ SameSenseAcrossAllCategories) ∧ SameSenseAsIntrinsicModification q k := by
  refine ⟨?_, restricted_common_sense two_intrinsic_forms⟩
  intro uniform
  exact external_determination (uniformity_test uniform a b intrinsic_example external_example intrinsic_determination)

/-- DM 40.1. -/
theorem Suarez.Accidents.dm_40_1_divisibility_of_magnitude.withReducedPremises {Entity : Type u}
    (magnitude potentialParts divisible discreteMultitude separateUnits countable divisibleByDesignation
        physicalMagnitude hasPartsThatCouldBeSeparate divisibleBySelection partsOnlyImplicit : Entity → Prop)
    (sharesBoundary : Entity → Entity → Prop)
    (body left right number q : Entity)
    (contiguous_parts : magnitude body → sharesBoundary left right ∧ potentialParts body)
    (parts_allow_division : potentialParts body → divisible body)
    (units_are_distinct : discreteMultitude number → separateUnits number ∧ countable number)
    (counting_partitions : countable number → divisibleByDesignation number)
    (quantity_criterion : physicalMagnitude q → hasPartsThatCouldBeSeparate q)
    (merely_virtual_parts : partsOnlyImplicit q → ¬ hasPartsThatCouldBeSeparate q)
    : ((magnitude body → divisible body ∧ sharesBoundary left right) ∧ (discreteMultitude number →
        separateUnits number ∧ divisibleByDesignation number)) ∧ (partsOnlyImplicit q → ¬ physicalMagnitude
        q) := by
  clear divisibleBySelection
  aesop

/-- DM 40.4. -/
theorem Suarez.Accidents.dm_40_4_aptitudinal_extension.withReducedPremises {Entity : Type u}
    (hasQuantity canOccupyDistinctPlaces spatiallySpread spreadIsNecessary hasMaterialParts
        hasNumericallyDistinctParts bearsQuantitativeExtension hasCapacityForDistinctLocations
        physicalDivisibility : Entity → Prop)
    (body m : Entity)
    (quantity_gives_capacity : hasQuantity body → canOccupyDistinctPlaces body)
    (extended_body : hasQuantity body)
    (spatial_separation_suspended : ¬ spatiallySpread body)
    (necessity_test : spreadIsNecessary body → (canOccupyDistinctPlaces body → spatiallySpread body))
    (material_parts_are_distinct : hasMaterialParts m → hasNumericallyDistinctParts m)
    (capacity_for_distinct_places : hasCapacityForDistinctLocations m → bearsQuantitativeExtension m)
    (divisibility_requires_capacity : physicalDivisibility m → hasCapacityForDistinctLocations m)
    : (canOccupyDistinctPlaces body ∧ ¬ spreadIsNecessary body) ∧ ((hasMaterialParts m →
        hasNumericallyDistinctParts m) ∧ (physicalDivisibility m → bearsQuantitativeExtension m)) := by
  aesop

/-- DM 40.6. -/
theorem Suarez.Accidents.dm_40_6_dimensional_species.withReducedPremises {Entity : Type u}
    (hasBreadth hasDepth extendedMagnitude continuousQuantity : Entity → Prop)
    (sameSpecies : Entity → Entity → Prop)
    (line surface solid tip : Entity)
    (dimensional_invariance : (sameSpecies line surface → hasBreadth surface → hasBreadth line) ∧ (sameSpecies
      line solid → hasBreadth solid → hasBreadth line) ∧ (sameSpecies surface solid → hasDepth solid → hasDepth
      surface))
    (breadth_conditions : ¬ hasBreadth line ∧ hasBreadth surface ∧ hasBreadth solid)
    (depth_conditions : ¬ hasDepth surface ∧ hasDepth solid)
    (extended_examples : extendedMagnitude line ∧ extendedMagnitude surface ∧ extendedMagnitude solid)
    (quantity_criterion : (extendedMagnitude line → continuousQuantity line) ∧ (extendedMagnitude surface →
      continuousQuantity surface) ∧ (extendedMagnitude solid → continuousQuantity solid) ∧ (continuousQuantity tip
      → extendedMagnitude tip))
    (point_has_no_extension : ¬ extendedMagnitude tip)
    : (continuousQuantity line ∧ continuousQuantity surface ∧ continuousQuantity solid ∧ ¬ continuousQuantity
        tip) ∧ ¬ sameSpecies line surface ∧ ¬ sameSpecies line solid ∧ ¬ sameSpecies surface solid := by
  aesop

/-- DM 43.3. -/
theorem Suarez.Accidents.dm_43_3_proximate_operative_principle.withReducedPremises {Principle : Type u}
    (operativeCapacity quality proximate orderedPrimarilyToOperation remoteOnly onlyIncidentallyActs :
        Principle → Prop)
    (p : Principle)
    (power_criterion : operativeCapacity p → proximate p ∧ orderedPrimarilyToOperation p)
    (remote_source : remoteOnly p → ¬ proximate p)
    (incidental_contribution : onlyIncidentallyActs p → ¬ orderedPrimarilyToOperation p)
    : (remoteOnly p ∨ onlyIncidentallyActs p) → ¬ operativeCapacity p := by
  clear quality
  aesop

/-- DM 44.7. -/
theorem Suarez.Accidents.dm_44_7_proper_acts_of_a_habit.withReducedPremises {Entity : Type u}
    (directlyProduces modifiesCapacity actOf resemblesSource withinAcquiredCausalRange : Entity → Entity → Prop)
    (h a f : Entity)
    (same_acting_capacity : directlyProduces h a → modifiesCapacity h f)
    (fits_causal_range : directlyProduces h a → resemblesSource a h ∨ withinAcquiredCausalRange a h)
    (direct_conditions_fail : ¬ modifiesCapacity h f ∨ (¬ resemblesSource a h ∧ ¬ withinAcquiredCausalRange a
        h))
    : ¬ directlyProduces h a := by
  clear actOf
  aesop

/-- DM 45.2. -/
theorem Suarez.Accidents.dm_45_2_strict_contrariety.withReducedPremises {Extreme : Type u}
    (strictContraries positiveExtremes maximallyDistant mutuallyExpel mereCorrelatives privativePair :
        Extreme → Extreme → Prop)
    (a b : Extreme)
    (requirements_for_contraries : strictContraries a b → positiveExtremes a b ∧ mutuallyExpel a b)
    (correlatives_can_coexist : mereCorrelatives a b → ¬ mutuallyExpel a b)
    (privation_is_absence : privativePair a b → ¬ positiveExtremes a b)
    : (mereCorrelatives a b ∨ privativePair a b) → ¬ strictContraries a b := by
  clear maximallyDistant
  aesop

/-- DM 47.15. -/
theorem Suarez.Accidents.dm_47_15_asymmetric_real_relations.withReducedPremises {Entity : Type u}
    (knowledgeOf realReference objectiveConverseRelation creatureDependsOn realInBothDirections : Entity →
        Entity → Prop)
    (k obj c g : Entity)
    (intentional_asymmetry : knowledgeOf k obj → ¬objectiveConverseRelation obj k)
    (causal_asymmetry : creatureDependsOn c g → ¬objectiveConverseRelation g c)
    (mutuality_criterion : (realInBothDirections k obj → objectiveConverseRelation obj k) ∧ (realInBothDirections
      c g → objectiveConverseRelation g c))
    : (knowledgeOf k obj → ¬ realInBothDirections k obj) ∧ (creatureDependsOn c g → ¬ realInBothDirections c
        g) := by
  clear realReference
  aesop

/-- DM 47.16. -/
theorem Suarez.Accidents.dm_47_16_absolute_ground_as_terminus.withReducedPremises {Entity : Type u}
    (oneWayRelation existingCounterpart converseExists converseRequiredForCounterpart
        twoWayWithIntrinsicGround intrinsicFeatureIsCounterpart : Entity → Entity → Prop)
    (r t : Entity)
    (one_way_relation : oneWayRelation r t → existingCounterpart r t ∧ ¬ converseExists t r)
    (converse_requirement : converseRequiredForCounterpart r t → converseExists t r)
    (ground_in_mutual_case : twoWayWithIntrinsicGround r t → intrinsicFeatureIsCounterpart t r)
    : (oneWayRelation r t → existingCounterpart r t ∧ ¬ converseRequiredForCounterpart r t) ∧
        (twoWayWithIntrinsicGround r t → intrinsicFeatureIsCounterpart t r) := by
  aesop

/-- DM 47.17. -/
theorem Suarez.Accidents.dm_47_17_one_father_two_terms.withReducedPremises {Entity : Type u}
    (categoricalRelation merelyRelates hasClassifyingGround unityGround powerGround measureGround : Entity →
        Prop)
    (fatherhoodExistsAt sameRelationalInstance : Entity → Entity → Prop)
    (first after second w : Entity)
    (first_relation_persists : fatherhoodExistsAt first after)
    (second_relation_ceases : ¬ fatherhoodExistsAt second after)
    (identity_preserves_existence : sameRelationalInstance first second → fatherhoodExistsAt first after →
      fatherhoodExistsAt second after)
    (relational_ground : categoricalRelation w → merelyRelates w ∧ hasClassifyingGround w)
    (division_of_grounds : hasClassifyingGround w → unityGround w ∨ powerGround w ∨ measureGround w)
    : (¬ sameRelationalInstance first second) ∧ (categoricalRelation w → merelyRelates w ∧ (unityGround w ∨
        powerGround w ∨ measureGround w)) := by
  aesop

/-- DM 48.3. -/
theorem Suarez.Accidents.dm_48_3_specification_by_terminus.withReducedPremises {Action : Type u}
    (sameKindOfOutcome sameNaturalModeOfProduction sameSpecificationOfOutcome differentActionKinds
        distinctSources sameIndividualAction sameSource sameParticularOutcome : Action → Action → Prop)
    (a b : Action)
    (sameness_of_outcome : sameKindOfOutcome a b ∧ sameNaturalModeOfProduction a b →
        sameSpecificationOfOutcome a b)
    (kind_depends_on_outcome : differentActionKinds a b → ¬ sameSpecificationOfOutcome a b)
    (sources_differ : distinctSources a b)
    (identity_requires_source : sameIndividualAction a b → sameSource a b)
    (distinct_sources : distinctSources a b → ¬ sameSource a b)
    : (sameKindOfOutcome a b ∧ sameNaturalModeOfProduction a b → distinctSources a b ∧ ¬ differentActionKinds
        a b) ∧ (¬ sameIndividualAction a b) := by
  clear sameParticularOutcome
  aesop

/-- DM 50.3. -/
theorem Suarez.Accidents.dm_50_3_eternity_and_necessary_duration.withReducedPremises {Being : Type u}
    (strictEternity independent intrinsicallyNecessary cannotChangeUnderAnyPower
        naturallyIndestructibleCreature : Being → Prop)
    (x y : Being)
    (conditions_of_eternity : (strictEternity x → independent x ∧ intrinsicallyNecessary x) ∧ (strictEternity y →
      independent y))
    (immutability : intrinsicallyNecessary x ∧ independent x → cannotChangeUnderAnyPower x)
    (dependent_creature : naturallyIndestructibleCreature y → ¬ independent y)
    : (strictEternity x → cannotChangeUnderAnyPower x) ∧ (naturallyIndestructibleCreature y → ¬
        strictEternity y) := by
  aesop

/-- DM 50.6. -/
theorem Suarez.Accidents.dm_50_6_aevum_and_natural_incorruptibility.withReducedPremises {Entity : Type u}
    (stableDurationOfIncorruptibleCreature stableCreatedExistence naturallyIncorruptible naturallyCorruptible
        naturallyIndestructibleFeature : Entity → Prop)
    (x y : Entity)
    (permanence_criterion : (stableDurationOfIncorruptibleCreature x → naturallyIncorruptible x) ∧
      (stableCreatedExistence y ∧ naturallyIncorruptible y → stableDurationOfIncorruptibleCreature y))
    (natural_corruptibility : naturallyCorruptible x → ¬ naturallyIncorruptible x)
    (incorruptible_feature : naturallyIndestructibleFeature y → stableCreatedExistence y ∧
        naturallyIncorruptible y)
    : (naturallyCorruptible x → ¬ stableDurationOfIncorruptibleCreature x) ∧ (naturallyIndestructibleFeature
        y → stableDurationOfIncorruptibleCreature y) := by
  aesop

/-- DM 50.10. -/
theorem Suarez.Accidents.dm_50_10_a_common_clock.withReducedPremises {Motion : Type u}
    (intrinsicMotion hasOwnDuration commonStandard suitableAsClock adopted : Motion → Prop)
    (m sky : Motion)
    (duration_of_change : intrinsicMotion m → hasOwnDuration m)
    (standard_criterion : (suitableAsClock sky ∧ adopted sky → commonStandard sky) ∧ (commonStandard m → adopted m))
    (standard_adopted : suitableAsClock sky ∧ adopted sky)
    : commonStandard sky ∧ (intrinsicMotion m ∧ ¬ adopted m → hasOwnDuration m ∧ ¬ commonStandard m) := by
  aesop

/-- DM 54.1. -/
theorem Suarez.Accidents.dm_54_1_objective_being_only.withReducedPremises {Content : Type u}
    (merelyIntentionalUnderDescription representedAsAnEntity realizableUnderDescription : Content → Prop)
    (fallUnderOneIntrinsicConcept : Content → Content → Prop)
    (y x : Content)
    (merely_intentional_criterion : (merelyIntentionalUnderDescription y → ¬realizableUnderDescription y) ∧
      (merelyIntentionalUnderDescription x → ¬realizableUnderDescription x))
    (possible_object : realizableUnderDescription y)
    (common_concept_test : fallUnderOneIntrinsicConcept x y → (realizableUnderDescription y →
        realizableUnderDescription x))
    : ¬ merelyIntentionalUnderDescription y ∧ (merelyIntentionalUnderDescription x → ¬
        fallUnderOneIntrinsicConcept x y) := by
  clear representedAsAnEntity
  aesop

/-- DM 54.2. -/
theorem Suarez.Accidents.dm_54_2_intentional_production.withReducedPremises {Mind : Type u} {Content : Type v}
    (realizableUnderDescription : Content → Prop)
    (constructsMerelyIntentionalContent representsAsAnEntity : Mind → Content → Prop)
    (isKnownBy : Content → Mind → Prop)
    (knowsCreatureImagines combinesIncompatibleImages picturedAsOne imaginaryFiction : Mind → Content → Prop)
    (y : Content)
    (i g : Mind)
    (x imagined : Content)
    (formation_criterion : (constructsMerelyIntentionalContent i y → ¬realizableUnderDescription y) ∧
      (constructsMerelyIntentionalContent g x → representsAsAnEntity g x))
    (cognition_of_real_content : isKnownBy y i ∧ realizableUnderDescription y)
    (knowledge_without_fabrication : knowsCreatureImagines g x ∧ ¬ representsAsAnEntity g x)
    (incompatible_images : combinesIncompatibleImages i imagined → picturedAsOne i imagined ∧ ¬
        realizableUnderDescription imagined)
    (imagined_unity : picturedAsOne i imagined ∧ ¬ realizableUnderDescription imagined → imaginaryFiction i
        imagined)
    : ((isKnownBy y i ∧ ¬ constructsMerelyIntentionalContent i y) ∧ (knowsCreatureImagines g x ∧ ¬
        constructsMerelyIntentionalContent g x)) ∧ (combinesIncompatibleImages i imagined → imaginaryFiction
        i imagined) := by
  aesop

/-- DM 54.5. -/
theorem Suarez.Accidents.dm_54_5_privation_requires_aptitude.withReducedPremises {Bearer : Type u} {Capacity : Type v}
    (isPrivativelyDeprivedOf lacks naturallyCapableOf : Bearer → Capacity → Prop)
    (stone : Bearer)
    (sight : Capacity)
    (animal : Bearer)
    (privation_criterion : (lacks animal sight ∧ naturallyCapableOf animal sight → isPrivativelyDeprivedOf animal
      sight) ∧ (isPrivativelyDeprivedOf stone sight → naturallyCapableOf stone sight))
    (stone_lacks_capacity : ¬naturallyCapableOf stone sight)
    (animal_has_capacity : lacks animal sight ∧ naturallyCapableOf animal sight)
    : isPrivativelyDeprivedOf animal sight ∧ ¬ isPrivativelyDeprivedOf stone sight := by
  aesop

/-- DM 54.6. -/
theorem Suarez.Accidents.dm_54_6_defects_of_real_reference.withReducedPremises {Entity : Type u}
    (counterpartExists : Entity → Prop)
    (objectiveRelation distinctInReality hasSufficientGround merelyIntentionalRelation representedRelation :
        Entity → Entity → Prop)
    (f t : Entity)
    (real_relation_conditions : objectiveRelation f t → counterpartExists t ∧ distinctInReality f t ∧
        hasSufficientGround f t)
    (intentional_relation_criterion : representedRelation f t ∧ ¬objectiveRelation f t → merelyIntentionalRelation f t)
    (failure_of_real_ground : representedRelation f t ∧ (¬ counterpartExists t ∨ ¬ distinctInReality f t ∨ ¬
        hasSufficientGround f t))
    : merelyIntentionalRelation f t := by
  aesop

/-! The next lemmas recover an original input from the indicated assumptions. In XLIII.3 and
XLV.2, recovery uses the stated antecedent of the section’s conditional conclusion. -/

theorem Suarez.Causes.dm_12_02_dependence_in_being.recoversOriginalInput.definition
    {α : Type u}
    (causes : α → α → Prop)
    (principle : α → α → Prop)
    (contributesToExistence : α → α → Prop)
    (dependsForExistenceOn : α → α → Prop)
    (x : α)
    (y : α)
    (definition : causes x y → contributesToExistence x y)
    (participation : contributesToExistence x y → dependsForExistenceOn y x)
    (correlation_only : ¬dependsForExistenceOn y x) :
    causes x y ↔ principle x y ∧ contributesToExistence x y := by
  have noContribution : ¬ contributesToExistence x y :=
    fun contributes => correlation_only (participation contributes)
  exact ⟨fun cause => (noContribution (definition cause)).elim,
    fun pair => (noContribution pair.2).elim⟩

theorem Suarez.Causes.dm_12_02_dependence_in_being.recoversOriginalInput.participation
    {α : Type u}
    (contributesToExistence : α → α → Prop)
    (dependsForExistenceOn : α → α → Prop)
    (distinctBeing : α → α → Prop)
    (x : α)
    (y : α)
    (participation : contributesToExistence x y → dependsForExistenceOn y x)
    (correlation_only : ¬dependsForExistenceOn y x) :
    contributesToExistence x y → dependsForExistenceOn y x ∧ distinctBeing y x := by
  intro contributes
  exact (correlation_only (participation contributes)).elim

theorem Suarez.Causes.dm_13_05_pure_receptive_potency.recoversOriginalInput.purity
    {α : Type u}
    (realSubject : α → Prop)
    (onlyReceivesForm : α → Prop)
    (contributesOnlyCapacityToReceiveForm : α → Prop)
    (intrinsicallyIncludesAct : α → α → Prop)
    (m : α)
    (matter : realSubject m ∧ onlyReceivesForm m)
    (receptivity : onlyReceivesForm m → ¬∃ f, intrinsicallyIncludesAct m f)
    (purity : (onlyReceivesForm m ∧ ¬∃ f, intrinsicallyIncludesAct m f) → contributesOnlyCapacityToReceiveForm m) :
    contributesOnlyCapacityToReceiveForm m ↔ onlyReceivesForm m ∧ ¬∃ f, intrinsicallyIncludesAct m f := by
  aesop

theorem Suarez.Causes.dm_15_06_union_as_formal_causality.recoversOriginalInput.exercise
    {α : Type u}
    (formallyCauses : α → α → Prop)
    (actuallyGivesFormTo : α → α → Prop)
    (unitedTo : α → α → Prop)
    (formExists : α → Prop)
    (f : α)
    (m : α)
    (exercise : formallyCauses f m → actuallyGivesFormTo f m)
    (union : actuallyGivesFormTo f m → unitedTo f m)
    (separated : formExists f ∧ ¬unitedTo f m) :
    formallyCauses f m ↔ actuallyGivesFormTo f m := by
  aesop

theorem Suarez.Causes.dm_15_06_union_as_formal_causality.recoversOriginalInput.union
    {α : Type u}
    (actuallyGivesFormTo : α → α → Prop)
    (unitedTo : α → α → Prop)
    (formExists : α → Prop)
    (f : α)
    (m : α)
    (union : actuallyGivesFormTo f m → unitedTo f m)
    (separated : formExists f ∧ ¬unitedTo f m) :
    actuallyGivesFormTo f m ↔ unitedTo f m := by
  aesop

theorem Suarez.Causes.dm_17_02_principal_and_instrumental.recoversOriginalInput.principal
    {α : Type u}
    (principalAgent : α → α → Prop)
    (reallyProduces : α → α → Prop)
    (proportionatePower : α → α → Prop)
    (subordinateToFirst : α → Prop)
    (a : α)
    (e : α)
    (principal : reallyProduces a e ∧ proportionatePower a e → principalAgent a e)
    (secondary : subordinateToFirst a ∧ reallyProduces a e ∧ proportionatePower a e) :
    principalAgent a e ↔ reallyProduces a e ∧ proportionatePower a e := by
  aesop

theorem Suarez.Causes.dm_19_10_relative_and_absolute_contingency.recoversOriginalInput.contingency
    {α : Type u}
    (canFreelyWithholdApplication : α → α → Prop)
    (mustApplyCauseForEffect : α → α → Prop)
    (canFailInWholeOrder : α → Prop)
    (canOccurInWholeOrder : α → Prop)
    (contingentInWholeOrder : α → Prop)
    (e : α)
    (a : α)
    (application : canFreelyWithholdApplication a e)
    (dependence : mustApplyCauseForEffect a e)
    (alternatives : canFreelyWithholdApplication a e ∧ mustApplyCauseForEffect a e → canFailInWholeOrder e)
    (possibility : canOccurInWholeOrder e)
    (contingency : canOccurInWholeOrder e ∧ canFailInWholeOrder e → contingentInWholeOrder e) :
    contingentInWholeOrder e ↔ canOccurInWholeOrder e ∧ canFailInWholeOrder e := by
  aesop

theorem Suarez.Causes.dm_19_12_chance_and_fortune.recoversOriginalInput.chance
    {α : Type u}
    (accompaniesIntendedOutcome : α → α → Prop)
    (intendedBy : α → α → Prop)
    (chanceFor : α → α → Prop)
    (a : α)
    (e : α)
    (conjunction : accompaniesIntendedOutcome a e ∧ ¬intendedBy e a)
    (chance : accompaniesIntendedOutcome a e ∧ ¬intendedBy e a → chanceFor e a) :
    chanceFor e a ↔ accompaniesIntendedOutcome a e ∧ ¬intendedBy e a := by
  aesop

theorem Suarez.Causes.dm_19_12_chance_and_fortune.recoversOriginalInput.fortune
    {α : Type u}
    (accompaniesIntendedOutcome : α → α → Prop)
    (intendedBy : α → α → Prop)
    (chanceFor : α → α → Prop)
    (fortuneFor : α → α → Prop)
    (rationalPurposiveAgent : α → Prop)
    (a : α)
    (e : α)
    (conjunction : accompaniesIntendedOutcome a e ∧ ¬intendedBy e a)
    (chance : accompaniesIntendedOutcome a e ∧ ¬intendedBy e a → chanceFor e a)
    (purpose : rationalPurposiveAgent a)
    (fortune : chanceFor e a ∧ rationalPurposiveAgent a → fortuneFor e a) :
    fortuneFor e a ↔ chanceFor e a ∧ rationalPurposiveAgent a := by
  aesop

theorem Suarez.Causes.dm_20_05_novelty_of_creation.recoversOriginalInput.dependence
    {α : Type u}
    (created : α → Prop)
    (receivesBeingWithoutSubject : α → Prop)
    (freelyProducedWithoutTemporalBeginning : α → Prop)
    (beginsInTime : α → Prop)
    (e : α)
    (dependence : receivesBeingWithoutSubject e → created e)
    (hypothesis : freelyProducedWithoutTemporalBeginning e)
    (eternal : freelyProducedWithoutTemporalBeginning e → receivesBeingWithoutSubject e ∧ ¬beginsInTime e) :
    created e ↔ receivesBeingWithoutSubject e := by
  aesop

theorem Suarez.Causes.dm_25_01_intellectual_exemplar.recoversOriginalInput.criterion
    {α : Type u}
    (guidingConceptionOf : α → α → Prop)
    (directsProduction : α → α → Prop)
    (exemplarFor : α → α → Prop)
    (maker : α)
    (plan : α)
    (work : α)
    (plan_rule : guidingConceptionOf plan maker ∧ directsProduction plan work)
    (criterion : guidingConceptionOf plan maker ∧ directsProduction plan work → exemplarFor plan work) :
    exemplarFor plan work ↔ guidingConceptionOf plan maker ∧ directsProduction plan work := by
  aesop

theorem Suarez.DMXXXIV.partial_subsistence_and_incommunicability.recoversOriginalInput.partial_subsistence
    {α : Type u}
    (IntegralPartOfSubsistence : α → α → Prop)
    (IntegralPartOfNature : α → α → Prop)
    (m : α)
    (p : α)
    (material_part : IntegralPartOfNature p m)
    (partial_subsistence : IntegralPartOfNature p m → ∃ z, IntegralPartOfSubsistence z m) :
    ∀ (y : α), IntegralPartOfNature y m → ∃ z, IntegralPartOfSubsistence z m := by
  intro _ _
  exact partial_subsistence material_part

theorem Suarez.DMXXXIX.analogy_across_all_genera_and_local_univocity.recoversOriginalInput.uniformity_test
    {α : Type u}
    (SameSenseAcrossAllCategories : Prop)
    (CategoricalAccident : α → Prop)
    (IntrinsicallyModifiesBearer : α → Prop)
    (uniformity_test : SameSenseAcrossAllCategories → ∀ (x y : α), CategoricalAccident x → CategoricalAccident y →
      IntrinsicallyModifiesBearer x → IntrinsicallyModifiesBearer y) :
    SameSenseAcrossAllCategories → ∀ (x y : α), CategoricalAccident x → CategoricalAccident y →
      (IntrinsicallyModifiesBearer x ↔ IntrinsicallyModifiesBearer y) := by
  intro uniform x y categoryX categoryY
  exact ⟨uniformity_test uniform x y categoryX categoryY,
    uniformity_test uniform y x categoryY categoryX⟩

theorem Suarez.Accidents.dm_43_3_proximate_operative_principle.recoversOriginalInput.power_criterion
    {Principle : Type u}
    (operativeCapacity : Principle → Prop)
    (quality : Principle → Prop)
    (proximate : Principle → Prop)
    (orderedPrimarilyToOperation : Principle → Prop)
    (remoteOnly : Principle → Prop)
    (onlyIncidentallyActs : Principle → Prop)
    (p : Principle)
    (power_criterion : operativeCapacity p → proximate p ∧ orderedPrimarilyToOperation p)
    (remote_source : remoteOnly p → ¬proximate p)
    (incidental_contribution : onlyIncidentallyActs p → ¬orderedPrimarilyToOperation p)
    (remoteOrIncidental : remoteOnly p ∨ onlyIncidentallyActs p) :
    operativeCapacity p ↔ quality p ∧ proximate p ∧ orderedPrimarilyToOperation p := by
  aesop

theorem Suarez.Accidents.dm_44_7_proper_acts_of_a_habit.recoversOriginalInput.same_acting_capacity
    {Entity : Type u}
    (directlyProduces : Entity → Entity → Prop)
    (modifiesCapacity : Entity → Entity → Prop)
    (actOf : Entity → Entity → Prop)
    (resemblesSource : Entity → Entity → Prop)
    (withinAcquiredCausalRange : Entity → Entity → Prop)
    (h : Entity)
    (a : Entity)
    (f : Entity)
    (same_acting_capacity : directlyProduces h a → modifiesCapacity h f)
    (fits_causal_range : directlyProduces h a → resemblesSource a h ∨ withinAcquiredCausalRange a h)
    (direct_conditions_fail : ¬modifiesCapacity h f ∨ ¬resemblesSource a h ∧ ¬withinAcquiredCausalRange a h) :
    directlyProduces h a → modifiesCapacity h f ∧ actOf a f := by
  aesop

theorem Suarez.Accidents.dm_45_2_strict_contrariety.recoversOriginalInput.requirements_for_contraries
    {Extreme : Type u}
    (strictContraries : Extreme → Extreme → Prop)
    (positiveExtremes : Extreme → Extreme → Prop)
    (maximallyDistant : Extreme → Extreme → Prop)
    (mutuallyExpel : Extreme → Extreme → Prop)
    (mereCorrelatives : Extreme → Extreme → Prop)
    (privativePair : Extreme → Extreme → Prop)
    (a : Extreme)
    (b : Extreme)
    (requirements_for_contraries : strictContraries a b → positiveExtremes a b ∧ mutuallyExpel a b)
    (correlatives_can_coexist : mereCorrelatives a b → ¬mutuallyExpel a b)
    (privation_is_absence : privativePair a b → ¬positiveExtremes a b)
    (correlativeOrPrivative : mereCorrelatives a b ∨ privativePair a b) :
    strictContraries a b → positiveExtremes a b ∧ maximallyDistant a b ∧ mutuallyExpel a b := by
  aesop

theorem Suarez.Accidents.dm_47_17_one_father_two_terms.recoversOriginalInput.identity_preserves_existence
    {Entity : Type u}
    (fatherhoodExistsAt : Entity → Entity → Prop)
    (sameRelationalInstance : Entity → Entity → Prop)
    (first : Entity)
    (after : Entity)
    (second : Entity)
    (first_relation_persists : fatherhoodExistsAt first after)
    (second_relation_ceases : ¬fatherhoodExistsAt second after)
    (identity_preserves_existence : sameRelationalInstance first second → fatherhoodExistsAt first after →
      fatherhoodExistsAt second after) :
    sameRelationalInstance first second → (fatherhoodExistsAt first after ↔ fatherhoodExistsAt second after) := by
  aesop

theorem Suarez.Accidents.dm_48_3_specification_by_terminus.recoversOriginalInput.identity_requires_source
    {Action : Type u}
    (distinctSources : Action → Action → Prop)
    (sameIndividualAction : Action → Action → Prop)
    (sameSource : Action → Action → Prop)
    (sameParticularOutcome : Action → Action → Prop)
    (a : Action)
    (b : Action)
    (sources_differ : distinctSources a b)
    (identity_requires_source : sameIndividualAction a b → sameSource a b)
    (distinct_sources : distinctSources a b → ¬sameSource a b) :
    sameIndividualAction a b → sameSource a b ∧ sameParticularOutcome a b := by
  aesop

theorem Suarez.Accidents.dm_54_6_defects_of_real_reference.recoversOriginalInput.intentional_relation_criterion
    {Entity : Type u}
    (counterpartExists : Entity → Prop)
    (objectiveRelation : Entity → Entity → Prop)
    (distinctInReality : Entity → Entity → Prop)
    (hasSufficientGround : Entity → Entity → Prop)
    (merelyIntentionalRelation : Entity → Entity → Prop)
    (representedRelation : Entity → Entity → Prop)
    (f : Entity)
    (t : Entity)
    (real_relation_conditions : objectiveRelation f t → counterpartExists t ∧ distinctInReality f t ∧
      hasSufficientGround f t)
    (intentional_relation_criterion : representedRelation f t ∧ ¬objectiveRelation f t → merelyIntentionalRelation f t)
    (failure_of_real_ground : representedRelation f t ∧ (¬counterpartExists t ∨ ¬distinctInReality f t ∨
      ¬hasSufficientGround f t)) :
    merelyIntentionalRelation f t ↔ representedRelation f t ∧ ¬objectiveRelation f t := by
  aesop
