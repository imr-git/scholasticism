import Scholasticism.Aquinas.CulpableIgnoranceAndTheGovernanceOfDelight
import Scholasticism.Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct
import Scholasticism.Aquinas.TheSevenMotivesAndGregorysOrderingOfTheVices

namespace Aquinas.CommonRootsAndTheDistinctPurposesOfTheChiefVices

/-- Names in the two lists retain the authors' separate entries for sadness and acedia. -/
inductive HistoricalName where
  | gluttony | lust | avarice | anger | sadness | acedia | vainglory | pride | envy
  deriving DecidableEq

def cassianOrder : List HistoricalName :=
  [.gluttony,.lust,.avarice,.anger,.sadness,.acedia,.vainglory,.pride]

def gregoryOrder : List HistoricalName :=
  [.vainglory,.envy,.anger,.sadness,.avarice,.gluttony,.lust]

inductive AspectOfHappiness where
  | perfection | sufficiency | pleasure
  deriving DecidableEq

open Aquinas.TheSevenMotivesAndGregorysOrderingOfTheVices

def promisedAspect : Motive → Option AspectOfHappiness
  | .acclaim => some .perfection
  | .possessions => some .sufficiency
  | .sustenance | .propagation => some .pleasure
  | .ownBurden | .rivalGood | .retaliation => none

/-- I-II.84.1, s. c.. The danger of the desire to get rich in 1 Timothy 6:9–10 is followed in 6:17–19 by a positive instruction to already wealthy people. Their holdings can furnish the means of generosity. -/
theorem pauls_instruction_to_the_rich_to_share_their_goods_distinguishes_possession_of_riches_from_the_covetous_desire_which_he_rebukes
    {P : Type}
    (giver seeker : P)
    (owns desiresRiches readyToShare mayAssist fallsIntoSnare : P → Prop)
    (caseGiver : owns giver ∧ readyToShare giver ∧ ¬ desiresRiches giver)
    (useOfGoods : ∀ p, owns p → readyToShare p → mayAssist p)
    (caseSeeker : desiresRiches seeker)
    (warning : ∀ p, desiresRiches p → fallsIntoSnare p) :
    (owns giver ∧ mayAssist giver ∧ ¬ desiresRiches giver) ∧ fallsIntoSnare seeker ∧ ¬ (∀ p, owns p → desiresRiches p) := by
  exact ⟨⟨caseGiver.1,useOfGoods _ caseGiver.1 caseGiver.2.1,caseGiver.2.2⟩,warning _ caseSeeker,fun h => caseGiver.2.2 (h _ caseGiver.1)⟩

/-- I-II.84.1, ad 1. The Master’s Magna on Ephesians 3:17 reads rooted in love by the image of a tree drawing moisture and bearing fruit. Founded in love evokes the dwelling of the Spirit. Both images concern the believer while the intermediate explanations differ. -/
theorem the_planting_and_building_images_in_ephesians_distinguish_the_nourishment_of_fruit_from_the_foundation_of_a_dwelling
    {P : Type}
    (believer : P)
    (rooted founded drawsNourishment bearsFruit dwelling : P → Prop)
    (verse : rooted believer ∧ founded believer)
    (root : ∀ p, rooted p → drawsNourishment p)
    (growth : ∀ p, drawsNourishment p → bearsFruit p)
    (house : ∀ p, founded p → dwelling p) :
    (drawsNourishment believer ∧ bearsFruit believer) ∧ dwelling believer := by
  have sap := root _ verse.1
  exact ⟨⟨sap,growth _ sap⟩,house _ verse.2⟩

/-- I-II.84.2, co.. The account reported by Aquinas identifies turning to a mutable good and refusal of submission as two aspects of disorder. De malo VIII.1 ad 1 distinguishes these broader descriptions from the orientation to excellence and useful wealth under the names of special vices. A wrong choice of pleasure can seek neither rank nor money as its proximate end. -/
theorem the_general_desire_for_ones_own_good_and_the_special_desire_for_excellence_supply_different_claims_about_the_beginning_of_sin
    {A : Type}
    (fault : A)
    (inordinate turnsToMutable turnsFromRule makesRankProximate makesRichesProximate : A → Prop)
    (caseOfFault : inordinate fault)
    (conversion : ∀ a, inordinate a → turnsToMutable a)
    (aversion : ∀ a, inordinate a → turnsFromRule a)
    (possible : ¬ makesRankProximate fault ∧ ¬ makesRichesProximate fault) :
    (turnsToMutable fault ∧ turnsFromRule fault) ∧ ¬ (∀ a, inordinate a → makesRankProximate a ∨ makesRichesProximate a) := by
  exact ⟨⟨conversion _ caseOfFault,aversion _ caseOfFault⟩,fun h => (h _ caseOfFault).elim possible.1 possible.2⟩

/-- I-II.84.3, co.. De malo VIII.1 ad 14 distinguishes a shared end which is proximate to one act and remote to another. An earlier result of I–II.18.6 shows why agreement at the level of the intended end does not identify the outward kinds directed toward it. -/
theorem acts_of_distinct_exterior_kinds_can_remain_distinct_under_the_one_purpose_that_gives_a_capital_vice_its_directive_role
    {A G K : Type}
    (first second : A)
    (exterior interior : A → K)
    (intended : A → G)
    (byEnd : G → K)
    (glory : G)
    (directs : G → A → Prop)
    (actsDiffer : exterior first ≠ exterior second)
    (aims : intended first = glory ∧ intended second = glory)
    (formal : ∀ a, interior a = byEnd (intended a))
    (governing : ∀ a, intended a = glory → directs glory a) :
    (directs glory first ∧ directs glory second) ∧ (interior first = interior second ∧ exterior first ≠ exterior second) := by
  have h := Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct.several_exterior_kinds_can_be_ordered_to_one_end_of_vainglory first second exterior interior intended byEnd actsDiffer (aims.1.trans aims.2.symm) formal
  exact ⟨⟨governing _ aims.1,governing _ aims.2⟩,h⟩

/-- I-II.84.3, s. c.. Gregory explains envy by the threat to a vain reputation, then anger by the loss of gentleness under envy. In a history exhibiting those steps a common root may be a remote source without immediately issuing in the last step. -/
theorem gregorys_order_from_vainglory_to_envy_to_anger_has_two_proximate_links_even_while_he_calls_pride_the_common_root
    {V : Type}
    (pride glory envy anger : V)
    (immediate origin : V → V → Prop)
    (branches : immediate pride glory ∧ immediate glory envy ∧ immediate envy anger)
    (includeEdge : ∀ a b, immediate a b → origin a b)
    (throughSteps : ∀ a b c, origin a b → origin b c → origin a c) :
    (origin pride anger ∧ origin glory anger) ∧ (immediate glory envy ∧ immediate envy anger) := by
  have middle := throughSteps _ _ _ (includeEdge _ _ branches.2.1) (includeEdge _ _ branches.2.2)
  exact ⟨⟨throughSteps _ _ _ (includeEdge _ _ branches.1) middle,middle⟩,branches.2⟩

/-- I-II.84.4, s. c.. Cassian keeps sadness and acedia as two entries and lists pride last. Gregory’s seven first offspring include envy. He places pride at their root. The comparison concerns the principal lists, not the existence of the other authors’ moral concepts. -/
theorem the_lists_of_cassian_and_gregory_differ_in_membership_as_well_as_in_their_number_of_principal_names
    :
    cassianOrder.length = 8 ∧ gregoryOrder.length = 7 ∧ cassianOrder.filter (fun v => !(gregoryOrder.contains v)) = [.acedia,.pride] ∧ gregoryOrder.filter (fun v => !(cassianOrder.contains v)) = [.envy] := by decide

/-- I-II.84.4, co.. The answer offers a second account of the four directly pursued ends. Praise promises perfection, wealth sufficiency and two different bodily goods pleasure. Equal aspects of happiness need not give equal proximate motives. -/
theorem perfection_sufficiency_and_pleasure_can_explain_four_direct_motives_because_two_different_bodily_goods_promise_pleasure
    :
    promisedAspect .acclaim = some .perfection ∧ promisedAspect .possessions = some .sufficiency ∧ (promisedAspect .sustenance = some .pleasure ∧ promisedAspect .propagation = some .pleasure) ∧ byMotive .sustenance ≠ byMotive .propagation := by decide

/-- I-II.84.4, ad 5. De malo VIII.1 ad 7 distinguishes simple absence of knowledge from omission of knowledge which the person is fitted and obliged to possess. Its reference to sloth presupposes neglect of a spiritual good due to the burden of acquiring it. -/
theorem failure_to_learn_a_binding_and_accessible_rule_can_be_related_to_sloth_without_relating_every_absence_of_knowledge_to_sloth
    {A : Type}
    (inaccessible neglected : A)
    (misses canKnow oughtKnow imputable shirksLearning fromSloth : A → Prop)
    (unreachable : misses inaccessible ∧ ¬ canKnow inaccessible)
    (capacity : ∀ a, imputable a → canKnow a)
    (omission : misses neglected ∧ canKnow neglected ∧ oughtKnow neglected)
    (blame : ∀ a, misses a → canKnow a → oughtKnow a → imputable a)
    (burden : shirksLearning neglected)
    (source : ∀ a, imputable a → shirksLearning a → fromSloth a)
    (requiresFault : ∀ a, fromSloth a → imputable a) :
    (imputable neglected ∧ fromSloth neglected) ∧ (misses inaccessible ∧ ¬ fromSloth inaccessible) ∧ ¬ (∀ a, misses a → fromSloth a) := by
  have h := Aquinas.CulpableIgnoranceAndTheGovernanceOfDelight.ignorance_of_something_beyond_ones_capacity_and_neglect_of_an_accessible_duty_of_knowledge_need_different_assessments inaccessible neglected misses canKnow oughtKnow imputable unreachable capacity omission blame
  have no := fun caused => h.1.1 (requiresFault _ caused)
  exact ⟨⟨h.1.2,source _ h.1.2 burden⟩,⟨unreachable.1,no⟩,fun all => no (all _ unreachable.1)⟩

end Aquinas.CommonRootsAndTheDistinctPurposesOfTheChiefVices
