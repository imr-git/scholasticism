import Scholasticism.Aquinas.CommonPrayerAndTheObjectsOfImprecationDisputed

namespace Aquinas.TheSevenPetitionsAndLukesShorterFormDisputed

/-- II-II.83.9, arg. 1. The objection cites Luke on the holy name, the psalm on the enduring reign and Isaiah on the divine will. Its conclusion depends on asking for a new perfection in God. -/
theorem the_objection_from_divine_immutability_targets_asking_that_god_first_acquire_a_perfection
    {G : Type}
    (eternallyPresent soughtAsNewDivinePerfection : G → Prop)
    (holiness kingship fulfilledWill : G)
    (holy : eternallyPresent holiness)
    (reign : eternallyPresent kingship)
    (isaiah : eternallyPresent fulfilledWill)
    (novelty : ∀ g, eternallyPresent g → ¬ soughtAsNewDivinePerfection g) :
    ¬ soughtAsNewDivinePerfection holiness ∧ ¬ soughtAsNewDivinePerfection kingship ∧ ¬ soughtAsNewDivinePerfection fulfilledWill := ⟨novelty holiness holy, novelty kingship reign, novelty fulfilledWill isaiah⟩

/-- II-II.83.9, arg. 2. The objection ranks removing evil before obtaining good. That ordering concerns reaching the end through execution. -/
theorem the_removal_of_an_obstacle_can_precede_attainment_in_execution
    {T : Type}
    (beforeInExecution : T → T → Prop)
    (removal attainment : T)
    (priority : beforeInExecution removal attainment)
    (asymmetric : ∀ a b, beforeInExecution a b → ¬ beforeInExecution b a) :
    ¬ beforeInExecution attainment removal := asymmetric removal attainment priority

/-- II-II.83.9, arg. 3. The objector claims that the petitions do not correspond to the gifts of the Spirit. If a particular gift has no corresponding petition, a proposed total correspondence fails for that gift. -/
theorem the_objection_from_the_gifts_requires_a_missing_correspondence_with_at_least_one_gift
    {P G : Type}
    (corresponds : P → G → Prop)
    (allegedlyMissing : G)
    (missing : ¬ (∃ p, corresponds p allegedlyMissing)) :
    ¬ (∀ g, ∃ p, corresponds p g) := fun h => missing (h allegedlyMissing)

/-- II-II.83.9, arg. 4. The objector counts five in Luke and seven in Matthew. Numerical difference establishes a difference in explicit count, leaving the further allegation of redundancy open. -/
theorem different_petition_counts_by_themselves_rule_out_an_identical_number_of_explicit_clauses
    {T : Type}
    (explicitCount : T → Nat)
    (luke matthew : T)
    (lukan : explicitCount luke = 5)
    (matthean : explicitCount matthew = 7) :
    explicitCount luke ≠ explicitCount matthew := by omega

/-- II-II.83.9, arg. 5. The objection reads the invocation of the Father as an attempt to gain previously absent favor. The premise about prior love excludes that particular aim. -/
theorem the_prior_love_in_first_john_excludes_a_need_to_first_establish_divine_goodwill
    {P : Type}
    (alreadyLoved needsToFirstObtainFavor : P → Prop)
    (petitioner : P)
    (john : alreadyLoved petitioner)
    (prior : ∀ p, alreadyLoved p → ¬ needsToFirstObtainFavor p) :
    ¬ needsToFirstObtainFavor petitioner := prior petitioner john

/-- II-II.83.9, s. c.. The contrary explicitly rests on the authority of Christ who instituted the prayer. Its warrant depends on the theological premise concerning that institution. -/
theorem christs_institution_supplies_the_authority_invoked_by_the_contrary_for_this_form_of_prayer
    {F : Type}
    (institutedByChrist authoritativeForPrayer : F → Prop)
    (receivedForm : F)
    (institution : institutedByChrist receivedForm)
    (authority : ∀ f, institutedByChrist f → authoritativeForPrayer f) :
    authoritativeForPrayer receivedForm := authority receivedForm institution

/-- II-II.83.9, ad 1. Aquinas draws on Augustine to separate the divine name’s holiness from human acknowledgment of it. The first can be present where the second is still lacking. -/
theorem asking_that_a_name_already_holy_be_held_holy_by_people_concerns_a_distinct_subject
    {P : Type}
    (acknowledgesHoliness : P → Prop)
    (divineNameHoly : Prop)
    (person : P)
    (constantHoliness : divineNameHoly)
    (humanLimit : ¬ acknowledgesHoliness person) :
    divineNameHoly ∧ ¬ (∀ p, acknowledgesHoliness p) := ⟨constantHoliness, fun h => humanLimit (h person)⟩

/-- II-II.83.9, ad 2. Because prayer interprets desire, Aquinas orders the petitions by intention. An end can come first in intention although removing an impediment comes first in execution. -/
theorem priority_of_the_end_in_desire_is_compatible_with_priority_of_obstacle_removal_in_execution
    {G : Type}
    (intendedBefore doneBefore : G → G → Prop)
    (finalGood removingObstacle : G)
    (desire : intendedBefore finalGood removingObstacle)
    (execution : doneBefore removingObstacle finalGood)
    (temporalAsymmetry : ∀ a b, doneBefore a b → ¬ doneBefore b a) :
    intendedBefore finalGood removingObstacle ∧ ¬ doneBefore finalGood removingObstacle := ⟨desire, temporalAsymmetry removingObstacle finalGood execution⟩

inductive GiftReadWithPetition where
  | fear | piety | knowledge | fortitude | counsel | understanding | wisdom

open Aquinas.PetitionAndPrayer

def giftReadWithPetition : Petition → GiftReadWithPetition
  | .name => .fear
  | .kingdom => .piety
  | .will => .knowledge
  | .bread => .fortitude
  | .forgiveness => .counsel
  | .temptation => .understanding
  | .deliverance => .wisdom

/-- II-II.83.9, ad 3. Augustine's proposed correspondences, reported by Aquinas. -/
theorem augustines_sevenfold_reading_pairs_the_petitions_with_the_named_gifts_in_order :
    petitionOrder.map giftReadWithPetition =
      [.fear, .piety, .knowledge, .fortitude, .counsel, .understanding, .wisdom] := rfl

def separateClauseInLuke : Petition → Bool
  | .will | .deliverance => false
  | _ => true

/-- II-II.83.9, ad 4. Luke's five explicit clauses in the comparison reported here. -/
theorem omitting_the_will_and_deliverance_as_separate_clauses_recovers_the_five_petitions_aquinas_counts_in_luke :
    petitionOrder.filter separateClauseInLuke =
      [.name, .kingdom, .bread, .forgiveness, .temptation] := rfl

/-- II-II.83.9, ad 5. Aquinas interprets Father through God’s willing our good and in heaven through his power to confer it. Considering both can ground the confidence of the one asking. -/
theorem the_two_clauses_of_the_invocation_give_distinct_grounds_for_the_petitioners_confidence
    {P : Type}
    (considersGoodwill considersPower confidentToAsk : P → Prop)
    (petitioner : P)
    (father : considersGoodwill petitioner)
    (heaven : considersPower petitioner)
    (confidence : ∀ p, considersGoodwill p → considersPower p → confidentToAsk p) :
    confidentToAsk petitioner := confidence petitioner father heaven

end Aquinas.TheSevenPetitionsAndLukesShorterFormDisputed
