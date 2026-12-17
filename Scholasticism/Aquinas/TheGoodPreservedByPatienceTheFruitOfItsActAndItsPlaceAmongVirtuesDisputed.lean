import Scholasticism.Aquinas.MoralVirtuesInGlory
import Scholasticism.Aquinas.MoralFruits
import Scholasticism.Aquinas.FrugalityTheMeasureOfTheWorkAndTheMotiveOfDisplayDisputed

namespace Aquinas.TheGoodPreservedByPatienceTheFruitOfItsActAndItsPlaceAmongVirtuesDisputed

/-- II-II.136.1, arg. 1. The objection combines Augustine on heavenly perfection with Isaiah and Revelation on the absence of suffering. It would rule out patience only if perfect possession required continued exercise in just the same adverse conditions. -/
theorem the_absence_of_adversity_in_glory_excludes_patience_as_a_virtue_only_if_the_same_material_act_must_remain
    {P : Type}
    (perfectedPatience enduresAdversity : P → Prop)
    (blessed : P)
    (peace : ¬ enduresAdversity blessed)
    (sameAct : ∀ p, perfectedPatience p → enduresAdversity p) :
    ¬ perfectedPatience blessed := fun h => peace (sameAct blessed h)

/-- II-II.136.1, arg. 2. The objector cites the hardships of the avaricious in Ecclesiastes. The same test used for apparent fortitude explains how visible endurance can persist while the choice that would make it an act of virtue is absent. -/
theorem bearing_hardship_for_gain_supplies_an_outward_resemblance_to_patience_without_the_good_end_of_the_choice
    {A : Type}
    (outwardEndurance choosesDueEnd fromPatience : A → Prop)
    (pursuit : A)
    (bearing : outwardEndurance pursuit)
    (avarice : ¬ choosesDueEnd pursuit)
    (criterion : ∀ a, fromPatience a → choosesDueEnd a) :
    ∃ a, outwardEndurance a ∧ ¬ fromPatience a := Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed.the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue outwardEndurance choosesDueEnd fromPatience pursuit bearing avarice criterion

/-- II-II.136.1, arg. 3. The objection puts the list of fruits in Galatians 5 together with the distinction of fruits from virtues. The conclusion depends on taking patience for the same referent whether a habit or an act is in question. -/
theorem pauls_listing_of_patience_as_a_fruit_excludes_a_virtue_only_if_the_word_names_one_identical_item_in_both_uses
    {X : Type}
    (fruit virtue : X → Prop)
    (namedInGalatians namedAsHabit : X)
    (paul : fruit namedInGalatians)
    (disjoint : ∀ x, fruit x → ¬ virtue x)
    (sameReferent : namedAsHabit = namedInGalatians) :
    ¬ virtue namedAsHabit := sameReferent ▸ disjoint namedInGalatians paul

/-- II-II.136.1, s. c.. The contrary cites Augustine on patience as God’s gift. His account of endurance in the answer supplies a ground for the attribution of virtue when an agent upholds a rational good in the face of sorrow. -/
theorem augustines_account_of_bearing_evil_for_a_good_gives_a_reason_to_count_it_as_virtuous
    {A : Type}
    (bearsSorrowForGood keepsGood goodAct : A → Prop)
    (endurance : A)
    (intention : bearsSorrowForGood endurance)
    (stability : ∀ a, bearsSorrowForGood a → keepsGood a)
    (virtue : ∀ a, keepsGood a → goodAct a) :
    goodAct endurance := Aquinas.PatienceAndSorrow.patience_preserves_a_rational_good_by_resisting_displacing_sorrow bearsSorrowForGood keepsGood goodAct endurance intention stability virtue

/-- II-II.136.1, ad 1. Aquinas distinguishes the earthly acts of moral virtue from their enduring end. The prophetic assurance removes the adverse material; the earlier account of moral virtue in glory retains the formal order in the enjoyment of the good. -/
theorem the_end_attained_through_patience_can_remain_in_glory_when_the_suffering_through_which_it_was_sought_has_ceased
    {A : Type}
    (adheresToEnd attainsRationalGood adverseMaterial : A → Prop)
    (blessed : A)
    (fruition : adheresToEnd blessed)
    (endReached : ∀ a, adheresToEnd a → attainsRationalGood a)
    (peace : ¬ adverseMaterial blessed) :
    attainsRationalGood blessed ∧ ¬ adverseMaterial blessed := Aquinas.MoralVirtuesInGlory.formal_rational_order_can_persist_without_earthly_struggle adheresToEnd attainsRationalGood adverseMaterial blessed fruition endReached peace

/-- II-II.136.1, ad 2. Augustine compares two ends of outwardly similar endurance. An agent who endures in order to commit a wrong fails his criterion of preferring to suffer without doing wrong. Aquinas applies his judgment to the pursuit of unjust gain. -/
theorem endurance_chosen_in_order_to_commit_a_wrong_fails_augustines_preference_for_bearing_harm_over_doing_wrong
    {A : Type}
    (bearsHardship seeksToDoWrong prefersToAvoidWrong truePatience : A → Prop)
    (pursuit : A)
    (hardship : bearsHardship pursuit)
    (purpose : seeksToDoWrong pursuit)
    (aims : ∀ a, seeksToDoWrong a → ¬ prefersToAvoidWrong a)
    (augustine : ∀ a, truePatience a → prefersToAvoidWrong a) :
    bearsHardship pursuit ∧ ¬ truePatience pursuit := ⟨hardship,fun h => aims pursuit purpose (augustine pursuit h)⟩

/-- II-II.136.1, ad 3. The reply takes the virtue as the habit and the fruit as its delightful operation. The earlier derivation of fruit in I–II.70.1 applies when the patient act preserves the good and supplies the corresponding delight. -/
theorem a_delightful_act_of_patience_can_be_counted_as_a_fruit_of_the_spirit
    {A : Type}
    (fromSpirit fitting delightful finalAct fruit : A → Prop)
    (patientAct : A)
    (operation : fromSpirit patientAct ∧ fitting patientAct ∧ finalAct patientAct)
    (pleasure : ∀ a, fitting a → delightful a)
    (designation : ∀ a, fromSpirit a → finalAct a → delightful a → fruit a) :
    fruit patientAct := Aquinas.MoralFruits.a_spiritual_fruit_is_an_operation_of_its_principle fromSpirit fitting delightful finalAct fruit patientAct operation pleasure designation

/-- II-II.136.2, arg. 1. The objection cites James 1. It infers the highest rank for patience from its perfect work in enduring adversity. The inference needs a transfer from the relevant perfection to an unqualified comparison. -/
theorem the_perfect_work_in_james_establishes_supremacy_only_if_perfection_in_one_respect_exhausts_the_ranking
    {V : Type}
    (perfectInAdversity supreme : V → Prop)
    (patience : V)
    (james : perfectInAdversity patience)
    (transfer : ∀ v, perfectInAdversity v → supreme v) :
    supreme patience := transfer patience james

/-- II-II.136.2, arg. 2. Luke 21 associates patience with possession of the soul. To rank patience above all other virtues, the objection would have to make that particular benefit outrank every direct constitution of the good. -/
theorem lukes_promise_of_possessing_ones_soul_requires_a_further_comparison_before_it_determines_the_highest_virtue
    {V : Type}
    (preservesPossession supreme : V → Prop)
    (patience : V)
    (luke : preservesPossession patience)
    (comparison : ∀ v, preservesPossession v → supreme v) :
    supreme patience := comparison patience luke

/-- II-II.136.2, arg. 3. The objection treats the root and guardian as what produces other virtues and therefore as first. The reply allows preservation through preventing an impediment. The inference uses the stronger interpretation explicitly. -/
theorem gregorys_root_and_guardian_metaphor_would_establish_priority_only_if_guardianship_meant_direct_causation
    {V : Type}
    (guardsOthers causesOthers principal : V → Prop)
    (patience : V)
    (gregory : guardsOthers patience)
    (directReading : ∀ v, guardsOthers v → causesOthers v)
    (primacy : ∀ v, causesOthers v → principal v) :
    principal patience := primacy patience (directReading patience gregory)

/-- II-II.136.2, s. c.. Gregory and Augustine supply the contrary’s list. The answer gives a reason for the comparison with justice: its direct constitution of order is prior to preserving that order from sorrow. -/
theorem the_four_principal_virtues_and_the_priority_of_direct_constitution_yield_a_comparison_above_patience
    {V : Type}
    (produces protects : V → Prop)
    (prior : V → V → Prop)
    (justice patience : V)
    (constitution : produces justice)
    (preservation : protects patience)
    (rank : ∀ v w, produces v → protects w → prior v w) :
    prior justice patience := Aquinas.PatienceAndSorrow.a_virtue_constituting_good_uses_a_more_direct_route_than_removing_an_obstacle produces protects prior justice patience constitution preservation rank

inductive DifficultyInAdversity where
  | sorrow | anger | hatred | unjustHarm
  deriving DecidableEq

def placeInSequence : DifficultyInAdversity → Nat
  | .sorrow => 0
  | .anger => 1
  | .hatred => 2
  | .unjustHarm => 3

theorem the_priority_of_sorrow_in_a_possible_sequence_of_adverse_reactions_explains_the_qualified_perfection_of_patience (d : DifficultyInAdversity) :
    placeInSequence .sorrow ≤ placeInSequence d ∧
    (placeInSequence d = placeInSequence .sorrow → d = .sorrow) := by
  cases d <;> decide

/-- II-II.136.2, ad 2. Aquinas reads possession as peaceful mastery. Patience’s removal of disturbance can thus support this particular scriptural attribution without assuming that it produces all goods of the soul. -/
theorem the_possession_of_ones_soul_in_luke_can_be_read_as_quiet_governance_when_disturbing_sorrow_is_restrained
    {P : Type}
    (preventsDisturbance quietGovernance hasPossession : P → Prop)
    (person : P)
    (steadiness : preventsDisturbance person)
    (quiet : ∀ p, preventsDisturbance p → quietGovernance p)
    (interpretationOfLuke : ∀ p, quietGovernance p → hasPossession p) :
    hasPossession person := interpretationOfLuke person (quiet person steadiness)

/-- II-II.136.2, ad 3. The reply distinguishes two causal senses behind Gregory’s root and guardian. An already possessed virtue can continue to be exercised when patience prevents sorrow from displacing it; that case permits guardianship without first producing the habit. -/
theorem removing_an_obstacle_to_the_exercise_of_an_existing_virtue_can_preserve_it_without_having_produced_it
    {V : Type}
    (preservedByPatience producedByPatience : V → Prop)
    (priorHabit : V)
    (protection : preservedByPatience priorHabit)
    (priorPossession : ¬ producedByPatience priorHabit) :
    ¬ (∀ v, preservedByPatience v → producedByPatience v) := fun h => priorPossession (h priorHabit protection)

end Aquinas.TheGoodPreservedByPatienceTheFruitOfItsActAndItsPlaceAmongVirtuesDisputed
