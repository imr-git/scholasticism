import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Aquinas.WillingAsSourceAndSubjectOfAnAct

namespace Aquinas.SensoryMovementsDeliberationAndTheLastEnd

/-- I-II.74.3, arg. 1. The objection treats praise and blame as proper to human beings and sensitive appetite as common to other animals. The transfer from a shared power to a shared incapacity needs a further premise. -/
theorem a_power_shared_with_other_animals_would_exclude_fault_in_its_human_exercise_only_if_its_mode_of_exercise_were_identical
    {P : Type}
    (human beast : P)
    (sensitive eligible : P → Prop)
    (common : sensitive human ∧ sensitive beast)
    (animal : ¬ eligible beast)
    (transfer : ∀ p q, sensitive p → sensitive q → eligible p → eligible q) :
    ¬ eligible human := fun h => animal (transfer human beast common.1 common.2 h)

/-- I-II.74.3, ad 1. Aquinas adds the human power’s participation in reason and compares cogitation and reminiscence. The relevance to fault lies in acting under voluntary direction. -/
theorem the_same_description_as_sensitive_can_apply_to_a_human_and_animal_power_without_equating_their_capacity_for_rational_direction
    {P : Type}
    (human beast : P)
    (sensitive underReason eligible : P → Prop)
    (common : sensitive human ∧ sensitive beast)
    (difference : underReason human ∧ ¬ underReason beast)
    (participating : ∀ p, sensitive p → underReason p → eligible p) :
    (eligible human ∧ sensitive beast) ∧ ¬ (∀ p, sensitive p → underReason p) := ⟨⟨participating _ common.1 difference.1,common.2⟩,fun all => difference.2 (all _ common.2)⟩

/-- I-II.74.3, arg. 2. The objector invokes Augustine on avoidability and the serpent image in Trinity XII. The norm excuses this individual movement only after unavoidability is shown of this movement. -/
theorem the_impossibility_of_avoiding_every_disorder_does_not_supply_the_objectors_needed_premise_that_a_specific_movement_is_unavoidable
    {A : Type}
    (movement : A)
    (imputable avoidable : A → Prop)
    (responsibility : ∀ a, imputable a → avoidable a)
    (purported : ¬ avoidable movement) :
    ¬ imputable movement := fun h => purported (responsibility _ h)

/-- I-II.74.3, ad 2. Aquinas gives a movement of vainglory arising when attention turns to study to resist bodily desire. A two-course model identifies for each impulse a suitable course and rules out one that works for both. This is the same quantifier distinction used in the need for grace. -/
theorem the_case_of_turning_to_study_can_admit_a_way_to_resist_each_single_impulse_without_a_single_way_that_resists_every_impulse
    (prevents : Bool → Bool → Prop)
    (model : ∀ course event, prevents course event ↔ course = event) :
    (∀ event, ∃ course, prevents course event) ∧ ¬ (∃ course, ∀ event, prevents course event) := by
  obtain ⟨each,neverAll⟩ := Aquinas.MoralNeedForGrace.particular_avoidability_is_not_joint_avoidability
  constructor
  · intro event
    obtain ⟨course,h⟩ := each event
    exact ⟨course,(model course event).2 h⟩
  · rintro ⟨course,h⟩
    exact neverAll ⟨course,fun event => (model course event).1 (h event)⟩

/-- I-II.74.3, arg. 3. The objection uses Ethics IX on what a human being principally does and transfers the measure of a complete act to every accountable act. -/
theorem the_exclusion_of_all_imputation_for_a_premature_movement_depends_on_requiring_complete_deliberation_for_every_own_act
    {A : Type}
    (movement : A)
    (deliberate own imputable : A → Prop)
    (before : ¬ deliberate movement)
    (presumed : ∀ a, own a → deliberate a)
    (attribution : ∀ a, imputable a → own a) :
    ¬ imputable movement := fun h => before (presumed _ (attribution _ h))

/-- I-II.74.3, ad 3. The reply distinguishes incomplete from fully deliberated human action and assigns a venial classification to the disordered first motion in question. -/
theorem a_movement_prior_to_full_deliberation_can_lack_the_perfection_of_a_human_act_without_being_entirely_outside_the_genus_of_fault
    {A : Type}
    (movement : A)
    (deliberated complete disordered venial : A → Prop)
    (before : ¬ deliberated movement)
    (fault : disordered movement)
    (full : ∀ a, complete a → deliberated a)
    (incompleteKind : ∀ a, disordered a → ¬ complete a → venial a) :
    ¬ complete movement ∧ venial movement := by
  have n : ¬ complete movement := fun h => before (full _ h)
  exact ⟨n,incompleteKind _ fault n⟩

/-- I-II.74.3, s. c.. The counterauthority reads Romans 7 through Augustine’s treatment of concupiscence. The description of an unwanted evil distinguishes the sensitive movement from full rational consent. -/
theorem the_pauline_unwanted_movement_can_be_attributed_to_sensitive_appetite_without_becoming_a_deliberately_willed_evil
    {A : Type}
    (motion : A)
    (concupiscence hated inAppetite endorsed : A → Prop)
    (paul : concupiscence motion ∧ hated motion)
    (appetite : ∀ a, concupiscence a → inAppetite a)
    (refusal : ∀ a, hated a → ¬ endorsed a) :
    (inAppetite motion ∧ ¬ endorsed motion) ∧ ¬ (∀ a, inAppetite a → endorsed a) := by
  have a := appetite _ paul.1
  have n := refusal _ paul.2
  exact ⟨⟨a,n⟩,fun all => n (all _ a)⟩

/-- I-II.74.3, co.. Aquinas extends the earlier principle to sensitive appetite under voluntary control. It is the disordered exercise thus controlled that the proof grades. -/
theorem a_disordered_movement_of_sensitive_appetite_can_be_imputable_when_it_participates_in_the_wills_direction
    {A : Type}
    (movement : A)
    (sensory commanded voluntary disordered imputable : A → Prop)
    (caseOfMotion : sensory movement ∧ commanded movement ∧ disordered movement)
    (participates : ∀ a, commanded a → voluntary a)
    (grading : ∀ a, voluntary a → disordered a → imputable a) :
    sensory movement ∧ imputable movement := ⟨caseOfMotion.1,Aquinas.MoralSinSubject.sensitive_appetite_can_participate_in_voluntary_disorder voluntary disordered imputable movement (participates _ caseOfMotion.2.1) caseOfMotion.2.2 grading⟩

/-- I-II.74.4, arg. 1. The objection treats the sensible object of a deliberate mortal sin as evidence that sensuality itself can determine its mortality. -/
theorem the_presence_of_bodily_pleasure_in_a_mortal_fault_does_not_by_itself_locate_the_mortality_in_the_sensitive_power
    {A : Type}
    (fault : A)
    (bodilyObject mortal mortalFromSense : A → Prop)
    (instanceOfFault : bodilyObject fault ∧ mortal fault)
    (transfer : ∀ a, bodilyObject a → mortal a → mortalFromSense a) :
    mortalFromSense fault := transfer _ instanceOfFault.1 instanceOfFault.2

/-- I-II.74.4, ad 1. Aquinas allows sensitive participation while assigning ultimate orientation to reason. Cooperation in the act is not sufficient to establish the relevant source of mortality. -/
theorem sensitive_appetite_can_contribute_to_an_act_whose_mortal_character_requires_the_rational_direction_of_an_end
    {A : Type}
    (choice : A)
    (sensoryContribution rationalConsent mortal senseAlone : A → Prop)
    (mixed : sensoryContribution choice ∧ mortal choice)
    (endRule : ∀ a, mortal a → rationalConsent a)
    (alone : ∀ a, senseAlone a → ¬ rationalConsent a) :
    (sensoryContribution choice ∧ rationalConsent choice) ∧ ¬ senseAlone choice := by
  have r := endRule _ mixed.2
  exact ⟨⟨mixed.1,r⟩,fun h => alone _ h r⟩

/-- I-II.74.4, arg. 2. The objection places temperance and fortitude in the sensitive powers and invokes the maxim about subjects of contraries. Perfect virtue’s dependence on rational choice is not yet considered. -/
theorem locating_an_appetitive_virtue_in_the_sensitive_power_yields_an_argument_for_mortal_fault_there_only_if_the_contraries_are_compared_under_exactly_the_same_respect
    {P : Type}
    (sense : P)
    (hasVirtue canBearMortal : P → Prop)
    (virtue : hasVirtue sense)
    (transfer : ∀ p, hasVirtue p → canBearMortal p) :
    canBearMortal sense := transfer _ virtue

/-- I-II.74.4, ad 2. Aquinas invokes the rational act accompanying moral virtue. A movement lacking the contribution of prudence cannot be its complete exercise. -/
theorem the_perfected_act_of_an_appetitive_virtue_requires_choice_and_prudence_even_when_the_virtue_perfects_a_sensitive_power
    {A : Type}
    (habitAct movement : A)
    (completed chooses prudent sensory : A → Prop)
    (exercise : completed habitAct ∧ sensory habitAct)
    (constituent : ∀ a, completed a → chooses a ∧ prudent a)
    (movementOnly : sensory movement ∧ ¬ prudent movement) :
    (sensory habitAct ∧ chooses habitAct ∧ prudent habitAct) ∧ ¬ completed movement := ⟨⟨exercise.2,constituent _ exercise.1⟩,fun h => movementOnly.2 (constituent _ h).2⟩

/-- I-II.74.4, arg. 3. The objection infers the location of mortal fault from venial fault’s disposing to it. The inference assumes one general model for dispositions. -/
theorem a_disposition_would_force_its_completion_into_the_same_faculty_if_every_disposition_shared_the_subject_of_its_result
    {D P : Type}
    (venial mortal : D)
    (sense : P)
    (located : D → P)
    (disposes : D → D → Prop)
    (occasion : disposes venial mortal)
    (start : located venial = sense)
    (transfer : ∀ x y, disposes x y → located x = located y) :
    located mortal = sense := (transfer _ _ occasion).symm.trans start

/-- I-II.74.4, ad 3. Aquinas distinguishes incipient and complete knowledge, heat and the form of fire, and the disposition of intellect by imagination. The third supplies the counterexample. -/
theorem a_good_imagination_can_dispose_toward_knowledge_in_a_different_power_so_disposition_alone_does_not_locate_the_result
    {D P : Type}
    (image knowledge : D)
    (imagination intellect : P)
    (located : D → P)
    (disposes : D → D → Prop)
    (prepares : disposes image knowledge)
    (powers : located image = imagination ∧ located knowledge = intellect)
    (distinct : imagination ≠ intellect) :
    disposes image knowledge ∧ ¬ (∀ x y, disposes x y → located x = located y) := ⟨prepares,fun all => distinct (powers.1.symm.trans ((all _ _ prepares).trans powers.2))⟩

/-- I-II.74.4, s. c.. The contrary invokes Augustine and the gloss on Romans 7. The coexistence is a counterinstance to universal identification. -/
theorem the_remaining_movement_of_appetite_in_someone_in_grace_prevents_identifying_every_such_movement_with_a_mortal_fault
    {P : Type}
    (person : P)
    (inGrace disorderedMotion mortal : P → Prop)
    (witness : inGrace person ∧ disorderedMotion person)
    (exclusion : ∀ p, inGrace p → ¬ mortal p) :
    (disorderedMotion person ∧ ¬ mortal person) ∧ ¬ (∀ p, disorderedMotion p → mortal p) := by
  have n := exclusion _ witness.1
  exact ⟨⟨witness.2,n⟩,fun all => n (all _ witness.2)⟩

/-- I-II.74.4, co.. A mortal disorder is defined by loss of the principle of spiritual life. The ability to order by a last end belongs to reason; the object of sensitive appetite has a more restricted range. -/
theorem the_faculty_incapable_of_ordering_to_the_ultimate_end_is_incapable_of_mortal_fault_by_itself_even_when_it_can_produce_a_sensitive_movement
    {P : Type}
    (sense : P)
    (sensitive capableOfEnd capableMortal : P → Prop)
    (appetite : sensitive sense)
    (limit : ¬ capableOfEnd sense)
    (mortality : ∀ p, capableMortal p → capableOfEnd p) :
    (sensitive sense ∧ ¬ capableMortal sense) ∧ ¬ (∀ p, sensitive p → capableMortal p) := by
  have n := Aquinas.MoralSinSubject.sensitive_appetite_alone_cannot_reverse_the_last_end capableOfEnd capableMortal sense limit mortality
  exact ⟨⟨appetite,n⟩,fun all => n (all _ appetite)⟩

end Aquinas.SensoryMovementsDeliberationAndTheLastEnd
