import Scholasticism.Aquinas.MoralSinSubject
import Scholasticism.Aquinas.PersonsWrongedAndPersonsResponsible

namespace Aquinas.WillingAsSourceAndSubjectOfAnAct

/-- I-II.74.1, arg. 1. The objection takes evil as outside intention and adds the premise that willing a sinful act requires the disorder itself to be the intended object. -/
theorem the_dionysian_principle_excludes_a_fault_from_the_will_only_if_willing_a_fault_requires_choosing_evil_as_evil
    {A : Type}
    (fault : A)
    (chosenAsEvil inWill : A → Prop)
    (dionysius : ¬ chosenAsEvil fault)
    (transfer : ∀ a, inWill a → chosenAsEvil a) :
    ¬ inWill fault := fun h => dionysius (transfer _ h)

/-- I-II.74.1, ad 1. Aquinas distinguishes the object chosen and the description under which it is wanted. An apparent good may be objectively disordered. -/
theorem a_chosen_object_can_be_evil_and_appear_good_to_the_agent_without_the_agent_choosing_it_under_the_description_of_evil
    {A : Type}
    (object : A)
    (appearsGood evil wants choosesAsEvil : A → Prop)
    (caseOfChoice : appearsGood object ∧ evil object ∧ wants object)
    (intention : ∀ a, appearsGood a → wants a → ¬ choosesAsEvil a) :
    (wants object ∧ evil object ∧ ¬ choosesAsEvil object) ∧ ¬ (∀ a, wants a → ¬ evil a) := ⟨⟨caseOfChoice.2.2,caseOfChoice.2.1,intention _ caseOfChoice.1 caseOfChoice.2.2⟩,fun all => all _ caseOfChoice.2.2 caseOfChoice.2.1⟩

/-- I-II.74.1, arg. 2. For a merely apparent good the objector assigns error to apprehension. He treats a defect in apprehension as incompatible with a voluntary defect in the same choice. -/
theorem attributing_an_error_to_apprehension_excludes_willing_from_culpability_only_on_an_assumption_of_exclusive_responsibility
    {A : Type}
    (choice : A)
    (appearsGood actualGood apprehensiveError voluntaryDefect : A → Prop)
    (deception : appearsGood choice ∧ ¬ actualGood choice)
    (diagnosis : ∀ a, appearsGood a → ¬ actualGood a → apprehensiveError a)
    (separation : ∀ a, apprehensiveError a → ¬ voluntaryDefect a) :
    apprehensiveError choice ∧ ¬ voluntaryDefect choice := by
  have e := diagnosis _ deception.1 deception.2
  exact ⟨e,separation _ e⟩

/-- I-II.74.1, ad 2. Invincible ignorance supplies the limiting case. An error in apprehension alone does not settle whether the agent could exercise voluntary control. -/
theorem an_apprehensive_error_can_be_an_object_of_imputation_only_if_it_is_subject_to_the_will_in_the_relevant_way
    {A : Type}
    (invincible negligent : A)
    (error underWill imputable : A → Prop)
    (unavoidable : error invincible ∧ ¬ underWill invincible)
    (blameworthy : error negligent ∧ imputable negligent)
    (necessary : ∀ a, imputable a → underWill a) :
    (error invincible ∧ ¬ imputable invincible) ∧ underWill negligent ∧ ¬ (∀ a, error a → imputable a) := by
  have ex : ¬ imputable invincible := fun h => unavoidable.2 (necessary _ h)
  exact ⟨⟨unavoidable.1,ex⟩,necessary _ blameworthy.2,fun all => ex (all _ unavoidable.1)⟩

/-- I-II.74.1, arg. 3. The printed margin points to On Free Choice III.17 for the formula. Augustine argues that any earlier nonvoluntary cause lacks fault. The objection adds a metaphysical exclusion of efficient cause and recipient. -/
theorem the_claim_that_the_will_is_first_in_culpable_causation_yields_exclusion_from_subjecthood_only_if_its_causation_is_transitive
    {P C : Type}
    (will : P)
    (firstCulpable movesOther subjectOf : P → Prop)
    (prior voluntary inVoluntaryRoot imputable : C → Prop)
    (augustinian : firstCulpable will)
    (transitivity : ∀ p, firstCulpable p → movesOther p)
    (separation : ∀ p, movesOther p → ¬ subjectOf p)
    (sameRoot : ∀ c, prior c → voluntary c → inVoluntaryRoot c)
    (accountable : ∀ c, imputable c → voluntary c) :
    (∀ c, prior c → ¬ inVoluntaryRoot c → ¬ imputable c) ∧ ¬ subjectOf will := ⟨fun c earlier outside blame => outside (sameRoot c earlier (accountable c blame)),separation _ (transitivity _ augustinian)⟩

/-- I-II.74.1, ad 3. Aquinas limits the objection to action passing from the efficient source into something else. In self-movement of will the subject of the immanent act is its source. -/
theorem a_power_can_be_both_origin_and_subject_of_an_immanent_act_without_making_an_external_patient_the_subject_of_that_same_act
    {A P : Type}
    (choice : A)
    (will patient : P)
    (source subjectOf : A → P)
    (immanent : A → Prop)
    (power : source choice = will)
    (immanence : immanent choice)
    (stays : ∀ a, immanent a → subjectOf a = source a)
    (outside : will ≠ patient) :
    (subjectOf choice = will ∧ source choice = will) ∧ subjectOf choice ≠ patient := by
  have h := (stays _ immanence).trans power
  exact ⟨⟨h,power⟩,fun e => outside (h.symm.trans e)⟩

/-- I-II.74.1, s. c.. Augustine Retractations I.9.4 affirms both uses of the will and adds the need for liberating and helping grace. The qualification concerns sufficiency and is supplied by Augustine’s following sentence. -/
theorem one_faculty_of_willing_can_be_present_in_right_living_and_in_fault_without_making_unaided_will_sufficient_for_right_living
    {A : Type}
    (right fault : A)
    (rightlyLiving sins wills helped : A → Prop)
    (twoActs : rightlyLiving right ∧ sins fault)
    (voluntaryGood : ∀ a, rightlyLiving a → wills a ∧ helped a)
    (voluntaryFault : ∀ a, sins a → wills a)
    (contrary : ∀ a, sins a → ¬ rightlyLiving a) :
    (wills right ∧ helped right ∧ wills fault) ∧ ¬ (∀ a, wills a → rightlyLiving a) := by
  have g := voluntaryGood _ twoActs.1
  have f := voluntaryFault _ twoActs.2
  exact ⟨⟨g.1,g.2,f⟩,fun all => contrary _ twoActs.2 (all _ f)⟩

/-- I-II.74.1, co.. Aquinas distinguishes actions that remain in their agent from those passing to external matter. The latter’s distinct patient neither identifies nor excludes the subject of the voluntary act. -/
theorem the_will_can_be_the_subject_of_a_fault_although_the_material_result_of_an_exterior_action_is_in_a_distinct_patient
    {A P : Type}
    (choice : A)
    (will patient : P)
    (origin subjectOf : A → P → Prop)
    (voluntaryFault : A → Prop)
    (wrong : voluntaryFault choice)
    (sourceOfChoice : ∀ a, voluntaryFault a → origin a will)
    (inner : ∀ a p, origin a p → subjectOf a p)
    (distinction : will ≠ patient) :
    (subjectOf choice will ∧ will ≠ patient) ∧ ¬ (∀ p, subjectOf choice p → p = patient) := by
  have w := Aquinas.MoralSinSubject.will_is_a_subject_of_voluntary_fault origin subjectOf voluntaryFault will choice wrong sourceOfChoice inner
  exact ⟨⟨w,distinction⟩,fun all => distinction (all _ w)⟩

/-- I-II.74.2, arg. 1. Augustine’s claim that no one sins without will gives a necessary principle. The objector obtains exclusivity by identifying every participating subject with that necessary first principle. -/
theorem requiring_will_for_every_fault_does_not_by_itself_equate_the_will_with_every_participating_power
    {A P : Type}
    (fault : A)
    (will : P)
    (voluntary : A → Prop)
    (participates : A → P → Prop)
    (withWill : voluntary fault)
    (presumedExclusive : ∀ a p, voluntary a → participates a p → p = will) :
    ∀ p, participates fault p → p = will := fun p h => presumedExclusive _ p withWill h

/-- I-II.74.2, ad 1. The will is first in moving. A faculty that it moves can act in its own mode, giving distinct roles in the same fault. -/
theorem the_first_mover_and_a_moved_faculty_can_both_contribute_to_one_voluntary_act
    {P A : Type}
    (will appetite : P)
    (act : A)
    (commands : P → P → Prop)
    (exercises : P → A → Prop)
    (firstSource : P → A → Prop)
    (command : commands will appetite)
    (exercise : exercises appetite act)
    (origin : ∀ p q a, commands p q → exercises q a → firstSource p a)
    (different : will ≠ appetite) :
    (firstSource will act ∧ exercises appetite act) ∧ will ≠ appetite := ⟨⟨origin will appetite act command exercise,exercise⟩,different⟩

/-- I-II.74.2, arg. 2. The objector treats the universal good according to reason as the proper object of will and requires every subject of fault to have this universal object in its own right. -/
theorem exclusive_order_to_rational_good_would_make_will_the_only_subject_if_every_moral_subject_had_to_have_that_as_its_own_formal_object
    {P : Type}
    (will : P)
    (universalGood subjectOfFault : P → Prop)
    (exclusive : ∀ p, universalGood p → p = will)
    (required : ∀ p, subjectOfFault p → universalGood p) :
    ∀ p, subjectOfFault p → p = will := fun p h => exclusive p (required p h)

/-- I-II.74.2, ad 2. Another faculty has its particular good and can act under a rational measure. It need not have the universal good as its own immediate object. -/
theorem a_particular_good_can_become_the_object_of_virtue_or_fault_through_participation_in_reason_and_will
    {P : Type}
    (appetite : P)
    (particularGood participates rationallyMeasured hasUniversalObject : P → Prop)
    (particular : particularGood appetite ∧ ¬ hasUniversalObject appetite)
    (shared : participates appetite)
    (standard : ∀ p, particularGood p → participates p → rationallyMeasured p) :
    (rationallyMeasured appetite ∧ ¬ hasUniversalObject appetite) ∧ ¬ (∀ p, rationallyMeasured p → hasUniversalObject p) := by
  have m := standard _ particular.1 shared
  exact ⟨⟨m,particular.2⟩,fun all => particular.2 (all _ m)⟩

/-- I-II.74.2, arg. 3. The objection compares them because both can be moved by will. The exclusion of the inner power requires the stronger premise that this similarity preserves every moral role. -/
theorem if_external_limbs_and_inner_powers_participated_in_exactly_the_same_way_their_common_being_moved_would_not_distinguish_subjects_of_fault
    {P : Type}
    (limb appetite : P)
    (moved eligible : P → Prop)
    (similar : moved limb ∧ moved appetite)
    (external : ¬ eligible limb)
    (transfer : ∀ p q, moved p → moved q → eligible p → eligible q) :
    ¬ eligible appetite := fun h => external (transfer appetite limb similar.2 similar.1 h)

/-- I-II.74.2, ad 3. Both the organ and the power can be moved. Only the latter is described as also acting in a measure from itself under reason. The analogy to political governance concerns this difference. -/
theorem being_moved_does_not_make_an_inner_appetite_a_mere_bodily_instrument_when_it_also_acts_as_a_principle
    {P : Type}
    (limb appetite : P)
    (moved actsAsPrinciple : P → Prop)
    (organ : moved limb ∧ ¬ actsAsPrinciple limb)
    (faculty : moved appetite ∧ actsAsPrinciple appetite) :
    (moved limb ∧ moved appetite) ∧ limb ≠ appetite ∧ ¬ (∀ p, moved p → ¬ actsAsPrinciple p) := ⟨⟨organ.1,faculty.1⟩,fun e => organ.2 (e ▸ faculty.2),fun all => all _ faculty.1 faculty.2⟩

/-- I-II.74.2, s. c.. The contrary argument takes another power capable of virtue and applies the premise that contraries concern the same subject. -/
theorem a_faculty_distinct_from_will_can_be_a_subject_of_fault_if_contrary_virtues_and_faults_admit_the_same_subject
    {P : Type}
    (will appetite : P)
    (virtueSubject faultSubject : P → Prop)
    (power : virtueSubject appetite)
    (contraries : ∀ p, virtueSubject p → faultSubject p)
    (distinct : appetite ≠ will) :
    (∃ p, p ≠ will ∧ faultSubject p) ∧ ¬ (∀ p, faultSubject p → p = will) := by
  have f := contraries _ power
  exact ⟨⟨appetite,distinct,f⟩,fun all => distinct (all _ f)⟩

/-- I-II.74.2, co.. The act can be elicited by will or commanded by it. Its presence in the commanded faculty refutes exclusivity of will as subject. -/
theorem the_capacity_of_a_distinct_faculty_to_receive_a_voluntary_command_makes_it_eligible_as_a_subject_of_fully_voluntary_disorder
    {P : Type}
    (faculty will : P)
    (commanded eligible : P → Prop)
    (distinct : faculty ≠ will)
    (control : commanded faculty)
    (participation : ∀ p, commanded p → eligible p) :
    (∃ p, p ≠ will ∧ eligible p) ∧ ¬ (∀ p, eligible p → p = will) := by
  have other := Aquinas.MoralSinSubject.command_extends_voluntariness_to_other_powers commanded eligible faculty will distinct control participation
  exact ⟨other,fun all => distinct (all _ (participation _ control))⟩

end Aquinas.WillingAsSourceAndSubjectOfAnAct
