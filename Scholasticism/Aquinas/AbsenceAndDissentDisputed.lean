import Scholasticism.Aquinas.KnowledgeDisputed
import Scholasticism.Aquinas.FaithUnbelief

namespace Aquinas.AbsenceAndDissentDisputed

/-- II-II.10.1, arg. 1. The objection distinguishes natural capacity for faith from possession of faith by grace, and identifies the disputed fault with bare absence. -/
theorem if_lack_of_a_gracious_gift_were_the_whole_case_no_contrary_to_nature_would_follow
    {A : Type}
    (contraryToNature sinful : A → Prop)
    (privation : A)
    (innocentAbsence : ¬ contraryToNature privation)
    (damascene : ∀ a, sinful a → contraryToNature a) :
    ¬ sinful privation := fun h => innocentAbsence (damascene privation h)

/-- II-II.10.1, arg. 2. The objection joins Romans 10 on hearing to a requirement of avoidability for a fault. -/
theorem when_hearing_is_unavailable_a_voluntariness_requirement_blocks_imputing_failure_to_assent
    {P : Type}
    (hasHeard couldAssent culpablyFails : P → Prop)
    (person : P)
    (noHearing : ¬ hasHeard person)
    (access : ∀ p, couldAssent p → hasHeard p)
    (voluntariness : ∀ p, culpablyFails p → couldAssent p) :
    ¬ culpablyFails person := fun h => noHearing (access person (voluntariness person h))

/-- II-II.10.1, arg. 3. The objection combines complete coverage by the capital vices with its supposition that unbelief falls under none. -/
theorem a_universal_reduction_to_capital_vices_would_exclude_a_case_belonging_to_none
    {A V : Type}
    (sinful : A → Prop)
    (arisesFrom : A → V → Prop)
    (unbelief : A)
    (capitalDivision : ∀ a, sinful a → ∃ v, arisesFrom a v)
    (outside : ¬ (∃ v, arisesFrom unbelief v)) :
    ¬ sinful unbelief := fun h => outside (capitalDivision unbelief h)

/-- II-II.10.1, s. c.. Aquinas presupposes faith as a virtue and uses the maxim that a contrary disposition belongs to vice. -/
theorem opposition_to_a_virtue_supplies_a_ground_for_the_classification_of_deliberate_resistance
    {V A : Type}
    (virtue : V → Prop)
    (opposes : A → V → Prop)
    (vicious : A → Prop)
    (faith : V)
    (resistance : A)
    (virtueOfFaith : virtue faith)
    (opposition : opposes resistance faith)
    (maxim : ∀ a v, virtue v → opposes a v → vicious a) :
    vicious resistance := maxim resistance faith virtueOfFaith opposition

/-- II-II.10.1, ad 1. The reply assigns the human mind a natural openness to instruction and distinguishes the fault of actively opposing it from failing to possess a gift by nature. -/
theorem capacity_to_receive_a_word_and_already_possessing_the_gift_are_distinct
    {A : Type}
    (activelyResists opposesNaturalOpenness personallyHasGift : A → Prop)
    (resistant : A)
    (refusal : activelyResists resistant)
    (norm : ∀ a, activelyResists a → opposesNaturalOpenness a)
    (giftAbsent : ¬ personallyHasGift resistant) :
    opposesNaturalOpenness resistant ∧ ¬ personallyHasGift resistant := ⟨norm resistant refusal, giftAbsent⟩

/-- II-II.10.1, ad 2. Aquinas explicitly restricts the objection to simple negation. The earlier respondeo excludes the inference to voluntary rejection. -/
theorem the_hearing_objection_establishes_the_case_of_bare_absence_before_proposal
    {P : Type}
    (heard lacksFaith resists : P → Prop)
    (person : P)
    (beforePreaching : ¬ heard person)
    (ignorance : lacksFaith person)
    (resistanceRequiresProposal : ∀ p, resists p → heard p) :
    lacksFaith person ∧ ¬ resists person := Aquinas.FaithUnbelief.absence_before_preaching_does_not_imply_refusal heard lacksFaith resists person beforePreaching ignorance resistanceRequiresProposal

/-- II-II.10.1, ad 3. One reply associates refusal to submit to a rule with pride and Gregory’s presumption of novelties. Aquinas also questions the proposed exhaustiveness of the capital list. -/
theorem a_fault_can_arise_from_pride_without_being_identical_to_its_cause
    {F : Type}
    (arisesFrom : F → F → Prop)
    (capital : F → Prop)
    (pride presumption : F)
    (causation : arisesFrom presumption pride)
    (genericCause : capital pride)
    (distinctFault : presumption ≠ pride) :
    ∃ f, capital f ∧ arisesFrom presumption f ∧ presumption ≠ f := ⟨pride, genericCause, causation, distinctFault⟩

/-- II-II.10.2, arg. 1. The objection cites Augustine’s universal statement about sin and applies it to the case already distinguished as culpable. -/
theorem locating_every_sin_in_the_will_yields_a_volitional_attribution_of_culpable_dissent
    {A : Type}
    (sinful attributableToWill : A → Prop)
    (dissent : A)
    (culpability : sinful dissent)
    (augustine : ∀ a, sinful a → attributableToWill a) :
    attributableToWill dissent := augustine dissent culpability

/-- II-II.10.2, arg. 2. The objection identifies the contempt of preaching as the ground of culpability and places contempt in the will. -/
theorem the_contempt_that_motivates_a_refusal_is_an_act_of_will
    {A : Type}
    (contempt volitional : A → Prop)
    (motivates : A → A → Prop)
    (motive dissent : A)
    (disposition : contempt motive)
    (subjectOfContempt : ∀ a, contempt a → volitional a)
    (moves : motivates motive dissent) :
    ∃ a, volitional a ∧ motivates a dissent := ⟨motive, subjectOfContempt motive disposition, moves⟩

/-- II-II.10.2, arg. 3. The objection cites the gloss on a deceptive appearance in Second Corinthians and reasons from the hearer’s upright intent. -/
theorem a_mistake_about_a_speakers_identity_can_coexist_with_the_intention_to_follow_truth
    {P : Type}
    (mistakenIdentity intendsGood culpableForThatMistake : P → Prop)
    (hearer : P)
    (appearance : mistakenIdentity hearer)
    (upright : intendsGood hearer)
    (gloss : ∀ p, intendsGood p → ¬ culpableForThatMistake p) :
    ∃ p, mistakenIdentity p ∧ ¬ culpableForThatMistake p := ⟨hearer, appearance, gloss hearer upright⟩

/-- II-II.10.2, s. c.. The opposed authority applies the maxim of a common subject for contraries to faith and dissent. -/
theorem contraries_in_one_subject_place_intellectual_dissent_in_the_power_of_faith
    {A P : Type}
    (contrary : A → A → Prop)
    (subjectOf : A → P)
    (faith dissent : A)
    (intellect : P)
    (opposition : contrary dissent faith)
    (faculty : subjectOf faith = intellect)
    (maxim : ∀ a b, contrary a b → subjectOf a = subjectOf b) :
    subjectOf dissent = intellect := (maxim dissent faith opposition).trans faculty

/-- II-II.10.2, ad 1. The reply refers back to the account of the willing cause and intellectual elicitation of dissent in the respondeo. -/
theorem the_attribution_of_a_fault_to_the_moving_will_leaves_its_proximate_subject_open
    {P : Type}
    (elicitsDissent movesDissent : P → Prop)
    (intellect will : P)
    (elicitation : elicitsDissent intellect)
    (motion : movesDissent will)
    (directSubject : ¬ elicitsDissent will) :
    intellect ≠ will ∧ movesDissent will := Aquinas.FaithUnbelief.dissent_has_distinguishable_proximate_and_moving_principles elicitsDissent movesDissent intellect will elicitation motion directSubject

/-- II-II.10.2, ad 2. Aquinas assigns contempt to the will and the resulting judgment of dissent to the intellect. -/
theorem volitional_contempt_can_cause_an_intellectual_dissent_in_a_different_power
    {A P : Type}
    (causes : A → A → Prop)
    (faculty : A → P)
    (contempt dissent : A)
    (will intellect : P)
    (causation : causes contempt dissent)
    (firstSubject : faculty contempt = will)
    (secondSubject : faculty dissent = intellect)
    (powers : will ≠ intellect) :
    ∃ a b, causes a b ∧ faculty a ≠ faculty b := ⟨contempt, dissent, causation, fun h => powers (firstSubject.symm.trans (h.trans secondSubject))⟩

/-- II-II.10.2, ad 3. The reply separates being mistaken by a sensible appearance from abandoning a true judgment when false teaching is added. -/
theorem a_false_identification_is_distinct_from_adhering_to_a_further_false_teaching
    {A : Type}
    (falseIdentification assentsToFalseTeaching : A → Prop)
    (encounter : A)
    (appearance : falseIdentification encounter)
    (retainsTruth : ¬ assentsToFalseTeaching encounter) :
    ¬ (∀ a, falseIdentification a → assentsToFalseTeaching a) := fun h => retainsTruth (h encounter appearance)

/-- II-II.10.3, arg. 1. The objection compares a Catholic with grave moral faults and a dissenter otherwise judged blameless, taking Augustine’s reluctance to rank them as relevant. -/
theorem augustines_suspension_of_judgment_challenges_a_ranking_based_on_a_religious_description_alone
    {P : Type}
    (professesCatholicFaith seriousConductFault : P → Prop)
    (first second : P)
    (firstCase : professesCatholicFaith first ∧ seriousConductFault first)
    (secondCase : ¬ professesCatholicFaith second ∧ ¬ seriousConductFault second) :
    ∃ p q, professesCatholicFaith p ∧ seriousConductFault p ∧ ¬ professesCatholicFaith q ∧ ¬ seriousConductFault q := ⟨first, second, firstCase.1, firstCase.2, secondCase⟩

/-- II-II.10.3, arg. 2. The objection reads First Timothy on Paul’s ignorance in unbelief as a factor in his receiving mercy and infers a limit on aggravation. -/
theorem a_factor_mitigating_pauls_conduct_cannot_also_aggravate_it_under_a_uniform_comparison
    {A : Type}
    (mitigates aggravatesInSameRespect : A → Prop)
    (ignorance : A)
    (paulineTestimony : mitigates ignorance)
    (sameComparison : ∀ a, mitigates a → ¬ aggravatesInSameRespect a) :
    ¬ aggravatesInSameRespect ignorance := sameComparison ignorance paulineTestimony

/-- II-II.10.3, arg. 3. The objection cites Hebrews 10 on graver offense after receiving a sacred gift and invokes proportionality of consequence to fault. -/
theorem different_accountability_for_the_same_wrong_can_follow_from_difference_in_knowledge
    {P : Type}
    (incursGreaterAccountability moreGraveInThisCase : P → P → Prop)
    (informed other : P)
    (hebrews : incursGreaterAccountability informed other)
    (proportionality : ∀ p q, incursGreaterAccountability p q → moreGraveInThisCase p q) :
    moreGraveInThisCase informed other := proportionality informed other hebrews

/-- II-II.10.3, s. c.. The counterauthority interprets John 15 as referring particularly to the fault that leaves other sins retained. -/
theorem augustines_reading_of_the_general_name_of_sin_assigns_a_special_gravity_to_deliberate_refusal
    {F : Type}
    (obstructsRemission especiallyGrave : F → Prop)
    (refusal : F)
    (johannineReading : obstructsRemission refusal)
    (theologicalPrinciple : ∀ f, obstructsRemission f → especiallyGrave f) :
    especiallyGrave refusal := theologicalPrinciple refusal johannineReading

/-- II-II.10.3, ad 1. The reply distinguishes a comparison by kind from the judgment about persons with very different aggravating or mitigating circumstances. -/
theorem the_rank_of_kinds_does_not_by_itself_rank_individual_acts_under_all_circumstances
    {A K : Type}
    (kind : A → K)
    (higherKind : K → K → Prop)
    (graverActual : A → A → Prop)
    (first second : A)
    (kindOrder : higherKind (kind first) (kind second))
    (qualification : ¬ graverActual first second) :
    ¬ (∀ a b, higherKind (kind a) (kind b) → graverActual a b) := fun h => qualification (h first second kindOrder)

/-- II-II.10.3, ad 2. Aquinas locates the mitigating ground in ignorance and the aggravating ground in resistance, distinguishing Paul’s case from malicious refusal. -/
theorem ignorance_and_resistance_can_contribute_oppositely_to_an_assessment_in_different_respects
    {F : Type}
    (mitigatesByIgnorance aggravatesByResistance : F → Prop)
    (ignorance resistance : F)
    (first : mitigatesByIgnorance ignorance)
    (second : aggravatesByResistance resistance)
    (distinctFeatures : ignorance ≠ resistance) :
    ∃ x y, x ≠ y ∧ mitigatesByIgnorance x ∧ aggravatesByResistance y := ⟨ignorance, resistance, distinctFeatures, first, second⟩

/-- II-II.10.3, ad 3. The reply distinguishes ranking kinds of wrong from comparing two instances of the same kind with differing knowledge and commitments. -/
theorem a_comparison_within_one_kind_can_depend_on_knowledge_and_prior_commitment
    {A K : Type}
    (kind : A → K)
    (greaterLiability : A → A → Prop)
    (first second : A)
    (sameDeedKind : kind first = kind second)
    (informedAgent : greaterLiability first second)
    (asymmetry : ∀ a b, greaterLiability a b → ¬ greaterLiability b a) :
    kind first = kind second ∧ ¬ greaterLiability second first := ⟨sameDeedKind, asymmetry first second informedAgent⟩

/-- II-II.10.4, arg. 1. The objection reads the gloss on Romans 14 extensionally as including the whole life and every constituent action. -/
theorem a_universal_reading_of_the_gloss_on_romans_would_classify_every_deed_of_a_person_without_faith_as_sin
    {A : Type}
    (partOfLife sinful : A → Prop)
    (deed : A)
    (belongsToLife : partOfLife deed)
    (glossReading : ∀ a, partOfLife a → sinful a) :
    sinful deed := glossReading deed belongsToLife

/-- II-II.10.4, arg. 2. The objection treats faith’s direction of intention as indispensable for every right end. -/
theorem requiring_faith_for_every_right_intention_would_exclude_every_naturally_good_action_without_it
    {A : Type}
    (goodAct rightIntention directedByFaith : A → Prop)
    (deed : A)
    (lacksDirectionByFaith : ¬ directedByFaith deed)
    (rightEnd : ∀ a, goodAct a → rightIntention a)
    (exclusiveDirection : ∀ a, rightIntention a → directedByFaith a) :
    ¬ goodAct deed := fun h => lacksDirectionByFaith (exclusiveDirection deed (rightEnd deed h))

/-- II-II.10.4, arg. 3. The objection extends the priority of faith in the order of virtues to every naturally good deed. -/
theorem universal_dependence_of_every_good_work_on_an_act_of_faith_would_make_absence_of_faith_universally_disabling
    {P A : Type}
    (faith : P → Prop)
    (performsGood : P → A → Prop)
    (person : P)
    (lacks : ¬ faith person)
    (universalDependence : ∀ p a, performsGood p a → faith p) :
    ∀ a, ¬ performsGood person a := fun a h => lacks (universalDependence person a h)

/-- II-II.10.4, s. c.. The counterargument assumes Cornelius’s unbelief and cites acceptance of his alms; the third reply qualifies the assumption by attributing implicit faith to him. -/
theorem the_alms_of_cornelius_are_presented_as_a_witness_against_the_universal_claim
    {P A : Type}
    (lacksFaith : P → Prop)
    (does : P → A → Prop)
    (accepted sinful : A → Prop)
    (cornelius : P)
    (alms : A)
    (counterargumentsSupposition : lacksFaith cornelius)
    (actOfAlms : does cornelius alms)
    (actsWitness : accepted alms)
    (acceptance : ∀ a, accepted a → ¬ sinful a) :
    ¬ (∀ p a, lacksFaith p → does p a → sinful a) := fun h => acceptance alms actsWitness (h cornelius alms counterargumentsSupposition actOfAlms)

/-- II-II.10.4, ad 1. Aquinas offers two readings of the gloss. This concrete two-act case distinguishes a life containing sin from one in which each action is sinful. -/
theorem a_life_containing_a_fault_need_not_consist_wholly_of_faults :
    ∃ sinful : Bool → Bool, (∃ a, sinful a = true) ∧ (∃ a, sinful a = false) :=
  ⟨id, ⟨true, rfl⟩, ⟨false, rfl⟩⟩

/-- II-II.10.4, ad 2. The reply distinguishes a natural end accessible to practical reason from the supernatural end directed by faith. -/
theorem natural_reason_can_direct_an_intention_toward_a_proportionate_good
    {A E : Type}
    (directedTo : A → E → Prop)
    (naturallyGood ultimateSupernatural : E → Prop)
    (deed : A)
    (endPursued : E)
    (direction : directedTo deed endPursued)
    (connatural : naturallyGood endPursued)
    (distinction : ¬ ultimateSupernatural endPursued) :
    ∃ e, directedTo deed e ∧ naturallyGood e ∧ ¬ ultimateSupernatural e := ⟨endPursued, direction, connatural, distinction⟩

/-- II-II.10.4, ad 3. Aquinas distinguishes Cornelius’s implicit faith from his later instruction, alongside the broader argument that natural reason can survive unbelief. -/
theorem a_person_can_have_implicit_faith_before_receiving_explicit_instruction_from_peter
    {P : Type}
    (implicitFaith heardFullGospel : P → Prop)
    (cornelius : P)
    (earlierFaith : implicitFaith cornelius)
    (beforePeter : ¬ heardFullGospel cornelius) :
    ¬ (∀ p, implicitFaith p → heardFullGospel p) := fun h => beforePeter (h cornelius earlierFaith)

end Aquinas.AbsenceAndDissentDisputed
