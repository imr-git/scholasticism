import Scholasticism.Aquinas.TheProfessionOfAbrahamAndTheInterpretationOfItsSign

namespace Aquinas.TeachingBeforeProfessionAndTheMeaningOfPreparation

/-- III.71.1, arg. 1. The first objection invokes the priority of a living subject to instruction. Concluding that instruction must follow baptism assumes the kind of life necessary to be taught already requires baptism. -/
theorem the_argument_from_life_before_learning_identifies_natural_life_with_the_life_given_in_baptism
    {T : Type}
    (beforehand : T)
    (canLearn living baptized : T → Prop)
    (timing : ¬ baptized beforehand)
    (needsLife : ∀ t, canLearn t → living t)
    (identification : ∀ t, living t → baptized t) :
    ¬ canLearn beforehand := fun h => timing (identification _ (needsLife _ h))

/-- III.71.1, ad 1. The reply assigns the capacity for instruction to rational nature. A candidate who can be taught before the new life begins refutes the proposed priority of regeneration to all instruction. -/
theorem a_person_can_be_naturally_alive_and_teachable_before_receiving_spiritual_regeneration
    {P : Type}
    (adult : P)
    (rational capable regenerated : P → Prop)
    (nature : rational adult)
    (capacity : ∀ p, rational p → capable p)
    (history : ¬ regenerated adult) :
    capable adult ∧ ¬ (∀ p, capable p → regenerated p) := ⟨capacity _ nature,fun h => history (h _ (capacity _ nature))⟩

/-- III.71.1, arg. 2. The objection notes that baptism is given even to children unable to grasp instruction. It assumes the recipient must understand the lesson personally in every case. -/
theorem the_infants_inability_to_learn_personally_excludes_catechesis_only_if_every_presentation_requires_personal_instruction
    {P : Type}
    (child : P)
    (understands presented : P → Prop)
    (age : ¬ understands child)
    (literal : ∀ p, presented p → understands p) :
    ¬ presented child := fun h => age (literal _ h)

/-- III.71.1, ad 2. Aquinas extends the figure from III.69.6: representing adults can hear instruction as they bring the child and profess the Church’s faith. The earlier result supplies the relevant instance of an attribution that does not presuppose the child’s own informed act. -/
theorem the_churchs_representative_profession_for_an_infant_allows_the_corresponding_instruction_to_be_heard_by_others
    {P : Type}
    (child : P)
    (sign calledFaithful personalAct : P → Prop)
    (reception : sign child)
    (age : ¬ personalAct child)
    (designation : ∀ p, sign p → calledFaithful p) :
    calledFaithful child ∧ ¬ (∀ p, calledFaithful p → personalAct p) := Aquinas.ThePositiveGiftsOfBaptismAndTheirPossessionInInfancy.the_churchs_profession_can_ground_the_childs_sacramental_designation_while_the_child_is_unable_to_profess child sign calledFaithful personalAct reception age designation

/-- III.71.1, arg. 3. The objector appeals to a child’s future free response and the inability to guarantee it. That objection defeats a warranted prediction when knowledge is required. The sponsor’s statement has another tense and function in the reply. -/
theorem lack_of_knowledge_of_future_faith_blocks_a_prediction_but_reaches_a_profession_only_if_it_is_such_a_prediction
    {P : Type}
    (child : P)
    (knownFuture warrantedPrediction profession : P → Prop)
    (futureOpen : ¬ knownFuture child)
    (warrant : ∀ p, warrantedPrediction p → knownFuture p)
    (reading : ∀ p, profession p → warrantedPrediction p) :
    ¬ warrantedPrediction child ∧ ¬ profession child := ⟨fun h => futureOpen (warrant _ h),fun h => futureOpen (warrant _ (reading _ h))⟩

/-- III.71.1, ad 3. Aquinas distinguishes the speaker’s present profession for the child from a future-tense prediction. He says the sponsor undertakes to work for the child’s faith. A diligent sponsor may have fulfilled that duty even if the grown child breaches the pledge, as III.67.8 already showed. -/
theorem the_sponsors_profession_and_undertaking_of_care_can_be_true_without_a_guarantee_of_adult_assent
    {P : Type}
    (child sponsor : P)
    (answers cares diligent owes breaches answerable : P → Prop)
    (sponsorship : answers sponsor)
    (duty : ∀ p, answers p → cares p)
    (effort : diligent sponsor)
    (limit : ∀ p, answers p → diligent p → ¬ answerable p)
    (maturity : owes child)
    (later : breaches child)
    (responsibility : ∀ p, owes p → breaches p → answerable p) :
    (cares sponsor ∧ ¬ answerable sponsor) ∧ answerable child ∧ sponsor ≠ child ∧ ¬ (∀ p, cares p → answerable p) := Aquinas.TheActOfTheMinisterAndTheCareOfTheSponsor.the_sponsors_suretyship_entails_a_real_obligation_of_care_without_making_the_diligent_sponsor_liable_for_every_later_breach child sponsor answers cares diligent owes breaches answerable sponsorship duty effort limit maturity later responsibility

/-- III.71.1, s. c.. Rabanus puts instruction before reception. Lombard IV.6 c.7 links knowing the rudiments to knowing to whom the new believer becomes a debtor; his exception also identifies the scope of the ordinary order. Aquinas invokes Romans 10 and Matthew 28 for the relation between hearing and profession. -/
theorem rabanuss_precedence_of_instruction_allows_the_adult_to_know_the_obligation_assumed_while_leaving_necessity_cases_open
    {C : Type}
    (ordinary urgent : C)
    (taught understands valid : C → Prop)
    (instruction : taught ordinary)
    (benefit : ∀ c, taught c → understands c)
    (exceptionGiven : valid urgent)
    (omission : ¬ taught urgent) :
    (taught ordinary ∧ understands ordinary) ∧ (valid urgent ∧ ¬ taught urgent) ∧ ¬ (∀ c, valid c → taught c) := Lombard.prebaptismal_instruction_can_make_the_professed_obligation_known_without_being_a_condition_of_every_valid_baptism ordinary urgent taught understands valid instruction benefit exceptionGiven omission

/-- III.71.2, arg. 1. The objection limits baptismal exorcism to a particular class of bodily affliction. One candidate outside that class refutes a universal application on the proposed limit. These predicates encode the author’s historical theological categories. -/
theorem a_rule_limited_to_those_experiencing_bodily_affliction_would_fail_to_cover_every_candidate
    {P : Type}
    (candidate : P)
    (bodilyAfflicted candidateForRite : P → Prop)
    (countercase : ¬ bodilyAfflicted candidate)
    (restriction : ∀ p, candidateForRite p → bodilyAfflicted p) :
    ¬ candidateForRite candidate := fun h => countercase (restriction _ h)

/-- III.71.2, ad 1. Aquinas distinguishes bodily disturbance in some from what he takes to be the universal original condition. A person satisfying the latter without the former defeats identification of the two domains. The argument formalizes his doctrinal distinction. -/
theorem a_common_spiritual_condition_need_not_be_manifest_in_a_bodily_affliction_in_every_candidate
    {P : Type}
    (candidate : P)
    (inherited bodily : P → Prop)
    (condition : inherited candidate)
    (absence : ¬ bodily candidate) :
    inherited candidate ∧ ¬ (∀ p, inherited p → bodily p) := ⟨condition,fun h => absence (h _ condition)⟩

/-- III.71.2, arg. 2. The objector invokes John 8 on enslavement to sin. If relief from every obstacle depended upon remission and remission had yet to occur, no preparatory removal could occur first. -/
theorem the_priority_objection_takes_removal_of_the_obstacle_to_require_prior_remission_of_sin
    {T : Type}
    (before : T)
    (removed pardoned : T → Prop)
    (prior : ¬ pardoned before)
    (requirement : ∀ t, removed t → pardoned t) :
    ¬ removed before := fun h => prior (requirement _ h)

/-- III.71.2, ad 2. Aquinas distinguishes the purpose of preparation from that of the baptismal washing. The favorable change which makes a person ready can be present before guilt is remitted. Each assertion is indexed to the relevant end. -/
theorem removing_an_obstacle_to_receiving_the_rite_and_removing_a_bar_to_glory_have_distinct_objects
    {T : Type}
    (before after : T)
    (ready debt : T → Prop)
    (preparation : ready before ∧ debt before)
    (baptism : ¬ debt after) :
    (ready before ∧ debt before) ∧ before ≠ after ∧ ¬ (∀ t, ready t → ¬ debt t) := ⟨preparation,fun eqn => baptism (eqn ▸ preparation.2),fun h => h _ preparation.1 preparation.2⟩

/-- III.71.2, arg. 3. The objection treats the assigned purpose of holy water as leaving no distinctive preparatory office. That inference requires every preparatory function to be discharged by the first provision. -/
theorem one_practice_directed_against_an_adverse_power_excludes_another_only_on_an_exhaustive_account_of_its_office
    {R : Type}
    (first other : R)
    (meetsAll distinctOffice : R → Prop)
    (complete : meetsAll first)
    (excludes : ∀ r, meetsAll r → ¬ distinctOffice other) :
    ¬ distinctOffice other := excludes _ complete

/-- III.71.2, ad 3. Aquinas offers two readings. One distinguishes inward and outward assaults. The second compares a later remedy with penance after unrepeatable baptism. The model isolates the second reading by distinguishing provisions available on different occasions. -/
theorem once_only_preparation_and_a_later_repeatable_remedy_can_serve_distinct_occasions
    {R : Type}
    (baptismal later : R)
    (repeatable : R → Prop)
    (once : ¬ repeatable baptismal)
    (further : repeatable later) :
    baptismal ≠ later := fun eqn => once (eqn ▸ further)

/-- III.71.2, s. c.. The text attributed to Celestine describes prior ritual preparation for both groups. Lombard’s Augustinian reading distinguishes the child as beneficiary from the hostile power said to be addressed. The attribution does not classify the child’s created nature as evil. -/
theorem the_preparation_named_in_the_canonical_witness_is_assigned_to_the_benefit_of_both_children_and_older_candidates
    {P R : Type}
    (child adversary : P)
    (rite : R)
    (benefits targets : R → P → Prop)
    (createdGood : P → Prop)
    (creation : createdGood child)
    (recipient : benefits rite child)
    (enemy : targets rite adversary)
    (distinction : ¬ targets rite child) :
    (createdGood child ∧ benefits rite child ∧ ¬ targets rite child) ∧ (targets rite adversary ∧ child ≠ adversary) ∧ ¬ (∀ p, benefits rite p → targets rite p) := Lombard.the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed child adversary rite benefits targets createdGood creation recipient enemy distinction

end Aquinas.TeachingBeforeProfessionAndTheMeaningOfPreparation
