import Scholasticism.Aquinas.ConsentToInjusticeAndTheRelativeGravityOfAngerDisputed

namespace Aquinas.TheDurationOfAngerAndItsTwoKindsOfCausalPriorityDisputed

/-- II-II.158.5, arg. 1. The objector treats duration as one circumstance among many. The article compares a quick flare with resentment that persists without quick onset. These furnish witnesses for separating propensity from endurance of the condition. -/
theorem a_difference_in_time_does_not_by_itself_explain_the_species_of_angry_disposition
    {A : Type}
    (quick lasting : A → Prop)
    (flare grudge : A)
    (first : quick flare ∧ ¬ lasting flare)
    (second : ¬ quick grudge ∧ lasting grudge) :
    (∃ a, quick a ∧ ¬ lasting a) ∧ (∃ a, ¬ quick a ∧ lasting a) := Aquinas.AngerAndItsMeasure.quick_onset_and_long_retention_can_distinguish_cases_of_anger quick lasting flare grudge first second

/-- II-II.158.5, arg. 2. The objection identifies bitterness and obstinacy because both last. Distinct sustaining causes can have the same measured duration, so duration alone need not recover the cause. -/
theorem duration_alone_cannot_distinguish_retained_sorrow_from_unyielding_insistence_on_redress
    {P T C : Type}
    (duration : P → T)
    (causeOf : P → C)
    (bitter obstinate : P)
    (time : duration bitter = duration obstinate)
    (origin : causeOf bitter ≠ causeOf obstinate) :
    ¬ (∀ a b, duration a = duration b → causeOf a = causeOf b) := fun h => origin (h bitter obstinate time)

/-- II-II.158.5, arg. 3. The objector compares Matthew’s stages of expression with Aristotle’s classification. Two episodes could reach the same outward stage by different dispositional routes. That is enough to distinguish the two questions. -/
theorem classifying_two_episodes_by_their_stage_need_not_classify_them_by_the_disposition_that_explains_their_persistence
    {A S D : Type}
    (stage : A → S)
    (disposition : A → D)
    (flare grudge : A)
    (expression : stage flare = stage grudge)
    (origin : disposition flare ≠ disposition grudge) :
    ¬ (∀ a b, stage a = stage b → disposition a = disposition b) := fun h => origin (h flare grudge expression)

inductive AristotelianDisposition
  | quick | bitter | obstinate

inductive TransmittedDescription
  | gall | settled | rancor

def counterpart : AristotelianDisposition → TransmittedDescription
  | .quick => .gall
  | .bitter => .settled
  | .obstinate => .rancor

def recoverDisposition : TransmittedDescription → AristotelianDisposition
  | .gall => .quick
  | .settled => .bitter
  | .rancor => .obstinate

theorem the_three_labels_attributed_to_gregory_correspond_to_aristotles_three_descriptions_via_their_characteristic_features :
    (∀ a, recoverDisposition (counterpart a) = a) ∧
    (∀ d, counterpart (recoverDisposition d) = d) := by
  constructor
  · intro a
    cases a <;> rfl
  · intro d
    cases d <;> rfl

/-- II-II.158.5, ad 1. The reply identifies ease of arousal and firmness in anger as the principal features. The earlier treatise supplies a retained grievance whose persistence arises through memory without requiring quick arousal. -/
theorem a_disposition_to_retain_a_grievance_can_be_present_without_a_quick_onset
    {P : Type}
    (bitter remembers persists quick : P → Prop)
    (agent : P)
    (disposition : bitter agent)
    (memory : ∀ x, bitter x → remembers x)
    (retention : ∀ x, remembers x → persists x)
    (slow : ¬ quick agent) :
    persists agent ∧ ¬ quick agent := Aquinas.MoralAnger.lasting_anger_can_outlive_initial_arousal bitter remembers persists quick agent disposition memory retention slow

/-- II-II.158.5, ad 2. Aquinas assigns duration to remembered grief in one description and to a fixed wish for a particular outcome in the other. A case ceasing as grief fades and another continuing through that change separate the explanations. -/
theorem fading_sorrow_can_explain_the_end_of_one_grudge_even_when_another_depends_on_a_different_condition
    {A : Type}
    (griefFades angerPersists : A → Prop)
    (bitter obstinate : A)
    (first : griefFades bitter ∧ ¬ angerPersists bitter)
    (second : griefFades obstinate ∧ angerPersists obstinate) :
    bitter ≠ obstinate ∧ ¬ (∀ a, griefFades a → ¬ angerPersists a) := ⟨fun eq => first.2 (eq ▸ second.2),fun h => h obstinate second.1 second.2⟩

/-- II-II.158.5, ad 3. Aquinas distinguishes the inward conception, the expressive interjection and the insulting word that injures its addressee. Under his reading each further stage presupposes what preceded it. These are stages of a human act rather than three causes of anger. -/
theorem the_third_matthean_stage_of_anger_includes_the_inward_and_expressive_stages_in_aquinass_interpretation
    {A : Type}
    (inward expressive injuriousWord : A → Prop)
    (expression : ∀ a, expressive a → inward a)
    (insult : ∀ a, injuriousWord a → expressive a) :
    ∀ a, injuriousWord a → inward a ∧ expressive a := fun a h => ⟨expression a (insult a h),insult a h⟩

/-- II-II.158.6, arg. 1. The objection invokes the derivation of anger from sorrow. Its exclusion requires identifying the sorrow as the vice of acedia and taking derivation from it to rule out a distinct originating role. -/
theorem derivation_from_sorrow_would_preclude_capital_status_only_if_every_sorrow_were_the_vice_of_acedia_and_no_capital_vice_had_a_prior_cause
    {V : Type}
    (derivesFromAcedia canBeCapital : V → Prop)
    (anger : V)
    (origin : derivesFromAcedia anger)
    (disqualification : ∀ v, derivesFromAcedia v → ¬ canBeCapital v) :
    ¬ canBeCapital anger := disqualification anger origin

/-- II-II.158.6, arg. 2. The objection compares anger with a graver hatred. Aquinas separates gravity from the attractiveness of an end that can give rise to other faults. Their order may reverse. -/
theorem a_graver_fault_may_be_less_attractive_as_an_end_making_gravity_insufficient_for_ranking_capitality
    {V : Type}
    (graver moreAttractiveEnd : V → V → Prop)
    (hatred anger : V)
    (gravity : graver hatred anger)
    (attractiveness : moreAttractiveEnd anger hatred)
    (order : ∀ v w, moreAttractiveEnd v w → ¬ moreAttractiveEnd w v) :
    ¬ (∀ v w, graver v w → moreAttractiveEnd v w) := fun h => order anger hatred attractiveness (h hatred anger gravity)

/-- II-II.158.6, arg. 3. The objection appeals to a gloss on Proverbs that calls anger a door to every vice. If a lapse of restraint permits a fault that is not a direct offspring, the general description cannot simply be read as direct parenthood. -/
theorem a_gate_to_many_faults_need_not_directly_generate_each_of_the_faults_it_leaves_unchecked
    {V : Type}
    (removesBarrier directOffspring : V → Prop)
    (fault : V)
    (opportunity : removesBarrier fault)
    (otherSource : ¬ directOffspring fault) :
    ¬ (∀ v, removesBarrier v → directOffspring v) := fun h => otherSource (h fault opportunity)

/-- II-II.158.6, s. c.. The contrary cites Gregory’s list. The body offers two causal considerations behind the listing, namely the apparent justice of the end and the haste of the impulse. The selected result derives both explanatory features for one response. -/
theorem gregorys_capital_classification_has_two_distinct_explanations_in_the_article
    {A : Type}
    (apparent motivates hasty prompts : A → Prop)
    (anger : A)
    (endOfAct : apparent anger)
    (movement : hasty anger)
    (attraction : ∀ a, apparent a → motivates a)
    (haste : ∀ a, hasty a → prompts a) :
    motivates anger ∧ prompts anger := Aquinas.AngerAndItsMeasure.anger_can_origin_additional_faults_through_end_and_impulse apparent motivates hasty prompts anger endOfAct movement attraction haste

/-- II-II.158.6, ad 1. The reply distinguishes the passion regularly presupposed by anger from acedia. A person may grieve at a wrong yet have no sorrow about spiritual good, a condition Aquinas assigns to acedia. -/
theorem sorrow_at_a_perceived_injury_does_not_have_to_be_sorrow_at_spiritual_good
    {P : Type}
    (grievesAtInjury grievesAtSpiritualGood acedia : P → Prop)
    (person : P)
    (wrong : grievesAtInjury person)
    (lovedGood : ¬ grievesAtSpiritualGood person)
    (criterion : ∀ p, acedia p → grievesAtSpiritualGood p) :
    ∃ p, grievesAtInjury p ∧ ¬ acedia p := ⟨person,wrong,fun h => lovedGood (criterion person h)⟩

/-- II-II.158.6, ad 2. Aquinas explains his comparison by the guise under which the object is sought. Given his ranking of apparent goods and his account of how attractive ends generate further choices, a superior rank for causal attraction is compatible with an opposite rank for gravity. -/
theorem the_appearance_of_justice_can_make_an_end_more_attractive_than_evil_sought_simply
    {V : Type}
    (moreAttractive moreGenerative graver : V → V → Prop)
    (anger hatred : V)
    (appearance : moreAttractive anger hatred)
    (causal : ∀ x y, moreAttractive x y → moreGenerative x y)
    (gravity : graver hatred anger) :
    moreGenerative anger hatred ∧ graver hatred anger := ⟨causal anger hatred appearance,gravity⟩

/-- II-II.158.6, ad 3. The reply distinguishes an incidental cause, which takes away the restraint of judgment, from a direct origin of particular faults. A fault left unchecked despite an independent origin exhibits the difference. -/
theorem removing_a_rational_check_may_open_a_way_to_a_fault_that_anger_does_not_directly_originate
    {F : Type}
    (disturbedCheck unrestrained directChild : F → Prop)
    (otherFault : F)
    (judicialFailure : disturbedCheck otherFault)
    (mediation : ∀ f, disturbedCheck f → unrestrained f)
    (independent : ¬ directChild otherFault) :
    ∃ f, unrestrained f ∧ ¬ directChild f := ⟨otherFault,mediation otherFault judicialFailure,independent⟩

end Aquinas.TheDurationOfAngerAndItsTwoKindsOfCausalPriorityDisputed
