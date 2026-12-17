import Scholasticism.Aquinas.TheDurationOfAngerAndItsTwoKindsOfCausalPriorityDisputed

namespace Aquinas.TheDaughtersOfAngerAndTheOmissionOfADueResponseDisputed

/-- II-II.158.7, arg. 1. The objection opposes Isidore’s assignment to pride to Gregory’s assignment to anger. The earlier dispute over the sources of rancor exhibits the same required assumption that a kind of fault has exactly one source. -/
theorem isidores_classification_of_blasphemy_under_pride_excludes_an_origin_in_anger_only_given_exclusivity
    {V : Type}
    (produces : V → V → Prop)
    (pride anger blasphemy : V)
    (distinction : pride ≠ anger)
    (isidore : produces pride blasphemy)
    (exclusivity : ∀ x y z, produces x z → produces y z → x = y) :
    ¬ produces anger blasphemy := Aquinas.ConsentAndTheDaughtersOfAcediaDisputed.an_alternative_source_for_rancor_excludes_a_second_one_only_under_an_exclusivity_premise produces pride anger blasphemy distinction isidore exclusivity

/-- II-II.158.7, arg. 2. The objection assumes that every occasional causal predecessor counts as the special or primary source used by the catalogue. Occasional causation compatible with a different primary explanation defeats that assumption. -/
theorem augustines_warning_that_anger_can_grow_into_hatred_is_insufficient_to_classify_hatred_as_its_primary_offspring
    {V : Type}
    (sometimesFrom primarilyFrom : V → V → Prop)
    (hatred anger : V)
    (augustine : sometimesFrom hatred anger)
    (distinction : ¬ primarilyFrom hatred anger) :
    ¬ (∀ x y, sometimesFrom x y → primarilyFrom x y) := fun h => distinction (h hatred anger augustine)

/-- II-II.158.7, arg. 3. The objection reads the metaphor of an inflated mind as naming pride in its general role in Gregory’s account. The inference requires the identity that the reply disputes. -/
theorem identifying_the_swelling_of_the_mind_with_pride_would_transfer_the_objections_claim_that_pride_is_no_daughter
    {V : Type}
    (bornFromAnger : V → Prop)
    (swelling pride : V)
    (identity : swelling = pride)
    (independent : ¬ bornFromAnger pride) :
    ¬ bornFromAnger swelling := fun h => independent (identity ▸ h)

inductive Offspring
  | indignation | preoccupation | clamor | blasphemy | insult | quarrel
  deriving DecidableEq

inductive Seat
  | heart | mouth | deed
  deriving DecidableEq

def seat : Offspring → Seat
  | .indignation | .preoccupation => .heart
  | .clamor | .blasphemy | .insult => .mouth
  | .quarrel => .deed

def catalogue : List Offspring :=
  [.indignation, .preoccupation, .clamor, .blasphemy, .insult, .quarrel]

theorem gregorys_six_names_are_partitioned_by_the_seats_of_their_characteristic_effects :
    (∀ x : Offspring, x ∈ catalogue) ∧
    (catalogue.filter (fun x => seat x == .heart)).length = 2 ∧
    (catalogue.filter (fun x => seat x == .mouth)).length = 3 ∧
    (catalogue.filter (fun x => seat x == .deed)).length = 1 := by
  constructor
  · intro x
    cases x <;> decide
  · decide

/-- II-II.158.7, ad 1. Aquinas distinguishes considered refusal of reverence from an angry outburst. The two speech acts may share a classification as blasphemy although they have different explanatory origins. -/
theorem a_deliberate_speech_of_irreverence_and_an_angry_outburst_can_belong_to_the_same_verbal_kind_with_different_origins
    {A C : Type}
    (blasphemous : A → Prop)
    (origin : A → C)
    (considered burst : A)
    (pride anger : C)
    (acts : blasphemous considered ∧ blasphemous burst)
    (first : origin considered = pride)
    (second : origin burst = anger)
    (distinction : pride ≠ anger) :
    ∃ a b, blasphemous a ∧ blasphemous b ∧ origin a ≠ origin b := ⟨considered,burst,acts.1,acts.2,fun eq => distinction (first.symm.trans (eq.trans second))⟩

/-- II-II.158.7, ad 2. Although anger can grow into hatred, Aquinas identifies sorrow as a more direct antecedent. A case with sorrow and hatred but without an intervening episode of anger rules out a universal progression through anger. -/
theorem a_common_prior_sorrow_can_give_rise_to_hatred_without_anger_being_an_intermediate_stage_in_every_case
    {P : Type}
    (sorrow hatred priorAnger : P → Prop)
    (person : P)
    (grief : sorrow person)
    (aversion : hatred person)
    (route : ¬ priorAnger person) :
    ¬ (∀ p, sorrow p ∧ hatred p → priorAnger p) := fun h => route (h person ⟨grief,aversion⟩)

/-- II-II.158.7, ad 3. The reply interprets swelling in this context as a presumptuous resolve that belongs to boldness. A reference to a bold intention can differ from the disposition generally called pride. -/
theorem mental_swelling_in_the_catalogue_names_a_bold_intention_and_need_not_mean_pride
    {T : Type}
    (denotesBold denotesPride : T → Prop)
    (expression : T)
    (sense : denotesBold expression)
    (limit : ¬ denotesPride expression) :
    ¬ (∀ t, denotesBold t → denotesPride t) := fun h => limit (h expression sense)

/-- II-II.158.8, arg. 1. The objector infers moral adequacy from resemblance to divine tranquillity. The two similarities can come apart when reasoned justice calls for a response that is withheld. -/
theorem lack_of_sensible_anger_can_resemble_divine_tranquillity_without_resembling_divine_judgment_in_every_respect
    {A : Type}
    (resemblesTranquillity resemblesJudgment : A → Prop)
    (omission : A)
    (calm : resemblesTranquillity omission)
    (difference : ¬ resemblesJudgment omission) :
    ¬ (∀ a, resemblesTranquillity a → resemblesJudgment a) := fun h => difference (h omission calm)

/-- II-II.158.8, arg. 2. The objector appeals to Seneca’s De ira. A case in which feeling helps carry out a sound prior judgment defeats a universal negative about usefulness, without making every angry movement useful. -/
theorem senecas_argument_against_the_usefulness_of_anger_requires_absence_of_every_use_in_executing_a_reasoned_judgment
    {A : Type}
    (angry aidsRightExecution useful : A → Prop)
    (zeal : A)
    (feeling : angry zeal)
    (effect : aidsRightExecution zeal)
    (criterion : ∀ a, aidsRightExecution a → useful a) :
    ¬ (∀ a, angry a → ¬ useful a) := fun h => h zeal feeling (criterion zeal effect)

/-- II-II.158.8, arg. 3. The objection invokes Dionysius and assumes that an undisturbed judgment is sufficient. The earlier body treats an omitted due response as a defect. A case with correct discernment and such an omission separates judgment from performance. -/
theorem the_presence_of_an_unimpaired_judgment_does_not_settle_whether_the_will_acts_on_what_it_judges_due
    {A : Type}
    (knowsDuty due omits rightlyOrdered : A → Prop)
    (episode : A)
    (discernment : knowsDuty episode)
    (duty : due episode)
    (omission : omits episode)
    (ruleOfAction : ∀ a, due a → rightlyOrdered a → ¬ omits a) :
    knowsDuty episode ∧ ¬ rightlyOrdered episode := ⟨discernment,Aquinas.AngerAndItsMeasure.failure_to_will_a_due_correction_can_be_a_defect due omits rightlyOrdered episode duty omission ruleOfAction⟩

/-- II-II.158.8, s. c.. The contrary cites the Opus imperfectum on negligence and unreasonable patience. Aquinas construes the anger required here as a movement of the rational will. Given a duty and a refusal to respond, the omission is outside the right order. -/
theorem the_homily_on_matthew_rebukes_an_omission_when_a_reasoned_response_is_due
    {A : Type}
    (due omits rightlyOrdered : A → Prop)
    (omission : A)
    (duty : due omission)
    (refusal : omits omission)
    (criterion : ∀ a, due a → rightlyOrdered a → ¬ omits a) :
    ¬ rightlyOrdered omission := Aquinas.AngerAndItsMeasure.failure_to_will_a_due_correction_can_be_a_defect due omits rightlyOrdered omission duty refusal criterion

/-- II-II.158.8, ad 1. Aquinas grants similarity in freedom from passion and denies similarity in judgment where someone fails to do what is due. His argument distinguishes absence of the emotion from omission by the will. -/
theorem one_form_of_resemblance_to_god_does_not_compensate_for_omission_of_a_duty_of_judgment
    {A : Type}
    (passionless fulfillsJudgment resemblesInBoth : A → Prop)
    (omission : A)
    (tranquillity : passionless omission)
    (failure : ¬ fulfillsJudgment omission)
    (both : ∀ a, resemblesInBoth a → fulfillsJudgment a) :
    passionless omission ∧ ¬ resemblesInBoth omission := ⟨tranquillity,fun h => failure (both omission h)⟩

/-- II-II.158.8, ad 2. The reply says affect can aid prompt execution of what reason has determined. The earlier analysis shows how both will and sensitive appetite can participate in one order while remaining different capacities. -/
theorem a_sensitive_movement_governed_by_an_earlier_judgment_can_extend_the_rational_good_to_an_additional_capacity
    {P F : Type}
    (governed : P → F → Prop)
    (will appetite : F)
    (person : P)
    (difference : will ≠ appetite)
    (rational : governed person will)
    (sensitive : governed person appetite) :
    ∃ f g, f ≠ g ∧ governed person f ∧ governed person g := Aquinas.MoralMeasuredPassion.regulated_affection_extends_rational_good governed will appetite person difference rational sensitive

/-- II-II.158.8, ad 3. The reply infers from an absent effect to an absent cause in an ordered agent. The article’s earlier qualification says the lower appetite follows unless something resists. The contrapositive therefore requires ruling out a barrier before inferring the absence of the judgment. -/
theorem inferring_a_missing_rational_cause_from_an_absent_passion_requires_the_condition_that_nothing_blocked_its_effect
    {P : Type}
    (activeJudgment barrier orderedFeeling : P → Prop)
    (person : P)
    (follows : ∀ p, activeJudgment p → ¬ barrier p → orderedFeeling p)
    (noObstacle : ¬ barrier person)
    (absence : ¬ orderedFeeling person) :
    ¬ activeJudgment person := fun h => absence (follows person h noObstacle)

end Aquinas.TheDaughtersOfAngerAndTheOmissionOfADueResponseDisputed
