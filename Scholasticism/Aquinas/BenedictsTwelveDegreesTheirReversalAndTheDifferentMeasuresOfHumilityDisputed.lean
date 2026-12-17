import Scholasticism.Aquinas.TheComparisonOfMixedDispositionsAndTwoFoundationsDisputed

namespace Aquinas.BenedictsTwelveDegreesTheirReversalAndTheDifferentMeasuresOfHumilityDisputed

inductive Degree
  | remembranceOfGod | settingAsideOwnWill | obedience | patience
  | confession | lowEstimateOfOwnWork | esteemOfOthers | commonRule
  | waitingToSpeak | restrainedLaughter | measuredSpeech | bearing
  deriving DecidableEq

def benedict : List Degree :=
  [.remembranceOfGod, .settingAsideOwnWill, .obedience, .patience, .confession,
   .lowEstimateOfOwnWork, .esteemOfOthers, .commonRule, .waitingToSpeak,
   .restrainedLaughter, .measuredSpeech, .bearing]

def aquinas : List Degree :=
  [.bearing, .measuredSpeech, .restrainedLaughter, .waitingToSpeak, .commonRule,
   .esteemOfOthers, .lowEstimateOfOwnWork, .confession, .patience, .obedience,
   .settingAsideOwnWill, .remembranceOfGod]

theorem the_twelve_named_degrees_in_aquinass_objection_reverse_benedicts_order_without_adding_or_losing_a_degree :
    aquinas = benedict.reverse ∧ aquinas.length = 12 ∧
    (∀ d : Degree, d ∈ aquinas) := by
  refine ⟨by decide, by decide, ?_⟩
  intro d
  cases d <;> decide

/-- II-II.161.6, arg. 2. The objection reasons from an inward cause to the required order of practice. A causal priority and an opposite priority in training can coexist. A single temporal ordering cannot represent both without qualification. -/
theorem the_priority_of_an_interior_disposition_as_a_cause_does_not_force_its_sign_to_be_exercised_last_in_training
    {S : Type}
    (priorityInManifestation priorityInPractice : S → S → Prop)
    (interior exterior : S)
    (cause : priorityInManifestation interior exterior)
    (training : priorityInPractice exterior interior)
    (asymmetric : ∀ a b, priorityInPractice a b → ¬ priorityInPractice b a) :
    ¬ (∀ a b, priorityInManifestation a b → priorityInPractice a b) := fun h => asymmetric exterior interior training (h interior exterior cause)

/-- II-II.161.6, arg. 3. The objection invokes a sevenfold ordering attributed to Anselm. An ordering confined to one family of responses cannot exclude a larger catalogue that also includes different material. On Aquinas’s reading those seven fall under two entries of the twelve. -/
theorem a_sevenfold_scheme_of_responses_to_low_estimation_need_not_exhaust_a_twelvefold_scheme_including_other_practices
    {S T : Type}
    (inSeven : S → Prop)
    (belongs : S → T)
    (sixth seventh root : T)
    (scope : ∀ s, inSeven s → belongs s = sixth ∨ belongs s = seventh)
    (other : root ≠ sixth ∧ root ≠ seventh) :
    ¬ (∃ s, inSeven s ∧ belongs s = root) := fun ⟨s,h,eq⟩ => (scope s h).elim (fun a => other.1 (eq.symm.trans a)) (fun a => other.2 (eq.symm.trans a))

/-- II-II.161.6, arg. 4. The objection counts three degrees by comparing a neighbor above, equal or below one’s own standing. For numerical ranks these relations are exhaustive. Their exhaustiveness ranks the recipient and does not by itself count kinds of inward or outward practice. -/
theorem the_gloss_on_matthew_three_uses_status_of_the_other_person_as_its_threefold_measure
    (self other : Nat) :
    self < other ∨ self = other ∨ other < self := Nat.lt_trichotomy self other

theorem the_absence_of_a_bound_on_personal_measures_does_not_preclude_a_finite_list_of_kinds_of_exercise : aquinas.length = 12 ∧
    (∀ measure : Nat, ∃ greater : Nat, measure < greater) :=
  ⟨by decide,fun n => ⟨n+1,Nat.lt_succ_self n⟩⟩

/-- II-II.161.6, ad 1. The reply asks readers to compare their known limitations with gifts another might possess. Second Corinthians distinguishes unaided self-sufficiency from sufficiency received from God. In ordinary comparison there is no requirement to deny a real gift in oneself. -/
theorem acknowledging_a_hidden_gift_in_another_is_compatible_with_acknowledging_received_sufficiency_in_oneself
    {P G : Type}
    (hasGift : P → G → Prop)
    (self other : P)
    (first second : G)
    (hidden : hasGift other first ∧ ¬ hasGift self first)
    (received : hasGift self second) :
    ∃ g, hasGift other g ∧ ¬ hasGift self g ∧ (∃ h, hasGift self h) := Aquinas.HumilityAndAspiration.recognizing_a_neighbors_gift_does_not_require_denying_a_gift_in_oneself hasGift self other first second hidden received

/-- II-II.161.6, ad 2. Aquinas explains the sequence by distinguishing divine grace moving from within from the learner’s practice beginning with outward restraint. In a two-stage representation the two orders can point in opposite directions without either relation contradicting itself. -/
theorem the_principal_order_from_grace_and_the_order_of_practice_to_inward_reform_are_distinct_relations
    {S : Type}
    (graceOrder exerciseOrder : S → S → Prop)
    (inward outward : S)
    (gift : graceOrder inward outward)
    (practice : exerciseOrder outward inward)
    (asymmetric : ∀ a b, exerciseOrder a b → ¬ exerciseOrder b a) :
    graceOrder inward outward ∧ ¬ exerciseOrder inward outward := ⟨gift,asymmetric outward inward practice⟩

inductive AnselmianAspect
  | inwardEstimate | manifestation | dispositionOfWill
  deriving DecidableEq

def anselmianGrouping : List AnselmianAspect :=
  [.inwardEstimate, .inwardEstimate, .manifestation, .manifestation,
   .dispositionOfWill, .dispositionOfWill, .dispositionOfWill]

theorem the_seven_responses_in_the_anselmian_list_can_be_grouped_by_cognition_manifestation_and_will :
    (anselmianGrouping.filter (· == .inwardEstimate)).length = 2 ∧
    (anselmianGrouping.filter (· == .manifestation)).length = 2 ∧
    (anselmianGrouping.filter (· == .dispositionOfWill)).length = 3 := by decide

/-- II-II.161.6, ad 4. Aquinas distinguishes the three possible ranks of another person from the nature of humility’s acts. Two different practices toward people of the same rank show why one index cannot determine the other. -/
theorem different_practices_of_humility_can_be_addressed_to_people_of_identical_rank
    {A R K : Type}
    (rank : A → R)
    (kind : A → K)
    (first second : A)
    (persons : rank first = rank second)
    (practices : kind first ≠ kind second) :
    ¬ (∀ a b, rank a = rank b → kind a = kind b) := fun h => practices (h first second persons)

/-- II-II.161.6, ad 5. The final reply distinguishes differences of human condition from the nature of the exercise being classified. Distinct personal measures can occur under the same description of what the person is doing. -/
theorem the_measure_required_in_personal_circumstances_can_vary_even_within_one_kind_of_practice
    {A K M : Type}
    (kind : A → K)
    (measure : A → M)
    (first second : A)
    (exercise : kind first = kind second)
    (circumstances : measure first ≠ measure second) :
    ¬ (∀ a b, kind a = kind b → measure a = measure b) := fun h => circumstances (h first second exercise)

end Aquinas.BenedictsTwelveDegreesTheirReversalAndTheDifferentMeasuresOfHumilityDisputed
