import Scholasticism.Aquinas.PresentParticipationAndPermanence

namespace Aquinas.NaturalPowerAndReceivedGlory

/-- I-II.5.5 arg. 1 and ad 1. Nature supplies a means of turning to a
    helper. This gives a route to the end without a self-sufficient power. -/
theorem being_able_to_turn_to_a_helper_can_supply_a_route_to_an_end_beyond_ones_own_power
    {P G : Type} (person helper : P) (endGood : G) (mayTurn : P → P → Prop)
    (canGive : P → P → G → Prop) (attainsAlone : P → G → Prop)
    (choice : mayTurn person helper) (gift : canGive helper person endGood)
    (limit : ¬ attainsAlone person endGood) :
    (∃ h, mayTurn person h ∧ canGive h person endGood) ∧
      ¬ (∀ x g, (∃ h, mayTurn x h ∧ canGive h x g) → attainsAlone x g) :=
  ⟨⟨helper, choice, gift⟩, fun all => limit (all person endGood ⟨helper, choice, gift⟩)⟩

/-- I-II.5.5 arg. 2 and ad 2. Aquinas compares two patients by the
    best health open to each, while keeping separate the need for aid. -/
theorem assisted_access_to_a_higher_good_can_exceed_the_best_independent_attainment
    {P : Type} (a b : P) (alone assisted : P → Nat → Prop) (higher lower : Nat)
    (aid : assisted a higher) (needed : ¬ alone a higher) (independent : alone b lower)
    (bound : ∀ n, alone b n ∨ assisted b n → n ≤ lower) (better : lower < higher) :
    (∃ n, assisted a n ∧ ¬ alone a n ∧ ¬ (alone b n ∨ assisted b n)) ∧ alone b lower :=
  ⟨⟨higher, aid, needed, fun extra => Nat.not_le_of_lt better (bound higher extra)⟩, independent⟩

/-- I-II.5.5 arg. 3 and ad 3. One cause can prepare for an operation
    of a different species without being able to complete that operation. -/
theorem the_rule_for_degrees_within_one_species_does_not_transfer_across_species :
    ∃ (species : Bool → Bool) (causes : Bool → Prop),
      (∀ x y, species x = species y → causes x → causes y) ∧
      causes false ∧ ¬ causes true ∧ species false ≠ species true := by
  exact ⟨id, fun b => b = false, fun x y (h : x = y) (hx : x = false) => h.symm.trans hx, rfl, by decide, by decide⟩

/-- I-II.5.5 s.c. The prepared end in 1 Corinthians 2 exceeds the
    reach assigned to unaided acts of intellect and will. -/
theorem pauls_prepared_good_exceeds_the_two_natural_principles_of_deliberate_action
    {P G : Type} (p : P) (g : G) (intellectual volitional produces : P → G → Prop)
    (limit : ∀ x y, produces x y → intellectual x y ∨ volitional x y)
    (unseen : ¬ intellectual p g) (unconceived : ¬ volitional p g) :
    ¬ produces p g ∧ ¬ (∀ y, produces p y) := by
  have beyond := fun h => (limit p g h).elim unseen unconceived
  exact ⟨beyond, fun all => beyond (all g)⟩

/-- I-II.5.5 co. A natural exercise of acquired virtue supplies
    one kind of happiness while the mode of created cognition excludes the other. -/
theorem natural_exercise_of_virtue_can_yield_imperfect_happiness_while_vision_exceeds_it
    {P : Type} (p : P) (created exercises imperfect final sight withinMode : P → Prop)
    (creature : created p) (act : exercises p) (virtue : ∀ x, exercises x → imperfect x)
    (measure : ∀ x, created x → sight x → withinMode x)
    (excess : ∀ x, created x → ¬ withinMode x) (vision : ∀ x, final x → sight x) :
    imperfect p ∧ ¬ final p ∧ ¬ (∀ x, imperfect x → final x) := by
  have limit := Aquinas.MoralAcquisition.nature_cannot_attain_vision created final sight withinMode
    p creature measure excess vision
  exact ⟨virtue p act, limit, fun all => limit (all p (virtue p act))⟩

/-- I-II.5.6 arg. 1 and ad 1. The one who disposes a recipient can
    order work toward an end that only a different agent can confer. -/
theorem preparation_ordered_to_a_final_gift_does_not_make_the_preparer_its_immediate_giver
    {A G : Type} (angel first : A) (endGood : G) (prepares confers : A → G → Prop)
    (belongsTo : A → A → Prop) (aid : prepares angel endGood) (order : belongsTo angel first)
    (different : angel ≠ first) (finalCause : ∀ a, confers a endGood → a = first) :
    belongsTo angel first ∧ prepares angel endGood ∧ ¬ confers angel endGood ∧
      ¬ (∀ a, prepares a endGood → confers a endGood) := by
  have limit := fun h => different (finalCause angel h)
  exact ⟨order, aid, limit, fun all => limit (all angel aid)⟩

/-- I-II.5.6 arg. 2 and ad 2. A received likeness can be present
    without the power to impart its form, as with color received in sight. -/
theorem having_a_form_by_participation_is_insufficient_for_communicating_it
    {A F : Type} (a : A) (f : F) (possesses merelyReceived productive communicates : A → F → Prop)
    (hasForm : possesses a f) (received : merelyReceived a f)
    (limited : ∀ x g, merelyReceived x g → ¬ productive x g)
    (giving : ∀ x g, communicates x g → productive x g) :
    possesses a f ∧ ¬ communicates a f ∧ ¬ (∀ x g, possesses x g → communicates x g) := by
  have blocked := fun h => limited a f received (giving a f h)
  exact ⟨hasForm, blocked, fun all => blocked (all a f hasForm)⟩

/-- I-II.5.6 s.c. and co. The psalm names God as giver. Uniqueness
    additionally uses the bound on all creaturely powers. -/
theorem the_psalms_named_giver_is_unique_given_the_limit_of_created_power {A G : Type}
    (god : A) (glory : G) (creature : A → Prop) (natural : G → Prop) (gives : A → G → Prop)
    (psalm : gives god glory) (agents : ∀ a, a = god ∨ creature a)
    (bounded : ∀ a g, creature a → gives a g → natural g) (beyond : ¬ natural glory) :
    gives god glory ∧ ∀ a, gives a glory ↔ a = god := by
  refine ⟨psalm, fun a => ⟨?_, fun h => h ▸ psalm⟩⟩
  exact Aquinas.MoralAcquisition.only_god_confers_perfect_happiness creature natural gives a god glory
    (agents a) bounded beyond

/-- I-II.5.6 arg. 3 and ad 3. Angelic illumination concerning a divine
    work supplies no counterexample to immediate divine illumination for vision. -/
theorem teaching_the_reason_for_a_divine_work_and_giving_vision_have_distinct_objects
    {A O : Type} (angel god pupil : A) (work essence : O) (lights : A → A → O → Prop)
    (teaches : lights angel pupil work) (direct : lights god pupil essence)
    (onlyGod : ∀ a p, lights a p essence → a = god) (distinct : angel ≠ god) :
    work ≠ essence ∧ lights angel pupil work ∧ lights god pupil essence ∧ ¬ lights angel pupil essence := by
  have blocked := fun h => distinct (onlyGod angel pupil h)
  exact ⟨fun e => blocked (e ▸ teaches), teaches, direct, blocked⟩

/-- I-II.5.6 ad 2. If every stage of received illumination (or heating)
    could give rise to a further stage, chains of any finite length would
    be possible. At a finite bound the universal extension premise fails. -/
theorem a_finite_limit_on_transmission_excludes_universal_renewal_of_the_received_form
    (chainPossible : Nat → Prop) (initial : chainPossible 0) (bound : Nat)
    (limit : ¬ chainPossible (bound + 1)) :
    ¬ (∀ n, chainPossible n → chainPossible (n + 1)) := by
  intro extend
  have every : ∀ n, chainPossible n := fun n => Nat.rec initial (fun k h => extend k h) n
  exact limit (every (bound + 1))

end Aquinas.NaturalPowerAndReceivedGlory
