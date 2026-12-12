import Scholasticism.Aquinas.TheFruitOfAFieldAndTheTasteOfMedicine
import Scholasticism.Aquinas.OmissionVoluntaryControlAndTheTwoRulesOfAction

namespace Aquinas.TheKnownFruitTheMissedOfficeAndTheFreedomToAbstain

/-- I-II.71.1 s.c. and ad 3. The Gospel sign requires an observed act. It leaves open the persistence of a disposition while a person is at rest. -/
theorem the_tree_can_be_known_from_fruit_without_a_continuous_display_of_its_disposition
    {P A : Type} (sound : P → Prop) (good : A → Prop) (doesNow : P → A → Prop)
    (active resting : P) (deed : A) (observation : doesNow active deed ∧ good deed)
    (sign : ∀ p a, ¬ sound p → doesNow p a → ¬ good a)
    (vice : ¬ sound resting) (inactive : ∀ a, ¬ doesNow resting a) :
    sound active ∧ (¬ sound resting ∧ ¬ ∃ a, doesNow resting a) ∧
    ¬ (∀ p, ¬ sound p → ∃ a, doesNow p a) := by
  have h := TheFruitOfAFieldAndTheTasteOfMedicine.judging_the_tree_from_its_fruit_requires_a_sign_that_discriminates
    sound good doesNow active deed observation sign
  have none : ¬ ∃ a, doesNow resting a := fun ⟨a,acts⟩ => inactive a acts
  exact ⟨h, ⟨vice, none⟩, fun all => none (all resting vice)⟩

/-- I-II.71.2 arg. 3 and ad 3. For every proposed finite lower bound a population can have that many on the broad way while another group is larger. -/
theorem many_on_the_broad_way_does_not_by_itself_settle_a_majority : ∀ threshold : Nat, ∃ broad narrow : Nat, threshold ≤ broad ∧ 1 < broad ∧ broad < narrow := by
  intro threshold
  exact ⟨threshold+2, threshold+3, by omega, by omega, by omega⟩

/-- I-II.71.3 ad 1. The temporal comparison depends on a subject that cannot continuously perform this act. Duration alone leaves the order of moral specification undetermined. -/
theorem the_habit_can_last_longer_because_an_operation_ceases_without_implying_a_difference_of_kind
    {T : Type} (earlier later : T) (habit act : T → Prop)
    (begins : habit earlier ∧ act earlier) (afterward : habit later ∧ ¬ act later) :
    (∃ t, habit t ∧ act t) ∧ (∃ t, habit t ∧ ¬ act t) ∧
    earlier ≠ later ∧ ¬ (∀ t, habit t → act t) := by
  exact ⟨⟨earlier,begins⟩, ⟨later,afterward⟩, fun h => afterward.2 (h ▸ begins.2),
    fun all => afterward.2 (all later afterward.1)⟩

/-- I-II.71.4 arg. 3, co. and ad 3. A physical power may be impeded by another mover. An agent can voluntarily refrain from employing a retained habit in the absence of such a mover. -/
theorem external_force_and_free_nonuse_give_different_exceptions_to_regular_operation
    {X : Type} (power hindered operates : X → Prop) (stone person : X)
    (law : power stone → ¬ hindered stone → operates stone)
    (cases : power stone ∧ ¬ operates stone ∧ power person ∧ ¬ hindered person ∧ ¬ operates person) :
    hindered stone ∧ (power person ∧ ¬ hindered person ∧ ¬ operates person) ∧
    ¬ (∀ x, power x → ¬ hindered x → operates x) := by
  have forced : hindered stone := Classical.byContradiction (fun no => cases.2.1 (law cases.1 no))
  exact ⟨forced, cases.2.2, fun all => cases.2.2.2.2 (all person cases.2.2.1 cases.2.2.2.1)⟩

/-- I-II.71.5 co. Distinguish an earlier voluntary cause, the omission at the appointed time, and the proposition that the chooser intended the omission itself. -/
theorem the_choice_of_a_late_vigil_can_explain_the_missed_office_without_being_its_object
    {E : Type} (chose intendsOmission missed : E → Prop) (before causes : E → E → Prop)
    (vigil office : E) (time : before vigil office) (strict : ∀ x, ¬ before x x)
    (events : chose vigil ∧ causes vigil office ∧ missed office ∧ ¬ intendsOmission vigil) :
    vigil ≠ office ∧ (∃ x, chose x ∧ causes x office ∧ ¬ intendsOmission x) ∧
    ¬ (∀ x, chose x → causes x office → missed office → intendsOmission x) := by
  exact ⟨fun eq => strict office (eq ▸ time), ⟨vigil,events.1,events.2.1,events.2.2.2⟩,
    fun all => events.2.2.2 (all vigil events.1 events.2.1 events.2.2.1)⟩

/-- I-II.71.6 arg. 2 and ad 2. In On Two Souls Augustine repeats a definition with freedom to abstain and explains why he takes that freedom already to belong to will. The shorter and longer descriptions coincide under precisely the needed condition on the prohibited objects willed. -/
theorem augustines_longer_formula_explicitly_requires_freedom_to_abstain
    {A : Type} (wills forbidden canAbstain : A → Prop) :
    (∀ a, (wills a ∧ forbidden a) ↔ (wills a ∧ forbidden a) ∧ canAbstain a) ↔
    (∀ a, wills a → forbidden a → canAbstain a) := by
  exact ⟨fun equality a w f => ((equality a).mp ⟨w,f⟩).2,
    fun liberty a => ⟨fun h => ⟨h, liberty a h.1 h.2⟩, fun h => h.1⟩⟩

/-- I-II.71.2 arg. 3. Matthew 7:14 also says few find the narrow way. A comparison between two reported groups establishes a majority of the entire reference population only with an additional population premise. -/
theorem comparing_travelers_on_two_ways_leaves_the_reference_population_to_be_fixed :
    (∀ broad narrow : Nat, narrow < broad → broad + narrow < 2 * broad) ∧
    (∃ broad narrow other : Nat, narrow < broad ∧ 1 < broad ∧
      ¬ (broad + narrow + other < 2 * broad)) := by
  exact ⟨fun broad narrow h => by omega, 7, 2, 12, by decide, by decide, by decide⟩

end Aquinas.TheKnownFruitTheMissedOfficeAndTheFreedomToAbstain
