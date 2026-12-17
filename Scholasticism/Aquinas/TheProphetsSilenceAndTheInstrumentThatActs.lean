import Scholasticism.Aquinas.ThePhysiciansApprenticeAndTheInheritanceOfTheChildren
import Scholasticism.Aquinas.OriginsOfVoluntaryMotion

namespace Aquinas.TheProphetsSilenceAndTheInstrumentThatActs

/-- I-II.68.3 arg. 1 and ad 1. Gregory's distinction turns on two quantifiers. Every saving gift can remain in the faithful although some other manifestation is absent at an occasion. -/
theorem singular_continuity_in_the_mediator_leaves_room_for_permanent_saving_gifts_in_others
    {G T : Type} (needed : G → Prop) (inChrist inSaint : G → T → Prop)
    (sign : G) (occasion : T) (full : ∀ g t, inChrist g t)
    (saving : ∀ g, needed g → ∀ t, inSaint g t) (interruption : ¬ inSaint sign occasion) :
    (∀ t, inChrist sign t) ∧ ¬ needed sign ∧
      ((∀ g, needed g → ∀ t, inSaint g t) ∧ ¬ (∀ g t, inSaint g t)) :=
  ⟨full sign, fun h => interruption (saving sign h occasion), saving,
    fun all => interruption (all sign occasion)⟩

/-- I-II.68.3 arg. 2 and ad 2. Being moved cannot by itself make the human agent a merely passive tool. The same act may have an interior origin and an end known by its agent. -/
theorem an_instrument_with_a_known_end_is_an_agent_under_divine_motion
    {A G : Type} (a : A) (human internal moved passive : A → Prop)
    (aims knows : A → G → Prop) (person : human a) (dependence : ∀ x, human x → moved x)
    (origin : ∀ x, human x → internal x) (endGiven : ∀ x, human x → ∃ g, aims x g)
    (apprehended : ∀ x g, aims x g → knows x g) (inert : ∀ x, passive x → ¬ internal x) :
    ∃ x, moved x ∧ ¬ passive x ∧ ∃ g, aims x g ∧ knows x g := by
  obtain ⟨⟨x, motion, inside, object⟩, _⟩ :=
    OriginsOfVoluntaryMotion.first_causation_and_known_internal_motion_have_a_common_instance
      a human internal moved aims knows person dependence origin endGiven apprehended
  exact ⟨x, motion, fun h => inert x h inside, object⟩

/-- I-II.68.3 arg. 3 and ad 3. A sign may be given at one time and withdrawn at another while the same person remains ready to follow what is necessary for life at both times. -/
theorem a_lapse_in_prophetic_manifestation_does_not_interrupt_every_disposition
    {T : Type} (ready manifests : T → Prop) (speak silent : T)
    (saving : ∀ t, ready t) (appears : manifests speak) (absent : ¬ manifests silent) :
    (ready speak ∧ ready silent) ∧ (speak ≠ silent ∧ ¬ (∀ t, ready t → manifests t)) :=
  ⟨⟨saving speak, saving silent⟩, fun eq => absent (eq ▸ appears),
    fun all => absent (all silent (saving silent))⟩

/-- I-II.68.3 s.c. Continuous indwelling implies persistence of a particular gift given its inseparability from that indwelling. Merely having some gift at each time leaves open alternating gifts. -/
theorem the_promise_of_abiding_requires_identification_of_the_gifts_that_abide
    {T G : Type} (dwells : T → Prop) (present : G → T → Prop) (g : G)
    (promise : ∀ t, dwells t) (accompanies : ∀ t, dwells t → present g t) :
    (∀ t, present g t) ∧ ∃ distribution : Bool → Bool → Prop,
      (∀ t, ∃ x, distribution x t) ∧ ¬ (∃ x, ∀ t, distribution x t) := by
  refine ⟨fun t => accompanies t (promise t), fun x t => x = t, fun t => ⟨t, rfl⟩, ?_⟩
  intro all
  obtain ⟨x, same⟩ := all
  exact Bool.noConfusion ((same false).symm.trans (same true))

/-- I-II.68.3 co. The analogue is the lasting readiness of appetite for the command of reason. Establishing a habit does not establish that an act of obedience is always in progress. -/
theorem a_stable_disposition_to_obey_can_remain_between_two_actual_promptings
    {H T : Type} (gift ready habit : H → Prop) (act : H → T → Prop) (g : H) (interval : T)
    (given : gift g) (disposition : ∀ h, gift h → ready h)
    (lasting : ∀ h, ready h → habit h) (quiet : ¬ act g interval) :
    (habit g ∧ ready g) ∧ ¬ (∀ h, habit h → ∀ t, act h t) := by
  have held := MoralGifts.the_gifts_are_stable_dispositions gift ready habit g given disposition lasting
  exact ⟨⟨held, disposition g given⟩, fun always => quiet (always g held interval)⟩

/-- I-II.68.3 ad 2. Excluding pure passivity is only the first step. The conclusion that the human instrument needs a habit also uses a rule connecting free responsive agency to the need for a stable disposition. -/
theorem a_free_recipient_needs_an_operative_disposition_under_the_stated_rule
    {A : Type} (moved freelyActs merelyPassive needsHabit : A → Prop) (p : A)
    (motion : moved p) (freedom : freelyActs p) (inert : ∀ x, merelyPassive x → ¬ freelyActs x)
    (training : ∀ x, moved x → freelyActs x → needsHabit x) :
    (moved p ∧ ¬ merelyPassive p) ∧ needsHabit p :=
  ⟨⟨motion, fun h => inert p h freedom⟩, training p motion freedom⟩

/-- I-II.68.3 ad 1. The preceding article supplies the necessity of the
intermediate gifts under its condition connecting the seven. Gregory's
restriction then yields their persistence in a saint. -/
theorem gregorys_restriction_applies_to_the_seven_under_their_connection
    {T : Type} (necessary : Nat → Prop) (abides : Nat → T → Prop)
    (fear : necessary 0) (wisdom : necessary 6)
    (connection : necessary 0 → necessary 6 → ∀ i, i ≤ 6 → necessary i)
    (gregory : ∀ i, necessary i → ∀ t, abides i t) :
    ∀ i, i ≤ 6 → ∀ t, abides i t := by
  obtain ⟨allSeven, _⟩ :=
    ThePhysiciansApprenticeAndTheInheritanceOfTheChildren.necessity_at_both_ends_requires_a_further_rule_to_reach_the_middle_gifts
      necessary fear wisdom connection
  exact fun i index => gregory i (allSeven i index)

end Aquinas.TheProphetsSilenceAndTheInstrumentThatActs
