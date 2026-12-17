import Scholasticism.Aquinas.MoralTheologicalVirtues

namespace Aquinas.TheThreeCommandsOfSirachAndTheMeasureOfNature

inductive Act where
  | believe | hope | love
  deriving DecidableEq

/-- The witness predicates concern the explicit imperatives in the three
numbered verses under comparison. They do not describe the rest of either Bible. -/
def inLatinVerses : Act → Bool := fun _ => true
def inModernVerses : Act → Bool
  | .believe | .hope => true
  | .love => false

theorem the_latin_sequence_of_three_precepts_supports_a_virtue_for_each_of_the_three_acts
    {H : Type} (expresses : Act → H → Prop) (towardGod : H → Prop)
    (precepts : ∀ a, inLatinVerses a = true → ∃ h, expresses a h ∧ towardGod h) :
    (∀ a, ∃ h, expresses a h ∧ towardGod h) ∧
    (inModernVerses .believe = true ∧ inModernVerses .hope = true ∧ inModernVerses .love = false) :=
  ⟨fun a => precepts a rfl, by decide⟩

/-- Divine assistance for a connatural end and a superadded principle for the
higher end can be asserted simultaneously. Only the higher end exceeds nature's measure. -/
theorem divine_aid_at_the_connatural_end_is_compatible_with_a_superadded_principle_for_the_higher_end
    {P E : Type} (natural assisted : P → Prop) (directs : P → E → Prop) (within : E → Prop)
    (lower higher : E) (p : P) (fitting : within lower) (beyond : ¬ within higher)
    (ordinary : natural p ∧ assisted p ∧ directs p lower)
    (measure : ∀ x e, natural x → directs x e → within e) (given : ∃ x, directs x higher) :
    lower ≠ higher ∧ (assisted p ∧ directs p lower) ∧ ∃ x, directs x higher ∧ ¬ natural x := by
  have gift := MoralTheologicalVirtues.supernatural_end_requires_a_superadded_principle
    natural directs within higher beyond measure given
  exact ⟨fun eq => beyond (eq ▸ fitting), ⟨ordinary.2.1, ordinary.2.2⟩, gift⟩

/-- The analogy with kindled wood blocks the inference from receiving a
perfection to having the nature of its source essentially. -/
theorem a_received_perfection_can_be_proportionate_by_participation_and_exceed_essential_nature
    {S : Type} (essential participates fitted : S → Prop) (recipient : S)
    (received : participates recipient) (above : ¬ essential recipient)
    (suitable : ∀ x, participates x → fitted x) :
    (participates recipient ∧ fitted recipient ∧ ¬ essential recipient) ∧ ¬ (∀ x, fitted x → essential x) :=
  ⟨⟨received, suitable _ received, above⟩, fun all => above (all _ (suitable _ received))⟩

/-- The given habit belongs to the recipient, bears the likeness of a
model and directs the recipient to its giver. None of this makes it the model itself. -/
theorem the_received_habit_can_resemble_its_exemplar_while_belonging_to_a_different_subject
    {H S : Type} (subject giver target : H → S) (imitates : H → H → Prop) (h model : H) (human god : S)
    (distinct : human ≠ god) (seat : subject h = human) (original : subject model = god)
    (gift : giver h = god) (direction : target h = god) (likeness : imitates h model) :
    (h ≠ model ∧ imitates h model) ∧ (giver h = target h ∧ subject h ≠ giver h) := by
  have unlike : subject h ≠ subject model := fun eq => distinct (seat.symm.trans (eq.trans original))
  exact ⟨⟨fun eq => unlike (congrArg subject eq), likeness⟩,
    ⟨gift.trans direction.symm, fun eq => distinct (seat.symm.trans (eq.trans gift))⟩⟩

/-- Natural direction of reason and will and their insufficiency for
supernatural happiness concern two aspects of the very same end. -/
theorem direction_to_one_and_the_same_god_can_be_natural_under_one_aspect_and_insufficient_under_another
    {F G M : Type} (adequate : F → G → M → Prop) (reason will : F) (god : G) (origin beatitude : M)
    (naturalReason : adequate reason god origin) (naturalWill : adequate will god origin)
    (aboveReason : ¬ adequate reason god beatitude) (aboveWill : ¬ adequate will god beatitude) :
    (origin ≠ beatitude ∧ adequate reason god origin ∧ adequate will god origin) ∧
    ¬ (∀ f m, adequate f god origin → adequate f god m) :=
  ⟨⟨fun eq => aboveWill (eq ▸ naturalWill),naturalReason,naturalWill⟩,
    fun all => aboveReason (all reason beatitude naturalReason)⟩

/-- The object, source of infusion and means by which the disposition is
taught are three different assertions in the principal answer. -/
theorem a_common_divine_object_alone_does_not_establish_infusion_and_revelation
    {H : Type} (divineObject infused revealed : H → Prop) (gift study : H)
    (theological : divineObject gift ∧ infused gift ∧ revealed gift)
    (enquiry : divineObject study ∧ ¬ infused study) :
    gift ≠ study ∧ (∃ h, divineObject h ∧ infused h ∧ revealed h) ∧
    ¬ (∀ h, divineObject h → infused h ∧ revealed h) :=
  ⟨fun eq => enquiry.2 (eq ▸ theological.2.1), ⟨gift,theological⟩,fun all => enquiry.2 (all study enquiry.1).1⟩

end Aquinas.TheThreeCommandsOfSirachAndTheMeasureOfNature
