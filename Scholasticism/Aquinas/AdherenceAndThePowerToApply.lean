import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.MoralConsent

namespace Aquinas.AdherenceAndThePowerToApply

/-- I–II.15.1 s.c. and co. Damascene distinguishes judging without love from approving a course. In the contrary example a judgment has been made but the person does not delight in any object of that act. In the consenting example an object attracts and the act belongs to appetite. -/
theorem approval_of_a_presented_good_adds_something_beyond_bare_judgment {Act Good : Type}
    (considered accepted : Act)
    (consents appetitive judges : Act → Prop)
    (adheres approves : Act → Good → Prop)
    (application : ∀ a, consents a → ∃ g, adheres a g ∧ approves a g)
    (inclination : ∀ a g, adheres a g → approves a g → appetitive a)
    (decision : consents accepted)
    (bare : judges considered)
    (dislikes : ∀ g, ¬ approves considered g) :
    (∃ g, adheres accepted g ∧ appetitive accepted) ∧ ¬ consents considered ∧ ¬ (∀ a, judges a → consents a) := by
  have positive := Aquinas.MoralConsent.consent_as_appetitive_adherence consents appetitive adheres approves accepted application inclination decision
  have no : ¬ consents considered := by
    intro h
    obtain ⟨g,_,yes⟩ := application _ h
    exact dislikes _ yes
  exact ⟨positive,no,fun all => no (all _ bare)⟩

/-- I–II.15.1 arg. 2, co. and ad 2. Sense apprehends a present particular. Imagination retains its likeness in absence, and intellect can retain the universal. Aquinas takes the felt adherence of appetite as the relevant analogy in Wisdom 1:1. -/
theorem a_sensory_analogy_for_appetitive_experience_does_not_transfer_the_requirement_of_bodily_presence {Occasion : Type}
    (now later : Occasion)
    (present senses imagines graspsForm pleased : Occasion → Prop)
    (perception : ∀ t, senses t → present t)
    (initialView : senses now ∧ graspsForm now)
    (away : ¬ present later)
    (likeness : imagines later)
    (universal : graspsForm later)
    (adherence : pleased later) :
    (present now ∧ ¬ senses later) ∧ (imagines later ∧ graspsForm later) ∧ ¬ (∀ t, pleased t → senses t) := by
  have no : ¬ senses later := fun h => away (perception _ h)
  exact ⟨⟨perception _ initialView.1,no⟩,⟨likeness,universal⟩,fun all => no (all _ adherence)⟩

/-- I–II.15.1 arg. 1, arg. 3, ad 1 and ad 3. Augustine’s broad use of reason includes the rational will. The one agent can will to assent. Distinguish the power moving an intellectual assent from the faculty eliciting it, and distinguish both from the appetitive act of consent. -/
theorem including_the_will_under_reason_preserves_the_difference_between_consent_and_intellectual_assent {Act Faculty : Type}
    (will intellect : Faculty)
    (consent assent : Act)
    (broadReason : Faculty → Prop)
    (seat mover : Act → Faculty)
    (included : broadReason will ∧ broadReason intellect)
    (adhesion : seat consent = will)
    (intellectSeat : seat assent = intellect)
    (voluntary : mover assent = will)
    (faculties : will ≠ intellect) :
    (broadReason (seat consent) ∧ broadReason (seat assent)) ∧ seat consent ≠ seat assent ∧ mover assent ≠ seat assent := by
  have different : seat consent ≠ seat assent := fun h => faculties (adhesion.symm.trans (h.trans intellectSeat))
  exact ⟨⟨adhesion.symm ▸ included.1,intellectSeat.symm ▸ included.2⟩,different,fun h => faculties (voluntary.symm.trans (h.trans intellectSeat))⟩

/-- I–II.15.2 arg. 1, s.c., co. and ad 1. Aquinas assumes that the animal follows a natural determination. The fact that there is a directed appetite leaves the power of applying or withholding it unestablished. Consent would require such control. -/
theorem the_animal_can_be_moved_to_a_determinate_object_without_applying_its_own_appetite {Subject : Type}
    (beast : Subject)
    (animal desires applies controls consents directed : Subject → Prop)
    (specimen : animal beast)
    (instinct : ∀ x, animal x → desires x ∧ ¬ controls x)
    (application : ∀ x, consents x → applies x)
    (mastery : ∀ x, applies x → controls x)
    (fixed : directed beast) :
    (directed beast ∧ desires beast ∧ ¬ applies beast) ∧ ¬ (∀ x, directed x → consents x) := by
  obtain ⟨desire,no⟩ := Aquinas.MoralConsent.instinctive_appetite_is_not_consent animal desires applies controls consents beast specimen instinct application mastery
  exact ⟨⟨fixed,desire,fun h => (instinct _ specimen).2 (mastery _ h)⟩,fun all => no (all _ fixed)⟩

/-- I–II.15.2 co. Aquinas assigns contact with the stone to the stick, and the application of the stick to the one who can move it. An instrument’s participation in the effect therefore does not establish its power to apply itself. -/
theorem the_stick_that_touches_the_stone_and_the_person_that_applies_it_have_distinct_roles {Thing : Type}
    (holder stick stone : Thing)
    (touches controls : Thing → Thing → Prop)
    (applies : Thing → Thing → Thing → Prop)
    (contact : touches stick stone)
    (applied : applies holder stick stone)
    (mastery : ∀ a b c, applies a b c → controls a b)
    (instrument : ¬ controls stick stick) :
    controls holder stick ∧ holder ≠ stick ∧ ¬ (∀ t target, touches t target → applies t t target) := by
  have held := mastery _ _ _ applied
  exact ⟨held,fun eq => instrument (eq ▸ held),fun all => instrument (mastery _ _ _ (all _ _ contact))⟩

inductive CauseOfHardening where
  | firedBrick
  | frozenWater
  deriving DecidableEq

/-- I–II.15.2 arg. 2 and ad 2. Both examples count as hardening for the argument. Only the fired brick requires heat, whereas frozen water provides a distinct causal route. -/
theorem removing_heat_leaves_the_cold_route_to_hardening_open :
    let byHeat := fun c : CauseOfHardening => c = .firedBrick
    let byCold := fun c : CauseOfHardening => c = .frozenWater
    (∀ c, byHeat c ∨ byCold c) ∧ (∃ c, byCold c ∧ ¬ byHeat c) := by
  constructor
  · intro c
    cases c <;> simp
  · exact ⟨.frozenWater,rfl,by decide⟩

/-- I–II.15.2 arg. 2–3 and ad 2–3. Action can follow vehement appetite without consent in the animal case. In the human case Lombard II.24 distinguishes resisted suggestion from inward consent antecedent to an outward deed. Thus motion, consent and execution can come apart in both directions. -/
theorem acting_from_passion_leaves_distinct_questions_about_resistance_consent_and_execution {Episode : Type}
    (resisted accepted instinctive : Episode)
    (suggested moved agrees deed charged : Episode → Prop)
    (first : suggested resisted ∧ moved resisted)
    (withheld : ¬ agrees resisted)
    (second : agrees accepted)
    (notDone : ¬ deed accepted)
    (imputation : ∀ e, agrees e → charged e)
    (impulse : deed instinctive ∧ ¬ agrees instinctive) :
    (∃ e, suggested e ∧ moved e ∧ ¬ agrees e) ∧ (∃ e, charged e ∧ ¬ deed e) ∧ ¬ (∀ e, moved e → agrees e) ∧ ¬ (∀ e, deed e → agrees e) := by
  obtain ⟨r,i,n⟩ := Lombard.an_inward_suggestion_can_be_resisted_and_consent_can_be_imputed_before_execution resisted accepted suggested moved agrees deed charged first withheld second notDone imputation
  exact ⟨r,i,n,fun all => impulse.2 (all _ impulse.1)⟩

end Aquinas.AdherenceAndThePowerToApply
