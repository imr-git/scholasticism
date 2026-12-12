import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Aquinas.SpiritualMinistry

namespace Aquinas.FaultAndItsRemedy

/-- I–II.85, prologue and a.3. The four losses are distinguished by the
    subject and its proper order. The prologue attributes the list to Bede. -/
inductive Power where
  | reason | will | irascible | concupiscible

inductive Wound where
  | ignorance | malice | weakness | concupiscence

def woundOf : Power → Wound
  | .reason => .ignorance
  | .will => .malice
  | .irascible => .weakness
  | .concupiscible => .concupiscence

def subjectOf : Wound → Power
  | .ignorance => .reason
  | .malice => .will
  | .weakness => .irascible
  | .concupiscence => .concupiscible

/-- I–II.85 prologue and a.3. Either name in the fourfold scheme recovers
    the other uniquely. This indexes the kinds of disorder, not the count of
    faults an individual has committed. -/
theorem the_four_wounds_in_the_inquiry_correspond_to_distinct_powers :
    (∀ p, subjectOf (woundOf p) = p) ∧ (∀ w, woundOf (subjectOf w) = w) ∧
    ∀ p q, woundOf p = woundOf q → p = q := by
  have left : ∀ p, subjectOf (woundOf p) = p := by intro p; cases p <;> rfl
  exact ⟨left, (by intro w; cases w <;> rfl), fun p q h =>
    (left p).symm.trans ((congrArg subjectOf h).trans (left q))⟩

/-- I–II.87–88 prologues, 87.3 and 88.1. The classification by debt concerns a loss of the principle of internal repair. It allows God to restore the sinner. -/
theorem the_debt_of_aversion_can_endure_while_its_repair_remains_within_divine_power {Act : Type}
    (a : Act)
    (aversion losesCharity internal lasting divine : Act → Prop)
    (fault : aversion a)
    (endAsPrinciple : ∀ x, aversion x → losesCharity x)
    (repair : ∀ x, losesCharity x → ¬ internal x)
    (debt : ∀ x, aversion x → ¬ internal x → lasting x)
    (mercy : divine a) :
    lasting a ∧ ¬ internal a ∧ divine a ∧ ¬ (∀ x, lasting x → ¬ divine x) := by
  have enduring := Aquinas.MoralPenalDebt.aversion_from_the_last_end_removes_the_internal_principle_of_repair aversion losesCharity internal lasting a fault endAsPrinciple repair debt
  obtain ⟨no, possible⟩ := Aquinas.MoralVenialMortal.reparability_is_relative_to_an_internal_principle aversion internal divine a fault (fun x h => repair _ (endAsPrinciple x h)) mercy
  exact ⟨enduring, no, possible, fun all => all _ enduring possible⟩

/-- I–II.89 prologue and a.2. First Corinthians 3 supplies salvation although the material is burnt. On the reading of Galatians 5 used by Augustine and Aquinas, one who persists in mortal fault lacks that good. -/
theorem pauls_saved_builder_excludes_reading_the_burnt_material_as_unremitted_mortal_fault {Person : Type}
    (builder : Person)
    (attachment removed foundation saved persistsInMortal : Person → Prop)
    (material : attachment builder ∧ removed builder)
    (retained : foundation builder)
    (promise : ∀ x, removed x → foundation x → saved x)
    (galatians : ∀ x, persistsInMortal x → ¬ saved x) :
    attachment builder ∧ saved builder ∧ ¬ persistsInMortal builder ∧ ¬ (∀ x, attachment x → persistsInMortal x) := by
  obtain ⟨bears, rescued⟩ := Aquinas.MoralVenialEffects.removable_material_can_leave_the_foundation_intact attachment removed foundation saved builder material retained promise
  have excluded := fun h => galatians _ h rescued
  exact ⟨bears, rescued, excluded, fun all => excluded (all _ bears)⟩

/-- I–II.90 prologue and 109.4. God instructs through law and helps through grace. Knowledge of what is commanded is compatible with failure to perform it in charity. Performance in charity requires the divine gift. -/
theorem knowing_a_command_and_carrying_it_out_in_charity_have_distinct_conditions {Person : Type}
    (learner doer : Person)
    (instructed outward inCharity hasCharity grace : Person → Prop)
    (taught : instructed learner)
    (failure : ¬ inCharity learner)
    (obeys : outward doer)
    (manner : inCharity doer)
    (charity : ∀ x, inCharity x → hasCharity x)
    (gift : ∀ x, hasCharity x → grace x) :
    outward doer ∧ grace doer ∧ learner ≠ doer ∧ ¬ (∀ x, instructed x → inCharity x) := by
  obtain ⟨act, helped⟩ := Aquinas.MoralNeedForGrace.fulfilling_a_command_in_charity_requires_grace outward inCharity hasCharity grace doer obeys manner charity gift
  exact ⟨act, helped, fun e => failure (e ▸ manner), fun h => failure (h _ taught)⟩

/-- I–II.90 prologue and I.114.3. The account of a tempter as an exterior principle can be true without making a fresh suggestion a necessary condition for each fault. -/
theorem classifying_exterior_principles_leaves_room_for_a_fault_without_a_new_temptation {Episode : Type}
    (episode : Episode)
    (urged disordered unrestrained sinful : Episode → Prop)
    (desire : disordered episode)
    (free : unrestrained episode)
    (lapse : ∀ e, disordered e → unrestrained e → sinful e)
    (noPrompt : ¬ urged episode) :
    ¬ (∀ e, sinful e → urged e) := by
  obtain ⟨e, sin, no⟩ := Aquinas.Prima.a_failure_of_free_restraint_can_occur_without_a_fresh_demonic_suggestion _ episode urged disordered unrestrained sinful desire free lapse noPrompt
  exact fun all => no (all _ sin)

end Aquinas.FaultAndItsRemedy
