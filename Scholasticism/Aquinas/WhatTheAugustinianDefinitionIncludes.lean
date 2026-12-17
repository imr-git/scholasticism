import Scholasticism.Aquinas.MoralVirtue
import Scholasticism.Aquinas.TheTemperatePersonTheInsensibleAndTheHero
import Scholasticism.Lombard.GraceVirtueAndExerciseArguments

namespace Aquinas.WhatTheAugustinianDefinitionIncludes

/-- A quality is called good through what it makes good in its bearer. No
second inherent form in the first quality is needed for that predication. -/
theorem calling_the_form_good_can_be_grounded_in_a_bearer_made_good_by_it
    {F P : Type} (v : F) (p : P) (inheres makesGood : F → P → Prop)
    (present : inheres v p) (effect : makesGood v p) :
    (∃ x, inheres v x ∧ makesGood v x) ∧
    (∃ furtherForm : F → F → Prop, (∀ f, ¬ furtherForm f v) ∧ makesGood v p) :=
  ⟨⟨p,present,effect⟩,⟨fun _ _ => False,fun _ h => h,effect⟩⟩

/-- The goodness convertible with being leaves both contrary qualities in
the genus. Moral goodness distinguishes the habits within it. -/
theorem the_goodness_that_divides_the_genus_cannot_be_the_goodness_every_real_quality_has
    {H : Type} (habit realGood right : H → Prop) (v w : H) (both : habit v ∧ habit w)
    (convertible : ∀ h, habit h ↔ realGood h) (order : right v ∧ ¬ right w) :
    (∃ h, habit h ∧ realGood h ∧ ¬ right h) ∧ ¬ (∀ h, realGood h ↔ right h) := by
  obtain ⟨_,wg,division⟩ := TheTemperatePersonTheInsensibleAndTheHero.a_transcendental_good_common_to_all_habits_cannot_replace_goodness_of_operation
    habit realGood right v w both convertible order
  exact ⟨⟨w,both.2,wg,order.2⟩,division⟩

/-- An accidental habit has a subject in which it inheres. The objects of
justice and temperance can differ even in a single subject, so specifying one
object for all virtues would destroy the generality of the definition. -/
theorem one_subject_of_two_habits_does_not_make_their_specific_material_objects_one
    {H S O : Type} (habit : H → Prop) (bearer : H → S) (object : H → O)
    (j t : H) (same : bearer j = bearer t) (virtues : habit j ∧ habit t)
    (different : object j ≠ object t) :
    (∃ s, bearer j = s ∧ bearer t = s) ∧
    ¬ (∃ o, ∀ h, habit h → object h = o) ∧ j ≠ t := by
  exact ⟨⟨bearer t,same,rfl⟩,fun ⟨_,one⟩ => different ((one j virtues.1).trans (one t virtues.2).symm),
    fun eq => different (congrArg object eq)⟩

/-- Properly rational and responsive to reason are two admissible modes.
Sensory appetite belongs to the second class only under its participation. -/
theorem a_sensitive_subject_can_qualify_under_participation_while_a_merely_sensitive_power_fails
    {P : Type} (rational shares : P → Prop) (appetite sense : P)
    (app : ¬ rational appetite) (obedience : shares appetite) (mere : ¬ rational sense ∧ ¬ shares sense) :
    (rational appetite ∨ shares appetite) ∧ ¬ (rational sense ∨ shares sense) ∧
    ¬ (∀ p, (rational p ∨ shares p) → rational p) :=
  ⟨Or.inr obedience,fun h => h.elim mere.1 mere.2,fun restriction => app (restriction appetite (Or.inr obedience))⟩

/-- Rectitude under a common end and rule includes the special rectitude due
to another in external matters. A temperate choice supplies a case outside
that special matter without dropping rectitude in the common sense. -/
theorem common_rectitude_can_extend_beyond_the_external_matter_in_which_justice_is_distinctive
    {A : Type} (right dueToAnother : A → Prop) (repayment abstinence : A)
    (owed : right repayment ∧ dueToAnother repayment) (temperate : right abstinence ∧ ¬ dueToAnother abstinence) :
    (∃ a, right a ∧ dueToAnother a) ∧ (∃ a, right a ∧ ¬ dueToAnother a) ∧
    ¬ (∀ a, right a → dueToAnother a) :=
  ⟨⟨repayment,owed⟩,⟨abstinence,temperate⟩,fun h => temperate.2 (h abstinence temperate.1)⟩

/-- The two operational clauses distinguish uniformly bad, mixed, and uniformly
right exercise. A true opinion can coexist with the possibility of false opinion. -/
theorem right_exercise_and_an_exclusion_of_bad_proper_use_distinguish_three_kinds_of_habit :
    let atLeastOne := fun work : Bool → Bool => ∃ x, work x = true
    let noneBad := fun work : Bool → Bool => ∀ x, work x = true
    let vice := fun _ : Bool => false
    let opinion := fun x : Bool => x
    let virtue := fun _ : Bool => true
    (¬ atLeastOne vice) ∧ (atLeastOne opinion ∧ ¬ noneBad opinion) ∧
    (atLeastOne virtue ∧ noneBad virtue) := by
  exact ⟨fun ⟨_,h⟩ => (by decide : false ≠ true) h,⟨⟨true,rfl⟩,fun h => (by decide : false ≠ true) (h false)⟩,
    ⟨⟨true,rfl⟩,fun _ => rfl⟩⟩

/-- Someone can take pride in a virtue. Treating it as an object differs from
taking it as the proper eliciting principle of the proud act. -/
theorem a_proud_act_about_a_virtue_cannot_proceed_from_it_as_its_proper_principle
    {A H : Type} (about fromHabit : A → H → Prop) (right proud : A → Prop) (act : A) (v : H)
    (object : about act v) (pride : proud act) (disorder : ∀ a, proud a → ¬ right a)
    (proper : ∀ a, fromHabit a v → right a) :
    (about act v ∧ ¬ fromHabit act v) ∧ ¬ (∀ a, about a v → fromHabit a v) := by
  have excluded := fun h => disorder act pride (proper act h)
  exact ⟨⟨object,excluded⟩,fun h => excluded (h act object)⟩

/-- Removing the clause of infusion widens the extension. Both modes remain
ordered to the proper good work, although at least one such habit fails the clause. -/
theorem adding_the_efficient_cause_clause_restricts_the_definition_to_a_proper_subclass
    {H : Type} (acquired infused good gift : H → Prop) (a i : H) (training : acquired a) (given : infused i)
    (practice : ∀ h, acquired h → good h ∧ ¬ gift h) (infusion : ∀ h, infused h → good h ∧ gift h) :
    (∃ h, good h ∧ gift h) ∧ (∃ h, good h ∧ ¬ gift h) ∧ a ≠ i := by
  obtain ⟨ha,hi,distinct⟩ := MoralVirtue.infusion_clause_distinguishes_definition
    acquired infused good gift a i training given practice infusion
  exact ⟨⟨i,hi,(infusion i given).2⟩,⟨a,ha,(practice a training).2⟩,distinct⟩

/-- In adult justification consenting to receive a gift is compatible with
not producing it. Lombard also identifies a later graced act as genuinely
performed by the person: the negative at infusion does not exclude that deed. -/
theorem consent_to_an_infusion_and_the_free_exercise_of_what_was_received_have_distinct_roles
    {A : Type} (receives consents produces : Prop) (deed : A) (graced human merit : A → Prop)
    (gift : receives ∧ ¬ produces) (accepts : receives → consents)
    (grace : graced deed) (exercise : human deed) (reward : ∀ a, graced a → human a → merit a) :
    (consents ∧ ¬ produces) ∧ (∃ a, merit a ∧ graced a ∧ human a) ∧
    ¬ (∀ a, graced a → ¬ human a) :=
  ⟨⟨accepts gift.1,gift.2⟩,
   Lombard.grace_as_principal_source_and_the_wills_cooperation_do_not_compete_for_the_same_role
    deed graced human merit grace exercise reward⟩

/-- A work can have the proper proximate end while an agent refers it to a
disordered further end. Distinguishing the ends preserves the restricted
account of no bad use discussed by Cajetan. -/
theorem an_ordered_internal_work_and_a_disordered_further_intention_can_be_attributed_separately :
    let properEnd := fun s : Bool × Bool => s.1 = true
    let furtherEnd := fun s : Bool × Bool => s.2 = true
    (properEnd (true,false) ∧ ¬ furtherEnd (true,false)) ∧
    ¬ (∀ s, properEnd s → furtherEnd s) := by
  exact ⟨⟨rfl,by decide⟩,fun h => (by decide : false ≠ true) (h (true,false) rfl)⟩

/-- The proximate genus removes a bodily quality, and the rational difference
removes a stable vice. Omitting the proper end or the mode of origin changes
the extension again. Each witness agrees in the earlier conditions. -/
theorem successive_clauses_can_distinguish_bodily_quality_stable_vice_and_acquired_virtue :
    let quality := fun _ : Bool × Bool × Bool => True
    let habit := fun s : Bool × Bool × Bool => s.1 = true
    let right := fun s : Bool × Bool × Bool => s.2.1 = true
    let infused := fun s : Bool × Bool × Bool => s.2.2 = true
    (∃ s, quality s ∧ ¬ habit s) ∧ (∃ s, quality s ∧ habit s ∧ ¬ right s) ∧
    (∃ s, quality s ∧ habit s ∧ right s ∧ ¬ infused s) ∧
    (∃ s, quality s ∧ habit s ∧ right s ∧ infused s) := by
  exact ⟨⟨(false,false,false),trivial,by decide⟩,⟨(true,false,false),trivial,rfl,by decide⟩,
    ⟨(true,true,false),trivial,rfl,rfl,by decide⟩,⟨(true,true,true),trivial,rfl,rfl,rfl⟩⟩

end Aquinas.WhatTheAugustinianDefinitionIncludes
