import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Scholasticism.Aquinas.TheFirstTruthAndManyReflectedTruths

namespace Aquinas.Prima

/-- ST I. 16.7, arg. 1 Two sums and the question of their subject. -/
theorem the_two_arithmetical_examples_in_aquinas_and_augustine_hold_independently_of_when_they_are_recognized
    (unitLength : Nat)
    : (2 * unitLength + 3 * unitLength = 5 * unitLength) ∧ (7 * unitLength + 3 * unitLength = 10 * unitLength) := by omega

/-- ST I. 16.7, arg. 1 Augustine’s circle and temporal discovery. -/
theorem a_chord_offset_from_the_center_is_strictly_shorter_than_the_diameter
    (radius halfChord offset : Real)
    (nonnegative : 0 ≤ radius)
    (apart : 0 < offset)
    (circle : halfChord * halfChord + offset * offset = radius * radius)
    : 2 * halfChord < 2 * radius := by
  by_contra! reversed
  have h : radius ≤ halfChord := by linarith
  have bound : radius * radius ≤ halfChord * halfChord := mul_self_le_mul_self nonnegative h
  have positive : 0 < offset * offset := mul_pos apart apart
  linarith

/-- ST I. 16.7, arg. 2 The universal everywhere and always. -/
theorem universality_yields_eternity_if_lack_of_a_temporal_restriction_means_real_presence_at_every_time
    (Kind Person : Type)
    (conceptItem : Kind)
    (unrestricted eternalConcept : Kind → Prop)
    (instantiated : Kind → Person → Prop)
    (universal : unrestricted conceptItem)
    (transfer : ∀ x, unrestricted x → (∀ t, instantiated x t))
    (endurance : ∀ x, (∀ t, instantiated x t) → eternalConcept x)
    : eternalConcept conceptItem := endurance _ (transfer _ universal)

/-- ST I. 16.7, arg. 3 A presently true event and its former futurity. -/
theorem the_eternity_of_a_future_tensed_truth_requires_a_created_bearer_at_each_earlier_time
    (Person Kind : Type)
    (now : Person)
    (before : Person → Person → Prop)
    (futureTrue : Person → Prop)
    (bears : Kind → Person → Prop)
    (created : Kind → Prop)
    (future : ∀ t, before t now → futureTrue t)
    (tokens : ∀ t, futureTrue t → (∃ c, created c ∧ bears c t))
    : ∀ t, before t now → (∃ c, created c ∧ bears c t) := fun t earlier => tokens _ (future _ earlier)

/-- ST I. 16.7, arg. 4 Before truth began and after it ended. -/
theorem denying_any_truth_at_a_time_is_self_defeating_on_a_simultaneous_truth_bearer_reading
    (Kind : Type)
    (before after : Kind)
    (anyTruth correctDenialAt : Kind → Prop)
    (denial : ∀ t, ¬ anyTruth t → correctDenialAt t)
    (bearing : ∀ t, correctDenialAt t → anyTruth t)
    : ¬ (¬ anyTruth before) ∧ ¬ (¬ anyTruth after) := ⟨fun h => h (bearing _ (denial _ h)),fun h => h (bearing _ (denial _ h))⟩

/-- ST I. 16.7, s. c. The result from the treatment of eternity. -/
theorem the_earlier_uniqueness_of_proper_eternity_excludes_a_created_knower_from_proper_eternity
    (Kind : Type)
    (god knower : Kind)
    (eternal fixed fixedInARespect participates : Kind → Prop)
    (criterion : ∀ x, eternal x → fixed x)
    (uniqueness : ∀ x, fixed x → x = god)
    (share : ∀ x, fixedInARespect x → participates x)
    (creature : knower ≠ god)
    : ¬ eternal knower ∧ (fixedInARespect knower → participates knower) := by
  have h := proper_eternity_and_participation Kind god eternal fixed fixedInARespect participates criterion uniqueness share
  exact ⟨fun e => creature (h.1 _ e),h.2 _⟩

/-- ST I. 16.7, co. A spoken sentence and its intellectual bearer. -/
theorem an_eternal_truth_has_an_eternal_intellectual_subject_and_a_spoken_token_is_a_sign_of_its_subjects_judgment
    (Person Kind : Type)
    (god speaker : Person)
    (content : Kind)
    (bearer : Kind → Person)
    (eternalContent : Kind → Prop)
    (eternalMind : Person → Prop)
    (ground : ∀ c, eternalContent c → eternalMind (bearer c))
    (unique : ∀ p, eternalMind p → p = god)
    (everlasting : eternalContent content)
    (finite : speaker ≠ god)
    : bearer content = god ∧ speaker ≠ bearer content := by
  have h := eternal_truth_belongs_to_the_eternal_intellect Person Kind god bearer eternalContent eternalMind ground unique content everlasting
  exact ⟨h,fun e => finite (e.trans h)⟩

/-- ST I. 16.7, ad 1 The circle and the sum in the divine mind. -/
theorem a_temporal_discovery_of_arithmetic_is_compatible_with_eternal_divine_knowledge_of_its_content
    (Kind : Type)
    (early late : Kind)
    (humanKnows divineKnows : Kind → Prop)
    (human : ¬ humanKnows early ∧ humanKnows late)
    (divine : ∀ t, divineKnows t)
    : (divineKnows early ∧ ¬ humanKnows early) ∧ divineKnows late ∧ humanKnows late := ⟨⟨divine _,human.1⟩,divine _,human.2⟩

/-- ST I. 16.7, ad 2 Abstraction from here and now. -/
theorem omitting_a_date_from_a_universal_description_does_not_supply_instances_at_every_date
    (Person Kind : Type)
    (first second : Person)
    (accountAt : Person → Kind)
    (instanceAt : Person → Prop)
    (abstract : accountAt first = accountAt second)
    (occurrence : instanceAt first ∧ ¬ instanceAt second)
    : accountAt first = accountAt second ∧ ¬ (∀ t, instanceAt t) := ⟨abstract,fun h => occurrence.2 (h _)⟩

/-- ST I. 16.7, ad 3 The source of a future event. -/
theorem eternal_futurity_is_traced_to_the_first_cause_under_the_premise_that_every_futurity_has_a_causal_ground
    (Kind : Type)
    (first : Kind)
    (alwaysGrounds eternalCause : Kind → Prop)
    (futureAt presentGround : Kind → Prop)
    (grounding : ∀ c, alwaysGrounds c → eternalCause c)
    (uniqueness : ∀ c, eternalCause c → c = first)
    (dependence : ∀ s, futureAt s → presentGround s)
    : (∀ c, alwaysGrounds c → c = first) ∧ (∀ s, ¬ presentGround s → ¬ futureAt s) := ⟨fun c h => uniqueness _ (grounding _ h),fun s absent future => absent (dependence _ future)⟩

/-- ST I. 16.7, ad 4 The time described and the time of judging. -/
theorem a_present_true_report_about_an_absent_past_judgment_requires_no_created_judgment_at_the_past_date
    (Kind : Type)
    (earlier now : Kind)
    (humanJudgmentAt : Kind → Prop)
    (deniesJudgmentAt : Kind → Kind → Prop)
    (past : ¬ humanJudgmentAt earlier)
    (present : humanJudgmentAt now ∧ deniesJudgmentAt now earlier)
    : earlier ≠ now ∧ ¬ (∀ t s, deniesJudgmentAt t s → humanJudgmentAt s) := ⟨fun e => past (e ▸ present.1),fun h => past (h _ _ present.2)⟩

end Aquinas.Prima
