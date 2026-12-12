import Scholasticism.Aquinas.TheDurationOfAngerAndItsTwoKindsOfCausalPriorityDisputed

namespace Aquinas.WhatIntensifiesAngerAndHowItIsExpressed
open TheDurationOfAngerAndItsTwoKindsOfCausalPriorityDisputed

inductive Explanation | easeOfArousal | rememberedSorrow | refusalToRestBeforeRedress

def intensifier : TransmittedDescription → Explanation
  | .gall => .easeOfArousal
  | .settled => .rememberedSorrow
  | .rancor => .refusalToRestBeforeRedress

/-- The three descriptions in the determination pick out a distinct aspect of increase in each of Aristotle's cases. The correspondence preserves distinctions between the cases. -/
theorem the_three_characterizations_preserve_the_distinction_between_onset_memory_and_resolution :
    (intensifier (counterpart .quick) = .easeOfArousal ∧
    intensifier (counterpart .bitter) = .rememberedSorrow ∧
    intensifier (counterpart .obstinate) = .refusalToRestBeforeRedress) ∧
    (∀ a b, counterpart a = counterpart b → a = b) := by
  have correspondence := the_three_labels_attributed_to_gregory_correspond_to_aristotles_three_descriptions_via_their_characteristic_features
  exact ⟨⟨rfl, rfl, rfl⟩, fun a b e => (correspondence.1 a).symm.trans ((congrArg recoverDisposition e).trans (correspondence.1 b))⟩

/-- Two instances can be equally prolonged through different sustaining causes. The time alone does not identify what the article calls the form of increase. -/
theorem even_equal_duration_can_leave_unsettled_whether_memory_or_intended_redress_sustains_anger
    {A T : Type} (bitter obstinate : A) (duration : A → T) (cause : A → Explanation)
    (sameTime : duration bitter = duration obstinate) (memory : cause bitter = .rememberedSorrow)
    (aim : cause obstinate = .refusalToRestBeforeRedress) :
    bitter ≠ obstinate ∧ ¬ (∀ a b, duration a = duration b → cause a = cause b) := by
  have distinct : cause bitter ≠ cause obstinate := by rw [memory, aim]; intro h; cases h
  exact ⟨fun eq => distinct (congrArg cause eq),
    duration_alone_cannot_distinguish_retained_sorrow_from_unyielding_insistence_on_redress duration cause bitter obstinate sameTime distinct⟩

/-- On Aquinas's proposed reconciliation a term can cover speed and a firm resolution. A quick onset occurs both with and without the latter property. -/
theorem a_name_covering_swift_arousal_and_fixed_resolution_need_not_give_them_the_same_extension :
    let named := fun quick fixed : Bool => quick || fixed
    (named true false = true ∧ named false true = true ∧ named true true = true) ∧
    (¬ (∀ q f, named q f = true → f = true)) ∧ ¬ (∀ q f, named q f = true → q = true) := by decide

/-- Gregory and the later Summa text distinguish inward anger, its expressive sign, and the harmful word. The implications run from completed insult to the previous stages. -/
theorem the_completed_insult_includes_two_earlier_stages_without_making_every_inward_anger_an_insult
    {A : Type} (silent finished : A) (inward expressive insult : A → Prop)
    (expression : ∀ a, expressive a → inward a) (injurious : ∀ a, insult a → expressive a)
    (unspoken : inward silent ∧ ¬ expressive silent) (completed : insult finished) :
    (inward finished ∧ expressive finished ∧ insult finished) ∧ (inward silent ∧ ¬ insult silent) ∧
    ¬ (∀ a, inward a → insult a) := by
  have stages := the_third_matthean_stage_of_anger_includes_the_inward_and_expressive_stages_in_aquinass_interpretation
    inward expressive insult expression injurious finished completed
  have absent := fun h : insult silent => unspoken.2 (injurious silent h)
  exact ⟨⟨stages.1, stages.2, completed⟩, ⟨unspoken.1, absent⟩, fun all => absent (all silent unspoken.1)⟩

/-- Fix a single redress as material object across the three descriptions. The subject's distinctive dispositions cannot all be read off that one object. This is the limit Cajetan places on the word species. -/
theorem one_object_of_redress_is_compatible_with_distinct_subject_side_differences
    {G : Type} (redress : G) :
    ∃ object : TransmittedDescription → G, (∀ d, object d = redress) ∧
    ¬ (∃ f : G → Explanation, ∀ d, f (object d) = intensifier d) := by
  refine ⟨fun _ => redress, fun _ => rfl, ?_⟩
  rintro ⟨f, all⟩
  have impossible : Explanation.easeOfArousal = Explanation.rememberedSorrow := (all .gall).symm.trans (all .settled)
  contradiction

/-- External manifestation and the cause of persistence divide episodes in different directions. Neither an interjection nor its absence identifies which tendency sustains the episode. -/
theorem the_same_outward_manifestation_can_accompany_two_inwardly_different_episodes
    {A S : Type} (stage : A → S) (disposition : A → Explanation) (first second : A)
    (same : stage first = stage second) (ca : disposition first = .rememberedSorrow)
    (cb : disposition second = .refusalToRestBeforeRedress) :
    ¬ (∃ interpret : S → Explanation, ∀ a, interpret (stage a) = disposition a) := by
  have distinct : disposition first ≠ disposition second := by rw [ca, cb]; intro h; cases h
  have no := classifying_two_episodes_by_their_stage_need_not_classify_them_by_the_disposition_that_explains_their_persistence
    stage disposition first second same distinct
  rintro ⟨interpret, all⟩
  exact no (fun a b e => (all a).symm.trans ((congrArg interpret e).trans (all b)))

end Aquinas.WhatIntensifiesAngerAndHowItIsExpressed

