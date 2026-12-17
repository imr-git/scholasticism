import Scholasticism.Aquinas.TheSuccessorOfEveryCountAndTheDifferenceBetweenVisionAndComprehension

namespace Aquinas.Prima

/-- ST I. 86.3, arg. 1 Which intellectual excellence is in question. -/
theorem reserving_demonstration_and_its_principles_for_what_cannot_be_otherwise_does_not_exclude_practical_intellectual_judgment
    (Matter : Type)
    (choice : Matter)
    (demonstrable deliberable fixed intellectual : Matter → Prop)
    (science : ∀ x, demonstrable x → fixed x)
    (practice : deliberable choice ∧ ¬ fixed choice)
    (rational : ∀ x, deliberable x → intellectual x)
    : (intellectual choice ∧ ¬ demonstrable choice) ∧ ¬ (∀ x, intellectual x → fixed x) := by
  have h := rational _ practice.1
  exact ⟨⟨h,fun proofCase => practice.2 (science _ proofCase)⟩,fun all => practice.2 (all _ h)⟩

/-- ST I. 86.3, arg. 2 Time in an occurrence and in its account. -/
theorem a_rule_used_without_a_time_index_can_hold_at_two_times_while_the_event_changes_between_them
    (Time : Type)
    (early late : Time)
    (runs moves : Time → Prop)
    (change : runs early ∧ ¬ runs late)
    (formRule : ∀ t, runs t → moves t)
    : (moves early ∧ early ≠ late) ∧ ((runs early → moves early) ∧ (runs late → moves late)) := by
  exact ⟨⟨formRule _ change.1,fun e => change.2 (e ▸ change.1)⟩,formRule _,formRule _⟩

/-- ST I. 86.3, s. c. Moral and natural science. -/
theorem the_study_of_deliberate_actions_and_of_generated_bodies_provides_two_kinds_of_intellectual_inquiry_into_contingent_subjects
    (Field Subject : Type)
    (morals natural : Field)
    (deed organism : Subject)
    (studies : Field → Subject → Prop)
    (science intellectual : Field → Prop)
    (contingent : Subject → Prop)
    (branches : science morals ∧ science natural)
    (subjects : studies morals deed ∧ studies natural organism)
    (variation : contingent deed ∧ contingent organism)
    (seat : ∀ f, science f → intellectual f)
    : (intellectual morals ∧ intellectual natural) ∧ (∃ f x, intellectual f ∧ studies f x ∧ contingent x) ∧ ¬ (∀ f x, intellectual f → studies f x → ¬ contingent x) := by
  have hm := seat _ branches.1
  have hn := seat _ branches.2
  exact ⟨⟨hm,hn⟩,⟨natural,organism,hn,subjects.2,variation.2⟩,fun all => all _ _ hm subjects.1 variation.1⟩

/-- ST I. 86.3, co. The necessary consequence of a contingent act. -/
theorem every_case_of_running_involves_motion_although_socrates_can_rest_and_can_move_without_running
    (State : Type)
    (race rest walk : State)
    (runs moves : State → Prop)
    (racing : runs race)
    (resting : ¬ runs rest)
    (formal : ∀ s, runs s → moves s)
    (walking : moves walk ∧ ¬ runs walk)
    : (moves race ∧ ¬ (∀ s, runs s)) ∧ (∀ s, runs s → moves s) ∧ ¬ (∀ s, moves s → runs s) := by
  have exampleCase := a_contingent_run_can_have_a_necessary_consequence State runs moves race rest racing resting formal
  exact ⟨exampleCase,formal,fun all => walking.2 (all _ walking.1)⟩

/-- ST I. 86.3, co. The object of science under two descriptions. -/
theorem one_intellectual_inquiry_can_have_a_contingent_subject_and_a_necessary_universal_explanation
    (Thing : Type)
    (episode rule : Thing)
    (investigated explainedByForm varies necessary : Thing → Prop)
    (objects : investigated episode ∧ investigated rule)
    (eventCase : varies episode)
    (principleCase : explainedByForm rule)
    (formal : ∀ x, explainedByForm x → necessary x)
    (opposition : ∀ x, varies x → ¬ necessary x)
    : (investigated episode ∧ ¬ necessary episode) ∧ (investigated rule ∧ necessary rule) ∧ episode ≠ rule := by
  have e := opposition _ eventCase
  have r := formal _ principleCase
  exact ⟨⟨objects.1,e⟩,⟨objects.2,r⟩,fun h => e (h.symm ▸ r)⟩

end Aquinas.Prima
