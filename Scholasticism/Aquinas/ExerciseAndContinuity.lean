import Scholasticism.Aquinas.ParticipationAndAttainment

namespace Aquinas.ExerciseAndContinuity

/-- I-II.3.2 arg. 1 and ad 1. Romans 6 gives eternal life as end.
    John 17 identifies the knowing by which this life is exercised.
    In a subject who lives without that knowledge the predicates diverge. -/
theorem johannine_knowledge_distinguishes_eternal_life_from_bare_living {P : Type}
    (living eternal knows : P → Prop) (john : ∀ p, eternal p ↔ knows p)
    (humanLife : ∃ p, living p ∧ ¬ knows p) :
    (∀ p, eternal p → knows p) ∧ ∃ p, living p ∧ ¬ eternal p := by
  obtain ⟨p, alive, ignorant⟩ := humanLife
  exact ⟨fun q h => (john q).mp h, p, alive, fun h => ignorant ((john p).mp h)⟩

/-- I-II.3.2 arg. 2, s.c. and ad 2. A description of the state
    in Boethius leaves open the means by which its subject has it.
    Aristotle's specification supplies that means. -/
theorem the_description_of_a_perfect_state_can_be_realized_by_virtuous_exercise {P A : Type}
    (happy perfectState : P → Prop) (exercises : P → A → Prop) (perfectVirtue : A → Prop)
    (description : ∀ p, happy p ↔ perfectState p)
    (realization : ∀ p, happy p ↔ ∃ a, exercises p a ∧ perfectVirtue a) :
    ∀ p, perfectState p ↔ ∃ a, exercises p a ∧ perfectVirtue a :=
  fun p => (description p).symm.trans (realization p)

/-- I-II.3.2 arg. 3 and ad 3. The operation must perfect the
    agent. A transitive operation perfects an external patient in the
    relevant respect, whereas an immanent act can perfect its agent. -/
theorem an_operation_in_its_agent_survives_the_objection_from_external_effects {A P : Type}
    (agent subjectPerfected : A → P) (essential : A → Prop) (external inward : A)
    (required : ∀ a, essential a → subjectPerfected a = agent a)
    (transitive : subjectPerfected external ≠ agent external)
    (immanent : subjectPerfected inward = agent inward) :
    ¬ essential external ∧ ¬ (∀ a, subjectPerfected a ≠ agent a) :=
  ⟨fun h => transitive (required _ h), fun all => all inward immanent⟩

/-- I-II.3.2 co. First act enables exercise and leaves it possible
    that the subject has yet to exercise. Use the earlier second-act
    argument once the division has been made at the level of attainment. -/
theorem a_last_perfection_in_act_reaches_exercise_under_the_form_operation_division {G : Type}
    (form exercise stillPotential ultimate : G → Prop) (g : G)
    (division : form g ∨ exercise g) (firstAct : ∀ x, form x → stillPotential x)
    (fulfilled : ultimate g) (complete : ∀ x, ultimate x → ¬ stillPotential x) :
    exercise g ∧ ¬ form g :=
  ⟨Aquinas.MoralAttainment.operation_as_second_act form exercise stillPotential ultimate g
    division firstAct fulfilled complete, fun h => complete g fulfilled (firstAct g h)⟩

/-- I-II.3.2 arg. 4–6, ad 4 and the joint ad 5–6. A single
    uninterrupted exercise occupies every moment between two of its
    moments. Interruption distinguishes the two tokens of operation. -/
theorem interruption_separates_two_episodes_of_the_same_kind_of_exercise {E : Type}
    (active : E → Nat → Prop) (first second : E) (before pause after : Nat)
    (left : before < pause) (right : pause < after)
    (interval : ∀ e i j k, i < j → j < k → active e i → active e k → active e j)
    (early : active first before) (late : active second after) (breakAt : ¬ active first pause) :
    first ≠ second ∧ ¬ (∀ t, active first t) := by
  constructor
  · intro same
    subst second
    exact breakAt (interval _ _ _ _ left right early late)
  · exact fun all => breakAt (all pause)

/-- I-II.3.2 ad 4–6. The promise of angel-like life contributes a
    premise about the future human state. Essential divine beatitude
    provides no such temporal premise for a human subject. -/
theorem the_promise_of_angelic_continuity_answers_the_objection_from_present_interruptions {E : Type}
    (present future : E → Nat → Prop) (joined : E → Prop)
    (now : ∀ e, joined e → ∃ t, ¬ present e t)
    (promise : ∃ e, joined e ∧ ∀ t, future e t) :
    (¬ ∃ e, joined e ∧ ∀ t, present e t) ∧
      ∃ e, joined e ∧ (∀ t, future e t) ∧ ∃ t, ¬ present e t := by
  obtain ⟨e, unionWithGod, forever⟩ := promise
  exact ⟨fun ⟨x, h, continuous⟩ => (now x h).elim (fun t gap => gap (continuous t)),
    e, unionWithGod, forever, now e unionWithGod⟩

/-- I-II.3.2 ad 4–6. Readiness and ordering one's rest to exercise
    explain quasi-continuity in the present life. The middle time in
    this finite pattern witnesses a real cessation of actual exercise. -/
theorem a_rest_ordered_to_exercise_can_preserve_readiness_across_an_actual_break :
    ∃ active ready restForExercise : Nat → Prop, active 0 ∧ ¬ active 1 ∧ active 2 ∧
      (∀ t, ready t) ∧ (∀ t, ¬ active t → restForExercise t) ∧ ¬ (∀ t, active t) := by
  refine ⟨fun t => t ≠ 1, fun _ => True, fun t => t = 1, by decide, by decide,
    by decide, fun _ => True.intro, ?_, ?_⟩
  · intro t h
    exact Classical.byContradiction h
  · exact fun h => h 1 rfl

/-- I-II.3.2 ad 4. The comparison concerns the extent of unified
    exercise. The premises compare two courses under that criterion;
    no universal comparison of individuals is assumed. -/
theorem extending_unified_exercise_can_increase_present_participation {L : Type}
    (practical contemplative : L) (unified : L → Nat → Prop) (greater : L → L → Prop)
    (inclusion : ∀ t, unified practical t → unified contemplative t)
    (additional : ∃ t, unified contemplative t ∧ ¬ unified practical t)
    (criterion : ∀ a b, (∀ t, unified a t → unified b t) →
      (∃ t, unified b t ∧ ¬ unified a t) → greater b a) :
    greater contemplative practical ∧ practical ≠ contemplative := by
  refine ⟨criterion _ _ inclusion additional, ?_⟩
  obtain ⟨t, one, many⟩ := additional
  exact fun eq => many (eq ▸ one)

/-- I-II.3.2 arg. 1–4. Each exclusion needs incompatibility in
    one sense of life, state, inherence or endurance. This is the
    common inference made explicit before Aquinas examines its minor. -/
theorem a_description_excludes_operation_only_given_the_objectors_incompatibility {G : Type}
    (last : G) (described operation : G → Prop) (description : described last)
    (exclusive : ∀ x, described x → ¬ operation x) : ¬ operation last :=
  exclusive _ description

/-- I-II.3.2 arg. 5. The plurality objection needs the extra step
    identifying each distinct operation with the person's one happiness. -/
theorem plurality_excludes_identifying_every_exercise_with_one_happiness {G : Type}
    (one first second : G) (exercise : G → Prop) (a : exercise first) (b : exercise second)
    (several : first ≠ second) : ¬ (∀ x, exercise x → x = one) :=
  fun all => several ((all _ a).trans (all _ b).symm)

/-- I-II.3.2 ad 4. God's self-enjoyment and the angel's union with
    a distinct object are two ways everlasting beatitude is predicated. -/
theorem divine_self_enjoyment_and_angelic_union_admit_different_accounts_of_the_act {G : Type}
    (god divineAct angelAct : G) (enjoys : G → G → Prop) (created : G → Prop)
    (identity : divineAct = god) (divine : enjoys divineAct god) (angelic : enjoys angelAct god)
    (received : created angelAct) (source : ¬ created god) :
    enjoys god god ∧ enjoys angelAct god ∧ angelAct ≠ divineAct := by
  exact ⟨identity ▸ divine, angelic, fun same => source (same.trans identity ▸ received)⟩

end Aquinas.ExerciseAndContinuity
