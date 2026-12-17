import Scholasticism.Aquinas.Creation

namespace Aquinas.Prima

/-- ST I.47.1. Diversity in the representation of goodness. -/
theorem complementary_creatures_and_diverse_perfections
    (E F : Type)
    (creature : E → Prop)
    (manifest : E → F → Prop)
    (dueInWhole : F → Prop)
    (inadequacy : ∀ x, creature x → ∃ f, dueInWhole f ∧ ¬ manifest x f)
    (completeness : ∀ f, dueInWhole f → ∃ y, creature y ∧ manifest y f)
    : ∀ x, creature x → ∃ y f, creature y ∧ y ≠ x ∧ manifest y f ∧ ¬ manifest x f := by
  intro x hx
  obtain ⟨f, due, missing⟩ := inadequacy x hx
  obtain ⟨y, hy, represents⟩ := completeness f due
  exact ⟨y, f, hy, fun eq => missing (eq ▸ represents), represents, missing⟩

/-- ST I.47.2. Different grades of created goodness. -/
theorem formal_diversity_entails_unequal_grades
    (E F G : Type)
    (a b : E)
    (kind : E → F)
    (grade : E → G)
    (exceeds : G → G → Prop)
    (forms : kind a ≠ kind b)
    (ranked : ∀ x y, kind x ≠ kind y → exceeds (grade x) (grade y) ∨ exceeds (grade y) (grade x))
    (strict : ∀ g, ¬ exceeds g g)
    : grade a ≠ grade b := by
  intro same
  rcases ranked a b forms with higher | lower
  · exact strict (grade b) (same ▸ higher)
  · exact strict (grade b) (same ▸ lower)

/-- ST I.47.3. Unity of the world by unity of order. -/
theorem an_ordered_totality_is_one_world
    (E F : Type)
    (created : E → Prop)
    (worldOf : E → F)
    (orderedTogether : E → E → Prop)
    (origin : ∀ x y, created x → created y → orderedTogether x y)
    (unity : ∀ x y, orderedTogether x y → worldOf x = worldOf y)
    : ∀ x y, created x → created y → worldOf x = worldOf y := fun x y hx hy => unity x y (origin x y hx hy)

/-- ST I.48.1. Evil and positive nature. -/
theorem evil_as_such_is_not_a_positive_nature
    (E : Type)
    (nature good evilAsSuch : E → Prop)
    (being : ∀ x, nature x → good x)
    (opposition : ∀ x, evilAsSuch x → ¬ good x)
    : ∀ x, evilAsSuch x → ¬ nature x := fun x h n => opposition x h (being x n)

/-- ST I.48.2. Actual privation in the world. -/
theorem a_defect_in_a_due_good_is_an_actual_evil
    (E F : Type)
    (liable : E → Prop)
    (due has : E → F → Prop)
    (evilIn : E → F → Prop)
    (degrees : ∃ x, liable x)
    (failure : ∀ x, liable x → ∃ y f, due y f ∧ ¬ has y f)
    (privation : ∀ y f, due y f → ¬ has y f → evilIn y f)
    : ∃ y f, evilIn y f := by
  obtain ⟨x, vulnerable⟩ := degrees
  obtain ⟨y, f, expected, missing⟩ := failure x vulnerable
  exact ⟨y, f, privation y f expected missing⟩

/-- ST I.48.3. A deprivation requires a subject. -/
theorem the_subject_of_a_privation_is_good_in_a_respect
    (E F : Type)
    (evilIn dueCapacity : E → F → Prop)
    (goodSubject : E → Prop)
    (privation : ∀ x f, evilIn x f → dueCapacity x f)
    (receptivity : ∀ x f, dueCapacity x f → goodSubject x)
    : ∀ x f, evilIn x f → goodSubject x := fun x f lack => receptivity x f (privation x f lack)

/-- ST I.48.4. The good removed and the good supporting the privation. -/
theorem the_underlying_good_persists_while_privation_remains
    (E F : Type)
    (lacks retains : E → F → Prop)
    (due root : F)
    (privation : E → Prop)
    (opposite : ∀ x, privation x → lacks x due)
    (subject : ∀ x, privation x → retains x root)
    (exclusion : ∀ x f, lacks x f → ¬ retains x f)
    : ∀ x, privation x → ¬ retains x due ∧ retains x root := fun x h => ⟨exclusion x due (opposite x h), subject x h⟩

/-- ST I.48.5. Fault and penalty. -/
theorem fault_or_penalty_in_voluntary_beings
    (E : Type)
    (evilInVoluntary missingIntegrity wrongOperation penalty fault : E → Prop)
    (division : ∀ x, evilInVoluntary x → missingIntegrity x ∨ wrongOperation x)
    (involuntaryLoss : ∀ x, missingIntegrity x → evilInVoluntary x → penalty x)
    (responsibility : ∀ x, wrongOperation x → evilInVoluntary x → fault x)
    : ∀ x, evilInVoluntary x → penalty x ∨ fault x := by
  intro x h
  rcases division x h with loss | act
  · exact Or.inl (involuntaryLoss x loss h)
  · exact Or.inr (responsibility x act h)

/-- ST I.48.6. Why fault has more of the character of evil. -/
theorem fault_opposes_the_uncreated_good_in_itself
    (E : Type)
    (fault penalty : E)
    (opposesUncreated harmsParticipant : E → Prop)
    (worse : E → E → Prop)
    (moral : opposesUncreated fault)
    (suffering : harmsParticipant penalty)
    (measure : ∀ x y, opposesUncreated x → harmsParticipant y → worse x y)
    : worse fault penalty := measure fault penalty moral suffering

/-- ST I.49.1. A good agency can occasion a loss. -/
theorem the_incidental_cause_of_a_contrary_loss
    (E F : Type)
    (agent : E)
    (positive contrary : F)
    (produces removes : E → F → Prop)
    (incompatible : F → F → Prop)
    (action : produces agent positive)
    (exclusion : incompatible positive contrary)
    (consequence : ∀ a f g, produces a f → incompatible f g → removes a g)
    : produces agent positive ∧ removes agent contrary := ⟨action, consequence agent positive contrary action exclusion⟩

/-- ST I.49.2. Fault and penalty have different causal accounts. -/
theorem failure_of_action_and_just_penalty
    (E F : Type)
    (god : E)
    (fault penalty : F)
    (causesAsFault ordersPenalty : E → F → Prop)
    (deficient justOrder : E → Prop)
    (badOperation : ∀ a, causesAsFault a fault → deficient a)
    (perfection : ¬ deficient god)
    (justice : justOrder god)
    (penaltyRule : ∀ a, justOrder a → ordersPenalty a penalty)
    : ¬ causesAsFault god fault ∧ ordersPenalty god penalty := ⟨fun f => perfection (badOperation god f), penaltyRule god justice⟩

/-- ST I.49.3. No first principle evil by essence. -/
theorem no_first_evil_by_essence
    (E : Type)
    (isBeing firstEvil good : E → Prop)
    (first : ∀ x, firstEvil x → isBeing x)
    (convertible : ∀ x, isBeing x → good x)
    (pureEvil : ∀ x, firstEvil x → ¬ good x)
    : ¬ ∃ x, firstEvil x := by
  intro source
  obtain ⟨x, evil⟩ := source
  exact pureEvil x evil (convertible x (first x evil))

end Aquinas.Prima
