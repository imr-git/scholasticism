import Scholasticism.Aquinas.TheFiveBrothersAndTheFourGroundsOfIndividualKnowledge

namespace Aquinas.Prima

/-- ST I. 89.5, arg. 1 The referent of Paul’s prediction. -/
theorem pauls_cessation_of_what_is_partial_does_not_by_itself_identify_the_habit_as_that_which_ceases
    (Item : Type)
    (partialAct habit : Item)
    (passes retained : Item → Prop)
    (apostle : passes partialAct)
    (continuing : retained habit)
    (opposition : ∀ x, retained x → ¬ passes x)
    : partialAct ≠ habit ∧ ¬ (passes partialAct → passes habit) := by
  have h := opposition _ continuing
  exact ⟨fun eq => h (eq ▸ apostle),fun law => h (law apostle)⟩

/-- ST I. 89.5, arg. 2 Two persons with unequal learning. -/
theorem the_educational_advantage_of_a_less_virtuous_person_reverses_the_order_of_glory_only_if_the_comparison_transfers
    (Person : Type)
    (scholar better : Person)
    (virtue learning : Person → Nat)
    (moral : virtue scholar < virtue better)
    (science : learning better < learning scholar)
    : scholar ≠ better ∧ ¬ (∀ x y, learning x < learning y → virtue x ≤ virtue y) := by
  exact ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ moral),fun law => by have order := law _ _ science; omega⟩

/-- ST I. 89.5, arg. 3 The claim of duplication. -/
theorem excluding_two_forms_of_one_kind_in_one_subject_requires_the_acquired_and_received_forms_to_have_the_same_kind
    (Form Subject Kind : Type)
    (acquired given : Form)
    (bearer : Form → Subject)
    (kindOf : Form → Kind)
    (sameBearer : bearer acquired = bearer given)
    (distinction : kindOf acquired ≠ kindOf given)
    : (bearer acquired = bearer given ∧ acquired ≠ given) ∧ ¬ (bearer acquired = bearer given ∧ kindOf acquired = kindOf given) := by
  exact ⟨⟨sameBearer,fun eq => distinction (congrArg kindOf eq)⟩,fun caseBoth => distinction caseBoth.2⟩

/-- ST I. 89.5, arg. 4 A severe illness and the change of death. -/
theorem a_more_extensive_change_in_the_body_need_not_destroy_a_disposition_residing_in_an_incorruptible_subject
    (Change : Type)
    (illness death : Change)
    (bodilySeverity : Change → Nat)
    (impairsSense destroysIntellectualHabit : Change → Prop)
    (comparison : bodilySeverity illness < bodilySeverity death)
    (observed : impairsSense illness)
    (limitCase : ¬ destroysIntellectualHabit death)
    : ¬ (∀ x y, bodilySeverity x < bodilySeverity y → impairsSense x → destroysIntellectualHabit y) := by
  exact fun law => limitCase (law _ _ comparison observed)

/-- ST I. 89.5, s. c. Jerome invites Paulinus to study Scripture. -/
theorem jeromes_invitation_to_learn_what_endures_requires_only_some_enduring_learning_for_its_practical_force
    (Subject : Type)
    (scripture bodilySkill : Subject)
    (learned persists : Subject → Prop)
    (learning : learned scripture ∧ learned bodilySkill)
    (readings : persists scripture ∧ ¬ persists bodilySkill)
    : (∃ x, learned x ∧ persists x) ∧ ¬ (∀ x, learned x → persists x) ∧ scripture ≠ bodilySkill := by
  exact ⟨⟨scripture,learning.1,readings.1⟩,fun all => readings.2 (all _ learning.2),fun eq => readings.2 (eq ▸ readings.1)⟩

/-- ST I. 89.5, co. Where intellectual study leaves its effects. -/
theorem practice_can_dispose_both_the_intellect_and_the_image_using_faculties_without_making_their_fates_identical
    (Component : Type)
    (intellectual sensory : Component)
    (trained remains bodily : Component → Prop)
    (practice : trained intellectual ∧ trained sensory)
    (body : bodily sensory)
    (lost : ∀ c, bodily c → ¬ remains c)
    (retention : remains intellectual)
    : (trained intellectual ∧ remains intellectual) ∧ (trained sensory ∧ ¬ remains sensory) ∧ intellectual ≠ sensory := by
  have no := lost _ body
  exact ⟨⟨practice.1,retention⟩,⟨practice.2,no⟩,fun eq => no (eq ▸ retention)⟩

/-- ST I. 89.5, co. The two ways a form can cease. -/
theorem the_lack_of_a_contrary_and_the_survival_of_the_intellectual_subject_exclude_both_ways_of_losing_the_habit
    (Component : Type)
    (science : Component)
    (inIntellect subjectLost contrary lost : Component → Prop)
    (intellectual : inIntellect science)
    (survives : ∀ c, inIntellect c → ¬ subjectLost c)
    (exhaustive : ∀ c, lost c → subjectLost c ∨ contrary c)
    (noOpposite : ¬ contrary science)
    : ¬ subjectLost science ∧ ¬ contrary science ∧ ¬ lost science := by
  exact ⟨survives _ intellectual,noOpposite,the_intellectual_component_of_science_survives_separation Component science inIntellect subjectLost contrary lost intellectual survives exhaustive noOpposite⟩

/-- ST I. 89.5, co. Concept, judgment and contrary. -/
theorem false_reasoning_can_overturn_a_true_judgment_without_providing_a_contrary_to_a_simply_apprehended_essence
    (Stage : Type)
    (before after : Stage)
    (graspsTerms assentsTruth assentsOpposite : Stage → Prop)
    (terms : graspsTerms before ∧ graspsTerms after)
    (initial : assentsTruth before)
    (deception : assentsOpposite after)
    (conflict : ∀ t, assentsOpposite t → ¬ assentsTruth t)
    : (assentsTruth before ∧ ¬ assentsTruth after) ∧ graspsTerms after ∧ ¬ (∀ t, graspsTerms t → assentsTruth t) := by
  have no := conflict _ deception
  exact ⟨⟨initial,no⟩,terms.2,fun law => no (law _ terms.2)⟩

/-- ST I. 89.5, ad 1 Now I know in part. -/
theorem the_transition_from_partial_to_fuller_exercise_can_leave_a_disposition_present_on_both_occasions
    (Stage : Type)
    (now thenState : Stage)
    (hasHabit partialAct : Stage → Prop)
    (continuity : hasHabit now ∧ hasHabit thenState)
    (exercise : partialAct now ∧ ¬ partialAct thenState)
    : (hasHabit thenState ∧ ¬ partialAct thenState) ∧ now ≠ thenState ∧ ¬ (∀ t, hasHabit t → partialAct t) := by
  exact ⟨⟨continuity.2,exercise.2⟩,fun eq => exercise.2 (eq ▸ exercise.1),fun law => exercise.2 (law _ continuity.2)⟩

/-- ST I. 89.5, ad 2 The comparison with bodily height. -/
theorem being_taller_or_more_learned_in_one_discipline_can_leave_the_more_virtuous_person_higher_in_a_different_respect
    (Person : Type)
    (first second : Person)
    (height science principal : Person → Nat)
    (stature : height second < height first)
    (learning : science second < science first)
    (dignity : principal first < principal second)
    : ¬ (∀ x y, height x < height y → principal x ≤ principal y) ∧ ¬ (∀ x y, science x < science y → principal x ≤ principal y) := by
  exact ⟨fun law => by have h := law _ _ stature; omega,fun law => by have h := law _ _ learning; omega⟩

/-- ST I. 89.5, ad 3 The ratio of the two sciences. -/
theorem two_sources_of_knowledge_can_concern_the_same_object_without_being_sciences_of_one_account
    (Form Object Route : Type)
    (acquired given : Form)
    (object : Form → Object)
    (mode : Form → Route)
    (same : object acquired = object given)
    (different : mode acquired ≠ mode given)
    : acquired ≠ given ∧ ¬ (∀ x y, object x = object y → mode x = mode y) := by
  exact ⟨fun eq => different (congrArg mode eq),fun all => different (all _ _ same)⟩

/-- ST I. 89.5, ad 4 Restricting the medical example. -/
theorem the_known_vulnerability_of_the_sensory_assistance_to_illness_does_not_locate_the_formal_habit_in_that_organ
    (Stage : Type)
    (illness : Stage)
    (intellectualHabit sensoryReady canExercise : Stage → Prop)
    (retained : intellectualHabit illness)
    (impairment : ¬ sensoryReady illness)
    (needs : ∀ t, canExercise t → sensoryReady t)
    : (intellectualHabit illness ∧ ¬ canExercise illness) ∧ ¬ (∀ t, intellectualHabit t → canExercise t) := by
  have blocked := fun h => impairment (needs _ h)
  exact ⟨⟨retained,blocked⟩,fun law => blocked (law _ retained)⟩

end Aquinas.Prima
