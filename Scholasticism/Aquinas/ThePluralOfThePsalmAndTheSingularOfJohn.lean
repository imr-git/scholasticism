import Scholasticism.Lombard.RemissionAndVisitationArguments
import Scholasticism.Aquinas.TheInfantsDispositionAndTheLossOfHarmony

namespace Aquinas.ThePluralOfThePsalmAndTheSingularOfJohn

/-- I-II.82.2, arg. 1. The objection reads the plural in Psalm 50:7 as naming numerically different sins in which the child was conceived, then characterizes both as original. -/
theorem the_plural_of_psalm_fifty_yields_two_inherited_faults_only_when_two_referents_and_their_status_at_conception_are_both_established
    {F : Type}
    (first second : F)
    (atConception inherited : F → Prop)
    (grammar : first ≠ second ∧ atConception first ∧ atConception second)
    (rule : ∀ f, atConception f → inherited f) :
    ∃ f g, inherited f ∧ inherited g ∧ f ≠ g := ⟨first,second,rule _ grammar.2.1,rule _ grammar.2.2,grammar.1⟩

/-- I-II.82.2, ad 1. Lombard contrasts a singular expression about serpents with the plural naming the one calf. Aquinas cites the plural of Matthew 2:20 and independently offers plurality of potential consequences, deformities or affected powers. -/
theorem the_plural_witnesses_in_the_psalm_and_in_matthew_do_not_by_grammatical_number_alone_establish_several_numerically_distinct_inherited_faults
    {U F : Type}
    (serpent gods : U)
    (first second calf : F)
    (plural : U → Prop)
    (refers : U → F → Prop)
    (singular : ¬ plural serpent)
    (snakeOne : refers serpent first)
    (snakeTwo : refers serpent second)
    (several : first ≠ second)
    (pluralForm : plural gods)
    (calfAlone : ∀ x, refers gods x ↔ x = calf) :
    (plural gods ∧ (∀ x, refers gods x → x = calf)) ∧ ¬ (∀ u, plural u → ∃ x y, refers u x ∧ refers u y ∧ x ≠ y) := by
  have r := Lombard.grammatical_number_alone_does_not_determine_the_number_of_things_signified serpent gods first second calf plural refers singular snakeOne snakeTwo several pluralForm calfAlone
  exact ⟨⟨pluralForm,fun x => (calfAlone x).mp⟩,r.2⟩

/-- I-II.82.2, arg. 2. The objection argues from opposite potential sins to different habits using the premise that a single habit directly determines toward one. -/
theorem opposed_inclinations_require_different_directing_habits_only_under_the_rule_about_direct_formal_inclination
    {H : Type}
    (one other : H)
    (inclinesFirst inclinesOpposite : H → Prop)
    (first : inclinesFirst one)
    (opposite : inclinesOpposite other)
    (directRule : ∀ h, inclinesFirst h → ¬ inclinesOpposite h) :
    one ≠ other := by
  intro e
  exact directRule _ first (e ▸ opposite)

/-- I-II.82.2, ad 2. Aquinas compares contrary movements of elements when a mixed body loses its harmony. Loss of one bond can allow powers with already different tendencies to move apart. -/
theorem one_removed_restraint_can_release_two_powers_to_move_in_opposed_directions_without_being_a_form_that_directly_inclines_to_both
    {P D : Type}
    (one other : P)
    (up down : D)
    (tends released : P → D → Prop)
    (bondGone : Prop)
    (opposed : up ≠ down)
    (powers : tends one up ∧ tends other down)
    (dissolution : bondGone)
    (release : ∀ p d, bondGone → tends p d → released p d) :
    (released one up ∧ released other down) ∧ ¬ (∀ p q a b, released p a → released q b → a = b) := by
  have h := release _ _ dissolution powers.1
  have k := release _ _ dissolution powers.2
  exact ⟨⟨h,k⟩,fun all => opposed (all _ _ _ _ h k)⟩

/-- I-II.82.2, arg. 3. The objection treats distinct parts as independent subjects and applies the principle that a numerically single fault has a single subject. -/
theorem different_affected_powers_require_different_faults_if_each_power_is_the_primary_subject_of_the_fault_affecting_it
    {P F : Type}
    (will appetite : P)
    (one other : F)
    (subject : F → P)
    (different : will ≠ appetite)
    (attribution : subject one = will ∧ subject other = appetite) :
    one ≠ other := by
  intro e
  exact different (attribution.1.symm.trans ((congrArg subject e).trans attribution.2))

/-- I-II.82.2, ad 3. The reply compares a fever burdening different organs with one disorder of the powers as parts of a single whole. The primary bearer of the condition remains the person. -/
theorem one_fever_with_one_bearer_can_affect_distinct_parts_and_so_refutes_the_inference_from_many_affected_parts_to_many_faults
    {W P D : Type}
    (patient : W)
    (first second : P)
    (fever : D)
    (bearer : D → W)
    (burdens : D → P → Prop)
    (owner : bearer fever = patient)
    (effects : burdens fever first ∧ burdens fever second)
    (parts : first ≠ second) :
    (∃ d, bearer d = patient ∧ burdens d first ∧ burdens d second) ∧ ¬ (∀ d p q, burdens d p → burdens d q → p = q) := ⟨⟨fever,owner,effects⟩,fun all => parts (all _ _ _ effects.1 effects.2)⟩

/-- I-II.82.2, s. c.. John 1:29 has the singular in the Summa. The Rusch text and its marginal heading have a plural. Its explanatory sentence distinguishes the original common fault from the sins added in individuals, and attributes remission of both to grace. -/
theorem the_gloss_on_the_lambs_remission_distinguishes_one_common_fault_and_additional_personal_faults_under_the_scope_of_the_same_grace
    {F : Type}
    (original added : F)
    (common personal remitted : F → Prop)
    (gloss : common original ∧ personal added)
    (distinct : ∀ f, personal f → ¬ common f)
    (grace : ∀ f, common f ∨ personal f → remitted f) :
    (remitted original ∧ remitted added ∧ original ≠ added) ∧ ¬ (∀ f, remitted f → common f) := by
  have n := distinct _ gloss.2
  have h := grace _ (Or.inr gloss.2)
  exact ⟨⟨grace _ (Or.inl gloss.1),h,fun e => n (e ▸ gloss.1)⟩,fun all => n (all _ h)⟩

/-- I-II.82.2, co.. The determination takes the common first principle as the explanation of unity by proportion. It then distinguishes the unity of the cause specifying the disorder from the individual subject of an instance. -/
theorem one_specific_cause_and_several_bearers_allow_one_condition_per_person_and_numerically_distinct_instances_across_persons
    {P C F : Type}
    (a b : P)
    (cause : F → C)
    (bearer : F → P)
    (first second : F)
    (persons : a ≠ b)
    (owners : bearer first = a ∧ bearer second = b)
    (common : cause first = cause second)
    (individuation : ∀ x y, cause x = cause y → bearer x = bearer y → x = y) :
    (cause first = cause second ∧ first ≠ second) ∧ (∀ f, cause f = cause first → bearer f = a → f = first) := by
  have d : first ≠ second := fun e => persons (owners.1.symm.trans ((congrArg bearer e).trans owners.2))
  exact ⟨⟨common,d⟩,fun f h k => individuation _ _ h (k.trans owners.1.symm)⟩

end Aquinas.ThePluralOfThePsalmAndTheSingularOfJohn
