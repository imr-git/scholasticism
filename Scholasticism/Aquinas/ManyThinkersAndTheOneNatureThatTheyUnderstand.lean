import Scholasticism.Aquinas.TheActOfUnderstandingAndItsAttributionToThisPerson
import Scholasticism.Aquinas.ThePupilWhoHasYetToLearnGrammar

namespace Aquinas.Prima

/-- ST I. 76.2, arg. 1 Immateriality and numerical plurality. -/
theorem one_species_of_humans_would_force_one_intellect_under_a_universal_ban_on_numerically_many_immaterial_forms_of_one_kind
    (Person Kind : Type)
    (first second : Person)
    (intellect : Person → Kind)
    (species : Kind → Kind)
    (immaterial : Kind → Prop)
    (forms : immaterial (intellect first) ∧ immaterial (intellect second))
    (common : species (intellect first) = species (intellect second))
    (unicity : ∀ x y, immaterial x → immaterial y → species x = species y → x = y)
    : intellect first = intellect second ∧ species (intellect first) = species (intellect second) := by
  exact ⟨unicity _ _ forms.1 forms.2 common,common⟩

/-- ST I. 76.2, arg. 2 What would remain after bodily death. -/
theorem erasing_individual_souls_when_the_bodies_cease_would_erase_any_difference_of_retribution_grounded_in_them
    (Person Kind : Type)
    (first second : Person)
    (afterSoul result : Person → Kind)
    (bodilyDistinctionGone : Prop)
    (removed : bodilyDistinctionGone)
    (merger : bodilyDistinctionGone → afterSoul first = afterSoul second)
    (awards : result first ≠ result second)
    (dependence : ∀ x y, afterSoul x = afterSoul y → result x = result y)
    : False := by
  exact awards (dependence _ _ (merger removed))

/-- ST I. 76.2, arg. 3 The mode of the receiver. -/
theorem individual_knowers_exclude_universal_thought_only_if_the_recipient_individuates_the_content_in_the_material_sense
    (Kind : Type)
    (mind : Kind)
    (individual universal restricted : Kind → Prop)
    (ours : individual mind)
    (recipient : ∀ x, individual x → restricted x)
    (conflict : ∀ x, restricted x → ¬ universal x)
    : restricted mind ∧ ¬ universal mind := by
  have h := recipient _ ours
  exact ⟨h,conflict _ h⟩

/-- ST I. 76.2, arg. 4 The thing understood and its likeness. -/
theorem different_intellects_would_require_another_abstraction_if_each_knows_only_its_own_singular_representation
    (Person Kind : Type)
    (first second : Person)
    (sameObject : Prop)
    (token : Person → Kind)
    (needsAbstraction actual : Kind → Prop)
    (tokens : token first ≠ token second)
    (privacy : sameObject → token first = token second)
    (singular : ∀ x y, x ≠ y → needsAbstraction x)
    (potential : ∀ x, needsAbstraction x → ¬ actual x)
    : ¬ sameObject ∧ needsAbstraction (token first) ∧ ¬ actual (token first) := by
  have h := singular _ _ tokens
  exact ⟨fun o => tokens (privacy o),h,potential _ h⟩

/-- ST I. 76.2, arg. 5 The teacher’s teaching and the learner’s acquisition. -/
theorem treating_instruction_as_transfer_of_one_numerically_identical_science_would_require_a_shared_subject
    (Person Kind : Type)
    (teacher learner : Person)
    (science intellect : Person → Kind)
    (immediateGeneration : Prop)
    (inactive : ¬ immediateGeneration)
    (options : immediateGeneration ∨ science teacher = science learner)
    (subject : ∀ x y, science x = science y → intellect x = intellect y)
    : science teacher = science learner ∧ intellect teacher = intellect learner := by
  have h := options.resolve_left inactive
  exact ⟨h,subject _ _ h⟩

/-- ST I. 76.2, arg. 6 Augustine’s three answers to Evodius. -/
theorem augustines_case_of_simultaneous_happiness_and_misery_excludes_identifying_the_subjects_to_whom_these_belong
    (Kind : Type)
    (happy wretched : Kind)
    (blessed miserable : Kind → Prop)
    (first : blessed happy)
    (second : miserable wretched)
    (opposed : ∀ x, blessed x → ¬ miserable x)
    : happy ≠ wretched ∧ ¬ (∀ x y, blessed x → miserable y → x = y) := by
  have n : happy ≠ wretched := fun e => opposed _ first (e ▸ second)
  exact ⟨n,fun all => n (all _ _ first second)⟩

/-- ST I. 76.2, arg. 6 The step supplied by the objection. -/
theorem withholding_the_formula_many_only_does_not_select_one_numerically_shared_intellect_without_an_exhaustive_alternative
    (oneNumerical manyOnly oneAndMany : Prop)
    (quoted : ¬ manyOnly)
    (possible : oneAndMany)
    (distinction : oneAndMany → ¬ oneNumerical)
    : ¬ (oneNumerical ∨ manyOnly) ∧ oneAndMany := by
  exact ⟨fun h => h.elim (distinction possible) quoted,possible⟩

/-- ST I. 76.2, s. c. Universal and particular causes. -/
theorem the_correspondence_of_particular_causes_to_particular_effects_excludes_one_numeric_form_under_a_uniqueness_condition
    (Person Kind : Type)
    (first second : Person)
    (form : Person → Kind)
    (actualizes : Kind → Person → Prop)
    (animals : first ≠ second)
    (source : ∀ p, actualizes (form p) p)
    (single : ∀ f x y, actualizes f x → actualizes f y → x = y)
    : form first ≠ form second ∧ (∃ f g, actualizes f first ∧ actualizes g second ∧ f ≠ g) := by
  have n : form first ≠ form second := fun e => animals (single _ _ _ (source first) (e ▸ source second))
  exact ⟨n,⟨_,_,source _,source _,n⟩⟩

/-- ST I. 76.2, co. The first comparison, under the position attributed to Plato. -/
theorem if_a_person_is_identical_to_the_understanding_subject_then_distinct_people_cannot_share_that_same_subject
    (Kind : Type)
    (socrates plato : Kind)
    (intellect : Kind → Kind)
    (persons : socrates ≠ plato)
    (identification : ∀ p, p = intellect p)
    : intellect socrates ≠ intellect plato ∧ ¬ (∃ i, intellect socrates = i ∧ intellect plato = i) := by
  have n : intellect socrates ≠ intellect plato := fun e => persons ((identification _).trans (e.trans (identification _).symm))
  exact ⟨n,fun ⟨i,h,k⟩ => n (h.trans k.symm)⟩

/-- ST I. 76.2, co. The second comparison, under substantial form. -/
theorem forms_that_give_these_distinct_living_substances_their_own_existence_cannot_be_one_numeric_form_on_the_aristotelian_account
    (Person Kind : Type)
    (first second : Person)
    (form being : Person → Kind)
    (actOf : Kind → Kind)
    (different : being first ≠ being second)
    (communication : ∀ p, being p = actOf (form p))
    : form first ≠ form second ∧ ¬ (∃ f, ∀ p, form p = f) := by
  have n : form first ≠ form second := fun e => different ((communication _).trans ((congrArg actOf e).trans (communication _).symm))
  exact ⟨n,fun ⟨f,all⟩ => n ((all _).trans (all _).symm)⟩

/-- ST I. 76.2, co. Three models of principal and instrumental action. -/
theorem two_hands_one_rope_and_one_hammer_separate_the_counts_of_principal_agents_instruments_and_operations

    : ∃ principal : Nat → Nat, ∃ instrument : Nat → Nat, ∃ operation : Nat → Nat, (principal 0 = principal 1 ∧ instrument 0 ≠ instrument 1 ∧ operation 0 ≠ operation 1) ∧ (principal 2 ≠ principal 3 ∧ instrument 2 = instrument 3 ∧ operation 2 = operation 3) ∧ (principal 4 = principal 5 ∧ instrument 4 = instrument 5 ∧ operation 4 = operation 5) := by
  exact ⟨(fun n => if n = 2 then 1 else 0),(fun n => if n = 1 then 1 else 0),(fun n => if n = 1 then 1 else 0),by decide⟩

/-- ST I. 76.2, co. A common eye and the act of one intellect. -/
theorem a_common_subject_does_not_ground_distinct_personal_acts_of_thinking_the_same_object_when_thinking_uses_no_further_organ
    (Person Kind : Type)
    (socrates plato : Person)
    (intellect act : Person → Kind)
    (operation : Kind → Kind)
    (different : act socrates ≠ act plato)
    (personal : ∀ p, act p = operation (intellect p))
    : (socrates ≠ plato ∧ intellect socrates ≠ intellect plato) ∧ ¬ (∃ i, ∀ p, intellect p = i) := by
  have h := Aquinas.ThePupilWhoHasYetToLearnGrammar.personal_acts_grounded_in_their_proper_principles_exclude_a_numerically_identical_principle socrates plato intellect act operation different personal
  exact ⟨h,fun ⟨i,all⟩ => h.2 ((all _).trans (all _).symm)⟩

/-- ST I. 76.2, co. Different images in the proposed common intellect. -/
theorem two_images_of_stone_in_one_thinker_can_ground_the_same_one_abstraction_of_the_nature_of_stone
    (Kind : Type)
    (firstImage secondImage : Kind)
    (nature abstracted considers : Kind → Kind)
    (different : firstImage ≠ secondImage)
    (stones : nature firstImage = nature secondImage)
    (abstraction : ∀ x y, nature x = nature y → abstracted x = abstracted y)
    (ground : ∀ x y, abstracted x = abstracted y → considers x = considers y)
    : (firstImage ≠ secondImage ∧ abstracted firstImage = abstracted secondImage) ∧ considers firstImage = considers secondImage := by
  have h := abstraction _ _ stones
  exact ⟨⟨different,h⟩,ground _ _ h⟩

/-- ST I. 76.2, ad 1 Matter of which a thing consists and matter which it informs. -/
theorem an_immaterial_soul_can_be_the_form_of_distinct_matter_without_being_itself_formed_out_of_matter
    (Person Kind : Type)
    (first second angel : Person)
    (firstBody secondBody : Kind)
    (fromMatter : Person → Prop)
    (informs : Person → Kind → Prop)
    (immaterial : ¬ fromMatter first ∧ ¬ fromMatter angel)
    (people : informs first firstBody ∧ informs second secondBody)
    (bodies : firstBody ≠ secondBody)
    (each : ∀ p x y, informs p x → informs p y → x = y)
    (angelic : ∀ x, ¬ informs angel x)
    : (¬ fromMatter first ∧ first ≠ second ∧ first ≠ angel) ∧ ¬ (∀ p, ¬ fromMatter p → (∀ x, ¬ informs p x)) := by
  have d : first ≠ second := fun e => bodies (each _ _ _ people.1 (e ▸ people.2))
  exact ⟨⟨immaterial.1,d,fun e => angelic _ (e ▸ people.1)⟩,fun all => all _ immaterial.1 _ people.1⟩

/-- ST I. 76.2, ad 2 The persistence of acquired individuation. -/
theorem the_numerically_distinct_acts_of_being_of_two_souls_can_persist_after_their_respective_bodies_cease
    (Person Kind : Type)
    (first second : Person)
    (before after : Person → Kind)
    (livingBody : Person → Prop)
    (prior : before first ≠ before second)
    (sameBeing : ∀ p, after p = before p)
    (death : ¬ livingBody first ∧ ¬ livingBody second)
    : (¬ livingBody first ∧ ¬ livingBody second ∧ after first ≠ after second) ∧ ¬ (∃ x, ∀ p, after p = x) := by
  have n : after first ≠ after second := fun h => prior ((sameBeing _).symm.trans (h.trans (sameBeing _)))
  exact ⟨⟨death.1,death.2,n⟩,fun ⟨x,all⟩ => n ((all _).trans (all _).symm)⟩

/-- ST I. 76.2, ad 3 The individual knower and the universal content. -/
theorem an_individual_intellect_can_know_a_universal_through_an_individual_form_whose_content_omits_individuating_material_conditions
    (Person Kind : Type)
    (mind : Person)
    (species : Kind)
    (individualMind : Person → Prop)
    (individualForm abstracts : Kind → Prop)
    (knowsUniversal : Person → Kind → Prop)
    (knower : individualMind mind)
    (token : individualForm species ∧ abstracts species)
    (cognition : ∀ p f, abstracts f → knowsUniversal p f)
    : (individualMind mind ∧ individualForm species ∧ knowsUniversal mind species) ∧ ¬ (∀ p f, individualMind p → individualForm f → ¬ knowsUniversal p f) := by
  have h := cognition mind species token.2
  exact ⟨⟨knower,token.1,h⟩,fun all => all _ _ knower token.1 h⟩

/-- ST I. 76.2, ad 4 The means of knowing and the object known. -/
theorem two_distinct_intelligible_likenesses_can_refer_to_one_stone_just_as_two_seers_can_perceive_one_color
    (Person Kind : Type)
    (first second : Person)
    (stone : Kind)
    (likeness : Person → Kind)
    (represents : Kind → Kind → Prop)
    (knows : Person → Kind → Prop)
    (tokens : likeness first ≠ likeness second)
    (common : represents (likeness first) stone ∧ represents (likeness second) stone)
    (knowledge : ∀ p x, represents (likeness p) x → knows p x)
    : (knows first stone ∧ knows second stone) ∧ ¬ (∀ p q x, knows p x → knows q x → likeness p = likeness q) := by
  have h := knowledge _ _ common.1
  have k := knowledge _ _ common.2
  exact ⟨⟨h,k⟩,fun all => tokens (all _ _ _ h k)⟩

/-- ST I. 76.2, ad 4 The Aristotelian and Platonic readings of the object. -/
theorem what_is_present_in_the_sensible_thing_can_be_intellectually_considered_without_its_mode_of_individuation
    (Kind : Type)
    (nature : Kind)
    (outside thought : Kind)
    (presents : Kind → Kind → Prop)
    (asSingular : Kind → Prop)
    (shared : presents outside nature ∧ presents thought nature)
    (mode : asSingular outside ∧ ¬ asSingular thought)
    : (presents outside nature ∧ presents thought nature ∧ outside ≠ thought) ∧ ¬ (∀ x y, presents x nature → presents y nature → (asSingular x ↔ asSingular y)) := by
  exact ⟨⟨shared.1,shared.2,fun e => mode.2 (e ▸ mode.1)⟩,fun all => mode.2 ((all _ _ shared.1 shared.2).1 mode.1)⟩

/-- ST I. 76.2, ad 5 An acquired science in the learner. -/
theorem the_initial_difference_between_teacher_and_pupil_requires_more_than_one_common_intrinsic_bearer_of_their_science
    (Person Kind : Type)
    (teacher pupil : Person)
    (subject : Person → Kind)
    (grammar learnedLater : Person → Prop)
    (master : grammar teacher)
    (beginner : ¬ grammar pupil)
    (instruction : learnedLater pupil)
    (common : subject teacher = subject pupil)
    : (grammar teacher ∧ learnedLater pupil) ∧ ¬ (∃ bears : Kind → Prop, ∀ p, grammar p ↔ bears (subject p)) := by
  have h := Aquinas.ThePupilWhoHasYetToLearnGrammar.knowing_grammar_and_needing_to_learn_it_cannot_be_distinguished_by_one_common_subject_alone subject grammar teacher pupil master beginner common
  exact ⟨⟨master,instruction⟩,h⟩

/-- ST I. 76.2, ad 6 Aquinas’s specific interpretation of Augustine. -/
theorem unity_in_the_account_of_a_species_leaves_room_for_the_distinct_subjects_of_happiness_and_misery
    (Person Kind : Type)
    (first second : Person)
    (species : Person → Kind)
    (blessed miserable : Person → Prop)
    (sameNature : species first = species second)
    (difference : blessed first ∧ miserable second)
    (opposed : ∀ p, blessed p → ¬ miserable p)
    : (species first = species second ∧ first ≠ second) ∧ ¬ (∀ x y, species x = species y → x = y) := by
  have n : first ≠ second := fun e => opposed _ difference.1 (e ▸ difference.2)
  exact ⟨⟨sameNature,n⟩,fun all => n (all _ _ sameNature)⟩

end Aquinas.Prima
