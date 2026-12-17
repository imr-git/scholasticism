import Scholasticism.Aquinas.TheNamingOfAnimalsAndTheTwoReadingsOfTheirFood

namespace Aquinas.Prima

/-- ST I. 96.2, arg. 1 An argument from the greater power. -/
theorem the_limit_on_an_angels_immediate_command_of_matter_also_limits_the_lower_human_power_under_the_stated_comparison
    (Change : Type)
    (alteration : Change)
    (humanCan holyAngelCan : Change → Prop)
    (upper : ¬ holyAngelCan alteration)
    (comparison : ∀ e, humanCan e → holyAngelCan e)
    : ¬ humanCan alteration ∧ ¬ (∀ e, humanCan e) := by
  have n := fun h => upper (comparison _ h)
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 96.2, arg. 2 Plant life within a rational animal. -/
theorem nutrition_growth_and_generation_can_operate_in_a_rational_subject_without_being_acts_under_its_command
    (Activity : Type)
    (nutrition growth generation : Activity)
    (vegetative commanded : Activity → Prop)
    (powers : vegetative nutrition ∧ vegetative growth ∧ vegetative generation)
    (automatic : ∀ f, vegetative f → ¬ commanded f)
    : (¬ commanded nutrition ∧ ¬ commanded growth ∧ ¬ commanded generation) ∧ ¬ (∀ f, vegetative f → commanded f) := by
  exact ⟨⟨automatic _ powers.1,automatic _ powers.2.1,automatic _ powers.2.2⟩,fun all => automatic _ powers.1 (all _ powers.1)⟩

/-- ST I. 96.2, arg. 3 The sun’s course. -/
theorem use_of_the_suns_regular_course_is_available_without_power_to_reverse_it
    (Body : Type)
    (sun : Body)
    (useful altersAtWill divinePowerRequired : Body → Prop)
    (use : useful sun)
    (heaven : divinePowerRequired sun)
    (dependence : ∀ b, divinePowerRequired b → ¬ altersAtWill b)
    : (useful sun ∧ ¬ altersAtWill sun) ∧ ¬ (∀ b, useful b → altersAtWill b) := by
  have n := dependence _ heaven
  exact ⟨⟨use,n⟩,fun all => n (all _ use)⟩

/-- ST I. 96.2, s. c. The range of the word all. -/
theorem the_enumeration_of_earthly_recipients_in_genesis_can_be_universal_in_its_range_and_leave_angels_outside_it
    (Being : Type)
    (angel beast : Being)
    (image withinGrant : Being → Prop)
    (instances : image angel ∧ ¬ image beast)
    (application : ∀ x, withinGrant x ↔ ¬ image x)
    : (withinGrant beast ∧ ¬ withinGrant angel) ∧ ¬ (∀ x, withinGrant x) := by
  have n := fun h => (application angel).1 h instances.1
  exact ⟨⟨(application beast).2 instances.2,n⟩,fun all => n (all _)⟩

/-- ST I. 96.2, co. Four comparisons with human powers. -/
theorem sharing_sensation_with_an_animal_and_life_with_a_tree_gives_command_of_the_first_and_use_of_the_second_only_under_separate_rules
    (Being : Type)
    (animal plant : Being)
    (sensitive vegetative commandable usable : Being → Prop)
    (living : sensitive animal)
    (tree : vegetative plant)
    (rule : ∀ x, sensitive x → commandable x)
    (aid : ∀ x, vegetative x → usable x)
    (limit : ∀ x, vegetative x → ¬ commandable x)
    : (commandable animal ∧ usable plant ∧ ¬ commandable plant) ∧ animal ≠ plant ∧ ¬ (∀ x, usable x → commandable x) := by
  have h := use_and_command_are_different_modes_of_dominion Being animal plant sensitive vegetative commandable usable living tree rule aid limit
  exact ⟨h,fun e => h.2.2 (e ▸ h.1),fun all => h.2.2 (all _ h.2.1)⟩

/-- ST I. 96.2, ad arg. The single reply to three objections. -/
theorem the_three_objections_exclude_nutritive_commands_and_arbitrary_material_or_celestial_change_without_excluding_use
    (Being : Type)
    (matter plant heaven : Being)
    (usable mutableAtWill obeysWord : Being → Prop)
    (allowed : usable matter ∧ usable plant ∧ usable heaven)
    (limits : ¬ mutableAtWill matter ∧ ¬ obeysWord plant ∧ ¬ mutableAtWill heaven)
    : (usable matter ∧ ¬ mutableAtWill matter) ∧ (usable plant ∧ ¬ obeysWord plant) ∧ (usable heaven ∧ ¬ mutableAtWill heaven) ∧ ¬ (∀ x, usable x → mutableAtWill x) := by
  exact ⟨⟨allowed.1,limits.1⟩,⟨allowed.2.1,limits.2.1⟩,⟨allowed.2.2,limits.2.2⟩,fun all => limits.1 (all _ allowed.1)⟩

end Aquinas.Prima
