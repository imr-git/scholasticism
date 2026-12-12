import Scholasticism.Aquinas.ManyThinkersAndTheOneNatureThatTheyUnderstand

namespace Aquinas.Prima

/-- ST I. 76.3, arg. 1 The extension of mortality to human sensation. -/
theorem opposed_verdicts_about_corruptibility_distinguish_two_principles_if_both_verdicts_are_applied_to_the_principles_in_this_human
    (Kind : Type)
    (sensing thinking : Kind)
    (corruptible : Kind → Prop)
    (sensitive : corruptible sensing)
    (intellectual : ¬ corruptible thinking)
    : sensing ≠ thinking ∧ (∃ x y, corruptible x ∧ ¬ corruptible y) := by
  exact ⟨fun e => intellectual (e ▸ sensitive),⟨sensing,thinking,sensitive,intellectual⟩⟩

/-- ST I. 76.3, arg. 2 Human, horse and lion. -/
theorem moving_the_corruptibility_of_two_forms_to_the_genera_of_the_animated_wholes_would_split_the_genus_animal
    (Person Kind : Type)
    (human horse : Person)
    (soul genus : Person → Kind)
    (mortal : Kind → Prop)
    (difference : ¬ mortal (soul human) ∧ mortal (soul horse))
    (animal : genus human = genus horse)
    (transfer : ∀ x y, genus x = genus y → (mortal (soul x) ↔ mortal (soul y)))
    : False := by
  exact difference.1 ((transfer _ _ animal).2 difference.2)

/-- ST I. 76.3, arg. 3 Aristotle on the sequence of animal development. -/
theorem developmental_priority_would_require_two_simultaneous_souls_only_if_the_earlier_sensitive_principle_were_retained_alongside_the_later_intellectual_one
    (Person Kind : Type)
    (earlier later : Kind)
    (sensitive intellectual : Person)
    (present : Person → Kind → Prop)
    (intellective : Person → Prop)
    (early : present sensitive earlier ∧ ¬ intellective sensitive)
    (laterMind : present intellectual later ∧ intellective intellectual)
    (retained : present sensitive later)
    : (sensitive ≠ intellectual ∧ present sensitive earlier) ∧ present sensitive later ∧ present intellectual later := by
  exact ⟨⟨fun e => early.2 (e ▸ laterMind.2),early.1⟩,retained,laterMind.1⟩

/-- ST I. 76.3, arg. 4 Different sources for genus and specific difference. -/
theorem a_logical_genus_and_difference_would_require_two_substantial_principles_if_every_such_pair_were_matters_and_forms_in_the_thing
    (Kind : Type)
    (animal rational : Kind)
    (supplies : Kind → Kind)
    (logicallyPrior realSubstrate : Kind → Kind → Prop)
    (definition : logicallyPrior animal rational)
    (transfer : ∀ x y, logicallyPrior x y → realSubstrate (supplies x) (supplies y))
    (distinct : ∀ x y, realSubstrate x y → x ≠ y)
    : realSubstrate (supplies animal) (supplies rational) ∧ supplies animal ≠ supplies rational := by
  have h := transfer _ _ definition
  exact ⟨h,distinct _ _ h⟩

/-- ST I. 76.3, s. c. The testimony on animation and self-government. -/
theorem gennadiuss_one_soul_performs_the_two_offices_assigned_to_two_principles_in_the_position_he_reports
    (Kind : Type)
    (soul : Kind)
    (animates governs chooses : Kind → Prop)
    (person : animates soul ∧ governs soul)
    (freedom : ∀ x, governs x → chooses x)
    : (animates soul ∧ governs soul ∧ chooses soul) ∧ ¬ (∀ x y, animates x → governs y → x ≠ y) := by
  exact ⟨⟨person.1,person.2,freedom _ person.2⟩,fun all => all _ _ person.1 person.2 rfl⟩

/-- ST I. 76.3, co. The organs in the account attributed to Plato. -/
theorem a_thoracic_spirited_power_and_bodily_craving_are_located_differently_in_the_timaeus
    (Person Kind : Type)
    (spirited craving : Person)
    (chest lower : Kind)
    (located : Person → Kind)
    (associatedWithLiver : Person → Prop)
    (upper : located spirited = chest)
    (appetite : located craving = lower ∧ associatedWithLiver craving)
    (regions : chest ≠ lower)
    : (spirited ≠ craving ∧ located craving ≠ chest) ∧ associatedWithLiver craving := by
  have d : located spirited ≠ located craving := fun e => regions (upper.symm.trans (e.trans appetite.1))
  exact ⟨⟨fun e => d (congrArg located e),fun h => regions (h.symm.trans appetite.1)⟩,appetite.2⟩

/-- ST I. 76.3, co. The divided animal in On the Soul. -/
theorem the_survival_of_sensation_and_appetite_in_each_divided_part_refutes_an_exclusive_bodily_location_for_either_operation
    (Kind : Type)
    (left right : Kind)
    (senses desires : Kind → Prop)
    (distinct : left ≠ right)
    (surviving : senses left ∧ senses right)
    (sequence : ∀ p, senses p → desires p)
    : (senses left ∧ desires left ∧ senses right ∧ desires right) ∧ ¬ (∀ p, senses p → p = left) := by
  exact ⟨⟨surviving.1,sequence _ surviving.1,surviving.2,sequence _ surviving.2⟩,fun all => distinct (all _ surviving.2).symm⟩

/-- ST I. 76.3, co. Mover and substantial form. -/
theorem two_movers_can_move_one_body_even_where_two_principles_of_substantial_unity_cannot_be_assigned_to_it
    (Person Kind : Type)
    (body : Person)
    (first second : Kind)
    (moves constitutes : Kind → Person → Prop)
    (motors : moves first body ∧ moves second body)
    (distinct : first ≠ second)
    (unity : ∀ f g p, constitutes f p → constitutes g p → f = g)
    : (moves first body ∧ moves second body) ∧ ¬ (constitutes first body ∧ constitutes second body) := by
  exact ⟨motors,fun h => distinct (unity _ _ _ h.1 h.2)⟩

/-- ST I. 76.3, co. The three modes of predication. -/
theorem animal_in_the_definition_of_human_rules_out_both_an_accidental_pairing_and_the_reverse_order_of_essential_predication
    (Kind : Type)
    (human animal : Kind)
    (inDefinition : Kind → Kind → Prop)
    (accidental separate : Prop)
    (genus : inDefinition animal human ∧ ¬ inDefinition human animal)
    (essential : ¬ accidental)
    (alternatives : separate → accidental ∨ inDefinition human animal)
    : ¬ separate ∧ (inDefinition animal human ∧ ¬ inDefinition human animal) := by
  exact ⟨fun h => (alternatives h).elim essential genus.2,genus⟩

/-- ST I. 76.3, co. Competing operations. -/
theorem interference_between_intense_operations_supports_one_subject_only_if_independent_principles_cannot_interfere_in_that_way
    (Person Kind : Type)
    (first second : Kind)
    (subject : Kind → Person)
    (impedes : Kind → Kind → Prop)
    (crowding : impedes first second)
    (independent : ∀ x y, subject x ≠ subject y → ¬ impedes x y)
    : subject first = subject second ∧ ¬ (∀ x y, impedes x y → subject x ≠ subject y) := by
  classical
  have h : subject first = subject second := by
    by_contra n
    exact independent _ _ n crowding
  exact ⟨h,fun all => all _ _ crowding h⟩

/-- ST I. 76.3, co. The comparison with numbers and figures. -/
theorem the_intellectual_souls_ability_to_supply_both_subordinate_grades_of_operation_transfers_through_the_sensitive_grade
    (Person Kind : Type)
    (mind sense growth : Person)
    (exercises : Person → Kind → Prop)
    (containsPower : Person → Person → Prop)
    (animal : containsPower mind sense)
    (plant : containsPower sense growth)
    (retention : ∀ x y f, containsPower x y → exercises y f → exercises x f)
    : (∀ f, exercises sense f → exercises mind f) ∧ (∀ f, exercises growth f → exercises mind f) := by
  exact one_intellective_soul_suffices_for_lower_vital_powers Person Kind mind sense growth exercises containsPower animal plant retention

/-- ST I. 76.3, ad 1 When sensing accompanies intellect. -/
theorem being_sensitive_alone_and_being_sensitive_with_intellect_have_different_implications_for_the_souls_natural_continuance
    (Kind : Type)
    (brute human : Kind)
    (sensitive thinks mortal : Kind → Prop)
    (souls : sensitive brute ∧ sensitive human)
    (modes : ¬ thinks brute ∧ thinks human)
    (animal : ∀ x, sensitive x → ¬ thinks x → mortal x)
    (intellect : ∀ x, thinks x → ¬ mortal x)
    : (mortal brute ∧ ¬ mortal human) ∧ ¬ (∀ x, sensitive x → mortal x) ∧ ¬ (∀ x, sensitive x → ¬ mortal x) := by
  have h := animal _ souls.1 modes.1
  have n := intellect _ modes.2
  exact ⟨⟨h,n⟩,fun all => n (all _ souls.2),fun all => all _ souls.1 h⟩

/-- ST I. 76.3, ad 2 Form and the whole animal. -/
theorem a_difference_in_mortality_of_forms_leaves_both_animated_composites_mortal_members_of_one_animal_genus
    (Person Kind : Type)
    (human horse : Person)
    (genus soul : Person → Kind)
    (mortal : Person → Prop)
    (soulPerishes : Kind → Prop)
    (animals : genus human = genus horse)
    (bodies : mortal human ∧ mortal horse)
    (forms : ¬ soulPerishes (soul human) ∧ soulPerishes (soul horse))
    : (genus human = genus horse ∧ mortal human ∧ mortal horse) ∧ ¬ (∀ x y, genus x = genus y → (soulPerishes (soul x) ↔ soulPerishes (soul y))) := by
  exact ⟨⟨animals,bodies⟩,fun all => forms.1 ((all _ _ animals).2 forms.2)⟩

/-- ST I. 76.3, ad 3 The succession assumed in the reply. -/
theorem successive_sensitive_and_intellectual_principles_do_not_imply_two_concurrent_souls_in_the_mature_human
    (Person Kind : Type)
    (early later : Kind)
    (sensitive intellective : Person)
    (present : Person → Kind → Prop)
    (senses thinks : Person → Prop)
    (first : present sensitive early ∧ ¬ thinks sensitive)
    (replacement : ¬ present sensitive later ∧ present intellective later)
    (endowments : senses intellective ∧ thinks intellective)
    : (early ≠ later ∧ sensitive ≠ intellective) ∧ (senses intellective ∧ thinks intellective) ∧ ¬ (present sensitive later ∧ present intellective later) := by
  exact ⟨⟨fun e => replacement.1 (e ▸ first.1),fun e => first.2 (e ▸ endowments.2)⟩,endowments,fun h => replacement.1 h.1⟩

/-- ST I. 76.3, ad 4 The intentions of reason and the natural principle. -/
theorem the_generic_and_specific_accounts_can_be_separated_in_definition_while_one_source_supplies_both_powers
    (Person Kind : Type)
    (soul : Person)
    (sensing thinking : Kind)
    (supplies : Person → Kind → Prop)
    (inGenus : Kind → Prop)
    (powers : supplies soul sensing ∧ supplies soul thinking)
    (definition : inGenus sensing ∧ ¬ inGenus thinking)
    : (sensing ≠ thinking ∧ supplies soul sensing ∧ supplies soul thinking) ∧ ¬ (∀ p x y, supplies p x → supplies p y → x = y) := by
  have d : sensing ≠ thinking := fun e => definition.2 (e ▸ definition.1)
  exact ⟨⟨d,powers⟩,fun all => d (all _ _ _ powers.1 powers.2)⟩

end Aquinas.Prima
