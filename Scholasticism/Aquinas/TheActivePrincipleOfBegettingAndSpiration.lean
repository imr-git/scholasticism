import Scholasticism.Aquinas.BirthFromTheFatherAndTheSensesOfFrom

namespace Aquinas.Prima

/-- ST I. 41.4, arg. 1 What counts as an active power. -/
theorem excluding_personal_production_as_making_and_passive_potency_exhausts_the_objectors_division_only_if_every_active_power_makes
    (Kind : Type)
    (generative : Kind)
    (power activePower passivePower makes : Kind → Prop)
    (split : ∀ k, power k → activePower k ∨ passivePower k)
    (activeRule : ∀ k, activePower k → makes k)
    (exclusions : ¬ passivePower generative ∧ ¬ makes generative)
    : ¬ power generative ∧ ¬ activePower generative := by
  have no := fun h => exclusions.2 (activeRule _ h)
  exact ⟨fun h => (split _ h).elim no exclusions.1,no⟩

/-- ST I. 41.4, arg. 2 What sort of possible. -/
theorem a_power_whose_object_must_be_contingent_could_not_be_a_power_toward_a_necessary_person
    (Person : Type)
    (son : Person)
    (necessary contingent objectOfPower : Person → Prop)
    (divine : necessary son)
    (exclusion : ∀ p, necessary p → ¬ contingent p)
    (domain : ∀ p, objectOfPower p → contingent p)
    : ¬ contingent son ∧ ¬ objectOfPower son := by
  have h := exclusion _ divine
  exact ⟨h,fun j => h (domain _ j)⟩

/-- ST I. 41.4, arg. 3 An act and what proceeds in its mode. -/
theorem the_exclusion_of_power_relative_to_simple_understanding_and_willing_reaches_the_two_origins_only_via_a_rule_of_transfer
    (Kind : Type)
    (understanding willing birth procession : Kind)
    (inMode : Kind → Kind → Prop)
    (hasPower : Kind → Prop)
    (modes : inMode birth understanding ∧ inMode procession willing)
    (restrictions : ¬ hasPower understanding ∧ ¬ hasPower willing)
    (transfer : ∀ x m, inMode x m → ¬ hasPower m → ¬ hasPower x)
    : ¬ hasPower birth ∧ ¬ hasPower procession := ⟨transfer _ _ modes.1 restrictions.1,transfer _ _ modes.2 restrictions.2⟩

/-- ST I. 41.4, s. c. The question put to Maximinus. -/
theorem augustines_dilemma_excludes_both_inability_and_unwillingness_to_give_the_son_equality
    (Person : Type)
    (father son : Person)
    (couldGive givesEqual : Person → Person → Prop)
    (weak envious : Person → Prop)
    (inability : ¬ couldGive father son → weak father)
    (withholding : couldGive father son → ¬ givesEqual father son → envious father)
    (perfection : ¬ weak father ∧ ¬ envious father)
    : couldGive father son ∧ givesEqual father son := by
  classical
  have can : couldGive father son := Classical.byContradiction (fun h => perfection.1 (inability h))
  exact ⟨can,Classical.byContradiction (fun h => perfection.2 (withholding can h))⟩

/-- ST I. 41.4, co. What an agent acts by. -/
theorem the_three_assignments_of_a_principle_of_action_give_the_father_generative_power_and_both_sources_spirative_power
    (Person Kind : Type)
    (father son : Person)
    (generation spiration : Kind)
    (performs holdsPower : Person → Kind → Prop)
    (grounds : Kind → Person → Kind → Prop)
    (acts : performs father generation ∧ performs father spiration ∧ performs son spiration)
    (bySomething : ∀ p a, performs p a → (∃ g, grounds g p a))
    (powerRule : ∀ g p a, grounds g p a → holdsPower p a)
    : holdsPower father generation ∧ holdsPower father spiration ∧ holdsPower son spiration := by
  have give : ∀ p a, performs p a → holdsPower p a := by
    intro p a h
    obtain ⟨g,e⟩ := bySomething p a h
    exact powerRule g p a e
  exact ⟨give _ _ acts.1,give _ _ acts.2.1,give _ _ acts.2.2⟩

/-- ST I. 41.4, co. One subject, two explanatory relations. -/
theorem the_ground_of_common_spiration_can_be_one_while_the_fathers_ground_as_begetter_differs
    (Person Kind : Type)
    (father son spirit : Person)
    (paternity filiation spiration : Kind)
    (bears : Person → Kind → Prop)
    (ground : Person → Person → Kind)
    (privateNames : ¬ bears son paternity ∧ ¬ bears father filiation)
    (shared : bears father spiration ∧ bears son spiration)
    (generation : ground father son = paternity)
    (procession : ground father spirit = spiration ∧ ground son spirit = spiration)
    : ground father son ≠ ground father spirit ∧ ground father spirit = ground son spirit := (the_common_spiration_and_the_private_paternity_supply_different_grounds_for_the_same_subject_to_be_principle Person Kind father son spirit paternity filiation spiration bears ground privateNames shared generation procession).1

/-- ST I. 41.4, ad 1 The one who proceeds. -/
theorem an_unmade_person_proceeding_from_another_breaks_the_rule_that_every_term_of_an_active_power_is_made
    (Person : Type)
    (father son : Person)
    (givesOrigin activeToward : Person → Person → Prop)
    (made : Person → Prop)
    (birth : givesOrigin father son)
    (unmade : ¬ made son)
    (activeRule : ∀ a b, givesOrigin a b → activeToward a b)
    : (activeToward father son ∧ ¬ made son) ∧ ¬ (∀ a b, activeToward a b → made b) := by
  have h := activeRule _ _ birth
  exact ⟨⟨h,unmade⟩,fun law => unmade (law _ _ h)⟩

/-- ST I. 41.4, ad 2 Possible in two senses. -/
theorem an_invariant_divine_birth_is_possible_in_the_inclusive_sense_and_excludes_the_alternative_required_for_contingency
    (Kind : Type)
    (actualState : Kind)
    (admitted godExists sonIsBegotten : Kind → Prop)
    (actuality : admitted actualState)
    (necessity : ∀ t, admitted t → godExists t ∧ sonIsBegotten t)
    : ((∃ t, admitted t ∧ godExists t) ∧ (∃ t, admitted t ∧ sonIsBegotten t)) ∧ ¬ (∃ t, admitted t ∧ ¬ sonIsBegotten t) := by
  have h := necessity _ actuality
  exact ⟨⟨⟨_,actuality,h.1⟩,⟨_,actuality,h.2⟩⟩,fun ⟨s,ok,no⟩ => no (necessity _ ok).2⟩

/-- ST I. 41.4, ad 3 Real and conceptual distinction. -/
theorem a_real_terminus_can_differ_by_person_or_by_essence_while_the_simple_divine_action_is_only_conceptually_distinguished_from_its_agent
    (Kind : Type)
    (creation generation understanding willing : Kind)
    (otherEssence otherPerson distinctTerm powerInProperSense : Kind → Prop)
    (cases : otherEssence creation ∧ otherPerson generation)
    (terminus : ∀ a, otherEssence a ∨ otherPerson a → distinctTerm a)
    (means : ∀ a, powerInProperSense a ↔ distinctTerm a)
    (noFurther : ¬ distinctTerm understanding ∧ ¬ distinctTerm willing)
    : (powerInProperSense creation ∧ powerInProperSense generation) ∧ ¬ powerInProperSense understanding ∧ ¬ powerInProperSense willing := by
  exact ⟨⟨(means _).2 (terminus _ (Or.inl cases.1)),(means _).2 (terminus _ (Or.inr cases.2))⟩,fun h => noFurther.1 ((means _).1 h),fun h => noFurther.2 ((means _).1 h)⟩

end Aquinas.Prima
