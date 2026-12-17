import Scholasticism.Aquinas.TheActivePrincipleOfBegettingAndSpiration

namespace Aquinas.Prima

/-- ST I. 41.5, arg. 1 How the definition of active power enters. -/
theorem power_as_a_principle_of_another_person_would_be_wholly_relational_if_its_primary_referent_were_the_relation_of_being_a_principle
    (Kind : Type)
    (power relationOfOrigin : Kind)
    (isPrinciple relativeName : Kind → Prop)
    (activeDefinition : isPrinciple power)
    (sameReferent : ∀ x, isPrinciple x → x = relationOfOrigin)
    (notional : relativeName relationOfOrigin)
    : power = relationOfOrigin ∧ relativeName power := by
  have e := sameReferent _ activeDefinition
  exact ⟨e,e.symm ▸ notional⟩

/-- ST I. 41.5, arg. 2 Power and act. -/
theorem the_objection_transfers_a_relational_signification_from_act_to_power_through_identity_in_reality
    (Kind : Type)
    (power generation : Kind)
    (reference : Kind → Kind)
    (relativeMode : Kind → Prop)
    (sameness : reference power = reference generation)
    (relative : relativeMode generation)
    (transfer : ∀ x y, reference x = reference y → relativeMode y → relativeMode x)
    : relativeMode power ∧ relativeMode generation := ⟨transfer _ _ sameness relative,relative⟩

/-- ST I. 41.5, arg. 3 The problem of common predication. -/
theorem exclusivity_to_the_father_would_preclude_an_essential_meaning_if_the_whole_expression_were_an_unqualified_essential_name
    (Person Kind : Type)
    (father son : Person)
    (generationPower : Kind)
    (essential : Kind → Prop)
    (bears : Person → Kind → Prop)
    (predication : bears father generationPower ∧ ¬ bears son generationPower)
    (common : ∀ n, essential n → bears father n → bears son n)
    : ¬ essential generationPower ∧ father ≠ son := ⟨fun h => predication.2 (common _ h predication.1),fun e => predication.2 (e ▸ predication.1)⟩

/-- ST I. 41.5, s. c. A comparison of two constructions. -/
theorem the_comparison_with_willing_to_generate_supports_an_essential_head_despite_the_notional_complement
    (Kind : Type)
    (willHead powerHead actComplement : Kind)
    (sameConstruction : Kind → Kind → Prop)
    (essentialHead personalComplement : Kind → Prop)
    (willCase : essentialHead willHead)
    (parallelSyntax : sameConstruction willHead powerHead)
    (parallel : ∀ x y, sameConstruction x y → essentialHead x → essentialHead y)
    (complement : personalComplement actComplement)
    : essentialHead powerHead ∧ personalComplement actComplement := ⟨parallel _ _ parallelSyntax willCase,complement⟩

/-- ST I. 41.5, co. The form in which the offspring resembles its source. -/
theorem likeness_in_the_form_of_production_identifies_the_divine_nature_as_what_the_father_begets_by
    (Person Kind : Type)
    (father son : Person)
    (nature formOfProduction : Person → Kind)
    (begets : Person → Person → Prop)
    (birth : begets father son)
    (likeness : ∀ a c, begets a c → formOfProduction a = nature c)
    (shared : nature father = nature son)
    (noSelf : ∀ p, ¬ begets p p)
    : formOfProduction father = nature father ∧ formOfProduction father = nature son ∧ father ≠ son := by
  have h := likeness _ _ birth
  exact ⟨h.trans shared.symm,h,fun e => noSelf son (e ▸ birth)⟩

/-- ST I. 41.5, co. What individuates the agent. -/
theorem if_the_individual_mark_were_the_form_communicated_socrates_would_generate_socrates_and_the_father_a_father
    (Person Kind : Type)
    (socrates child father son : Person)
    (personalMark : Person → Kind)
    (begets : Person → Person → Prop)
    (births : begets socrates child ∧ begets father son)
    (distinct : socrates ≠ child ∧ father ≠ son)
    (individual : ∀ p q, personalMark p = personalMark q → p = q)
    : (personalMark socrates ≠ personalMark child ∧ personalMark father ≠ personalMark son) ∧ ¬ (∀ p q, begets p q → personalMark p = personalMark q) := by
  have a := fun h => distinct.1 (individual _ _ h)
  have b := fun h => distinct.2 (individual _ _ h)
  exact ⟨⟨a,b⟩,fun law => b (law _ _ births.2)⟩

/-- ST I. 41.5, co. What the phrase names directly. -/
theorem lombards_shared_natural_power_and_unshared_personal_role_rule_out_reading_power_to_generate_as_relational_only
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (power : Kind → Kind)
    (begets : Person → Person → Prop)
    (canBeFather canBeSon : Person → Prop)
    (birth : begets father son)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (noSelf : ∀ p, ¬ begets p p)
    (paternity : ∀ p, canBeFather p ↔ p = father)
    (filiation : ∀ p, canBeSon p ↔ p = son)
    : (power (nature father) = power (nature son) ∧ ¬ canBeFather son) ∧ (canBeSon son ∧ ¬ canBeSon father) := by
  have h := Lombard.the_same_natural_power_can_ground_distinct_personal_roles_without_an_exchange_of_fatherhood_and_sonship father son nature power begets canBeFather canBeSon birth naturalBirth noSelf paternity filiation
  exact ⟨⟨h.1,h.2.1.2⟩,h.2.2.1⟩

/-- ST I. 41.5, ad 1 Common in number and common in species. -/
theorem distinguishing_begetter_and_begotten_does_not_require_two_numerically_distinct_natures_by_which_the_begetter_generates
    (Person Kind : Type)
    (human child father son : Person)
    (nature species : Person → Kind)
    (humanCase : nature human ≠ nature child ∧ species human = species child)
    (divineCase : father ≠ son ∧ nature father = nature son)
    (sharedSpecies : species father = species son)
    : (∃ a b, species a = species b ∧ nature a ≠ nature b) ∧ ¬ (∀ a b, a ≠ b → species a = species b → nature a ≠ nature b) := ⟨⟨human,child,humanCase.2,humanCase.1⟩,fun law => law father son divineCase.1 sharedSpecies divineCase.2⟩

/-- ST I. 41.5, ad 2 Real identity and distinct accounts. -/
theorem identity_of_the_power_and_act_in_reality_fails_to_transfer_their_mode_of_signifying
    (Kind : Type)
    (powerWord actWord : Kind)
    (reference mode : Kind → Kind)
    (one : reference powerWord = reference actWord)
    (accounts : mode powerWord ≠ mode actWord)
    : powerWord ≠ actWord ∧ ¬ (∃ f : Kind → Kind, ∀ n, mode n = f (reference n)) := distinct_modes_of_signifying_the_same_order_require_neither_two_origins_nor_identity_of_the_expressions Kind powerWord actWord reference mode one accounts

/-- ST I. 41.5, ad 3 The scope of the indirect notion. -/
theorem a_common_head_and_a_restricted_modifier_yield_a_phrase_that_applies_only_to_the_father
    (Person : Type)
    (father son : Person)
    (divine hasPower paternal qualifiedPower : Person → Prop)
    (persons : divine father ∧ divine son ∧ father ≠ son)
    (common : ∀ p, divine p → hasPower p)
    (property : ∀ p, paternal p ↔ p = father)
    (composition : ∀ p, qualifiedPower p ↔ hasPower p ∧ paternal p)
    : (hasPower son ∧ ¬ qualifiedPower son) ∧ (∀ p, qualifiedPower p ↔ p = father) := by
  have atFather := (composition father).2 ⟨common _ persons.1,(property _).2 rfl⟩
  have who : ∀ p, qualifiedPower p → p = father := fun p h => (property p).1 ((composition p).1 h).2
  exact ⟨⟨common _ persons.2.1,fun h => persons.2.2 (who son h).symm⟩,fun p => ⟨who p,fun e => e.symm ▸ atFather⟩⟩

end Aquinas.Prima
