import Scholasticism.Aquinas.TheGraceThatDisposesAPersonForDivineIndwelling

namespace Aquinas.Prima

/-- ST I. 43.4, arg. 1 From self-giving to self-sending. -/
theorem unqualified_identification_of_giving_and_sending_would_make_the_father_send_himself
    (Person : Type)
    (father creature : Person)
    (possesses : Person → Person → Prop)
    (givesTo : Person → Person → Person → Prop)
    (sends : Person → Person → Prop)
    (possession : possesses creature father)
    (freedom : ∀ c, possesses c father → givesTo father father c)
    (bridge : ∀ giver gift c, givesTo giver gift c → sends giver gift)
    : sends father father ∧ (∃ g c, givesTo g g c) := by
  have g := freedom _ possession
  exact ⟨bridge _ _ _ g,⟨father,creature,g⟩⟩

/-- ST I. 43.4, arg. 2 We will come and make our home. -/
theorem the_common_presence_named_in_john_implies_three_missions_only_if_indwelling_is_sufficient
    (Person : Type)
    (father son spirit : Person)
    (dwells sent : Person → Prop)
    (john : dwells father ∧ dwells son)
    (spiritDwells : dwells spirit)
    (sufficient : ∀ p, dwells p → sent p)
    : (sent father ∧ sent son ∧ sent spirit) ∧ ¬ (∀ p, dwells p → ¬ sent p) := by
  have f := sufficient _ john.1
  exact ⟨⟨f,sufficient _ john.2,sufficient _ spiritDwells⟩,fun exclude => exclude _ john.1 f⟩

/-- ST I. 43.4, arg. 3 The apparent exhaustion of exceptions. -/
theorem a_predicate_outside_the_lists_of_persons_and_notions_would_be_common_under_the_objectors_exhaustive_rule
    (Person Kind : Type)
    (father son : Person)
    (mission : Kind)
    (namesPerson namesParticularNotion : Kind → Prop)
    (applies : Kind → Person → Prop)
    (sonSent : applies mission son)
    (status : ¬ namesPerson mission ∧ ¬ namesParticularNotion mission)
    (uniform : ∀ t p q, ¬ namesPerson t → ¬ namesParticularNotion t → applies t p → applies t q)
    : applies mission father ∧ (∀ p, applies mission p) := by
  have h := fun p => uniform _ _ p status.1 status.2 sonSent
  exact ⟨h father,h⟩

/-- ST I. 43.4, s. c. Augustine’s observation about the wording. -/
theorem the_absence_of_a_text_sending_the_father_has_a_different_scope_from_a_claim_about_every_form_of_presence
    (Person Kind : Type)
    (father son spirit : Person)
    (textSends : Kind → Person → Prop)
    (untold : ∀ v, ¬ textSends v father)
    (sonsText : ∃ v, textSends v son)
    (spiritsText : ∃ v, textSends v spirit)
    : (¬ (∃ v, textSends v father) ∧ (∃ v, textSends v son)) ∧ father ≠ spirit := by
  obtain ⟨v,h⟩ := spiritsText
  exact ⟨⟨fun ⟨a,b⟩ => untold a b,sonsText⟩,fun e => untold _ (e.symm ▸ h)⟩

/-- ST I. 43.4, co. The personal condition in the definition. -/
theorem mission_is_restricted_to_the_son_and_spirit_by_the_personal_source_condition
    (Person : Type)
    (father son spirit : Person)
    (divine fromAnother sent : Person → Prop)
    (exhaustion : ∀ p, divine p → p = father ∨ p = son ∨ p = spirit)
    (origin : ∀ p, sent p → fromAnother p)
    (underived : ¬ fromAnother father)
    (proceeds : fromAnother son ∧ fromAnother spirit)
    : (¬ sent father ∧ son ≠ father ∧ spirit ≠ father) ∧ (∀ p, divine p → sent p → p = son ∨ p = spirit) := by
  have no := fun h => underived (origin _ h)
  refine ⟨⟨no,fun e => underived (e ▸ proceeds.1),fun e => underived (e ▸ proceeds.2)⟩,?_⟩
  intro p d s
  rcases exhaustion _ d with h | h | h
  · exact False.elim (no (h ▸ s))
  · exact Or.inl h
  · exact Or.inr h

/-- ST I. 43.4, ad 1 Two senses of being given. -/
theorem the_father_can_give_himself_freely_while_received_origin_excludes_his_being_given_in_the_authoritative_sense
    (Person : Type)
    (father creature : Person)
    (freeGift : Person → Person → Person → Prop)
    (source givesAsSource : Person → Person → Prop)
    (liberality : freeGift father father creature)
    (origin : ∀ p q, givesAsSource p q → source q p)
    (unbegotten : ∀ p, ¬ source father p)
    : (freeGift father father creature ∧ ¬ (∃ p, givesAsSource p father)) ∧ ¬ (∀ p q c, freeGift p q c → givesAsSource p q) := by
  have no := fun p h => unbegotten p (origin _ _ h)
  exact ⟨⟨liberality,fun ⟨p,h⟩ => no p h⟩,fun law => no father (law _ _ _ liberality)⟩

/-- ST I. 43.4, ad 2 The Father is known in time. -/
theorem the_fathers_indwelling_and_newly_being_known_leave_his_origin_condition_unsatisfied
    (Person : Type)
    (father : Person)
    (known fromAnother sent dwells givesGrace : Person → Prop)
    (manifest : known father)
    (underived : ¬ fromAnother father)
    (origin : ∀ p, sent p → fromAnother p)
    (effects : dwells father ∧ givesGrace father)
    : ((∃ p, known p ∧ ¬ sent p) ∧ dwells father ∧ givesGrace father) ∧ ¬ (∀ p, dwells p → sent p) := by
  have k := Lombard.being_made_known_is_insufficient_to_call_the_father_sent father known fromAnother sent manifest underived origin
  exact ⟨⟨k,effects⟩,fun all => underived (origin _ (all _ effects.1))⟩

/-- ST I. 43.4, ad 3 One condition common to two notions. -/
theorem including_origin_in_general_does_not_make_mission_the_name_of_one_special_notion
    (Kind : Type)
    (filiation procession : Kind)
    (fromAnother : Kind → Prop)
    (modes : fromAnother filiation ∧ fromAnother procession)
    (distinct : filiation ≠ procession)
    : (∃ x y, fromAnother x ∧ fromAnother y ∧ x ≠ y) ∧ ¬ (∀ x, fromAnother x → x = filiation) := the_general_account_of_origin_can_apply_to_both_birth_and_procession_without_becoming_a_third_private_property Kind filiation procession fromAnother modes distinct

end Aquinas.Prima
