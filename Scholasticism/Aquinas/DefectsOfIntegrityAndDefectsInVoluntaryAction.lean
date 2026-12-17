import Scholasticism.Lombard.GrowthAndTemptationArguments
import Scholasticism.Aquinas.TheValueOfHealthAndTheTwoJudgmentsInIsaiah

namespace Aquinas.Prima

/-- ST I. 48.5, arg. 1 Is dependence on a creator a defect. -/
theorem classifying_the_lack_of_self_conservation_as_an_evil_would_give_an_instance_outside_both_fault_and_penalty
    (Person : Type)
    (creature : Person)
    (selfSustaining evil fault penalty : Person → Prop)
    (dependent : ¬ selfSustaining creature)
    (rule : ∀ p, ¬ selfSustaining p → evil p)
    (neutral : ¬ fault creature ∧ ¬ penalty creature)
    : evil creature ∧ ¬ (∀ p, evil p → fault p ∨ penalty p) := by
  have e := rule _ dependent
  exact ⟨e,fun all => (all _ e).elim neutral.1 neutral.2⟩

/-- ST I. 48.5, arg. 2 The loss suffered by a nonrational subject. -/
theorem the_corruption_of_a_nonrational_subject_refutes_an_unrestricted_division_of_all_evil_into_fault_and_penalty
    (Person : Type)
    (animal : Person)
    (rational damaged fault penalty : Person → Prop)
    (creature : damaged animal ∧ ¬ rational animal)
    (blame : ∀ p, fault p → rational p)
    (punitive : ∀ p, penalty p → rational p)
    : (damaged animal ∧ ¬ (fault animal ∨ penalty animal)) ∧ ¬ (∀ p, damaged p → fault p ∨ penalty p) := by
  have no : ¬ (fault animal ∨ penalty animal) := fun h => creature.2 (h.elim (blame _) (punitive _))
  exact ⟨⟨creature.1,no⟩,fun rule => no (rule _ creature.1)⟩

/-- ST I. 48.5, arg. 3 Lombard on the thorn and the person resisting temptation. -/
theorem the_enemy_can_suggest_a_wrong_while_the_unconsenting_hearer_has_an_occasion_for_virtue
    (Person : Type)
    (hearer : Person)
    (suggested consents guilty exercisesVirtue : Person → Prop)
    (enemy : suggested hearer)
    (resistance : ¬ consents hearer)
    (guilt : ∀ p, guilty p → consents p)
    (trial : ∀ p, suggested p → ¬ consents p → exercisesVirtue p)
    : (exercisesVirtue hearer ∧ ¬ guilty hearer) ∧ ¬ (∀ p, suggested p → guilty p) := by
  have claim := Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted hearer suggested consents guilty enemy resistance guilt
  exact ⟨⟨trial _ enemy resistance,claim.1⟩,claim.2⟩

/-- ST I. 48.5, s. c. The contrary case against a redundant division. -/
theorem classifying_every_harm_as_penal_would_collapse_the_division_into_penalty_alone
    (Kind : Type)
    (evil harm penalty : Kind → Prop)
    (injury : ∀ x, evil x → harm x)
    (claim : ∀ x, harm x → penalty x)
    : (∀ x, evil x → penalty x) ∧ ¬ (∃ x, evil x ∧ ¬ penalty x) := by
  have all (x : Kind) (h : evil x) := claim _ (injury _ h)
  exact ⟨all,fun ⟨x,h,n⟩ => n (all x h)⟩

/-- ST I. 48.5, co. First act and second act. -/
theorem loss_of_integrity_and_defective_voluntary_exercise_have_different_terms_of_attribution
    (Kind : Type)
    (voluntaryEvil lossOfIntegrity wrongOperation penalty fault : Kind → Prop)
    (exampleLoss exampleAct : Kind)
    (cases : ∀ x, voluntaryEvil x → lossOfIntegrity x ∨ wrongOperation x)
    (involuntary : ∀ x, lossOfIntegrity x → voluntaryEvil x → penalty x)
    (responsible : ∀ x, wrongOperation x → voluntaryEvil x → fault x)
    (instances : (voluntaryEvil exampleLoss ∧ lossOfIntegrity exampleLoss) ∧ (voluntaryEvil exampleAct ∧ wrongOperation exampleAct))
    : (∀ x, voluntaryEvil x → penalty x ∨ fault x) ∧ (penalty exampleLoss ∧ fault exampleAct) := by
  have scope := fault_or_penalty_in_voluntary_beings Kind voluntaryEvil lossOfIntegrity wrongOperation penalty fault cases involuntary responsible
  exact ⟨scope,involuntary _ instances.1.2 instances.1.1,responsible _ instances.2.2 instances.2.1⟩

/-- ST I. 48.5, ad 1 Receiving and continuing in being. -/
theorem something_never_owed_to_a_creature_is_not_an_evil_of_that_creature_when_absent
    (Person Kind : Type)
    (creature : Person)
    (independent : Kind)
    (due defect : Person → Kind → Prop)
    (receivesBeing : Person → Prop)
    (dependent : receivesBeing creature)
    (account : ∀ p, receivesBeing p → ¬ due p independent)
    (privation : ∀ p x, defect p x → due p x)
    : ¬ due creature independent ∧ ¬ defect creature independent := by
  have no := account _ dependent
  exact ⟨no,fun h => no (privation _ _ h)⟩

/-- ST I. 48.5, ad 2 The domain of the division. -/
theorem restricting_the_division_to_the_voluntary_is_compatible_with_real_corruption_beyond_that_scope
    (Kind : Type)
    (naturalCase : Kind)
    (damaged voluntary fault penalty : Kind → Prop)
    (domain : ∀ x, damaged x → voluntary x → fault x ∨ penalty x)
    (occurrence : damaged naturalCase ∧ ¬ voluntary naturalCase)
    (outside : ¬ fault naturalCase ∧ ¬ penalty naturalCase)
    : (∀ x, damaged x → voluntary x → fault x ∨ penalty x) ∧ ¬ (∀ x, damaged x → fault x ∨ penalty x) := ⟨domain,fun rule => (rule _ occurrence.1).elim outside.1 outside.2⟩

/-- ST I. 48.5, ad 3 The bearer of a temptation. -/
theorem incitement_as_the_tempters_fault_does_not_transfer_that_fault_to_a_hearer_who_resists
    (Person : Type)
    (tempter hearer : Person)
    (incites suggested consents guiltyOfAssent guiltyOfIncitement : Person → Prop)
    (actors : incites tempter ∧ suggested hearer)
    (incitement : ∀ p, incites p → guiltyOfIncitement p)
    (resistance : ¬ consents hearer)
    (assentRule : ∀ p, guiltyOfAssent p → consents p)
    : (guiltyOfIncitement tempter ∧ ¬ guiltyOfAssent hearer) ∧ ¬ (∀ p, suggested p → guiltyOfAssent p) := by
  have claim := Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted hearer suggested consents guiltyOfAssent actors.2 resistance assentRule
  exact ⟨⟨incitement _ actors.1,claim.1⟩,claim.2⟩

/-- ST I. 48.5, ad 4 The fourth reply answers the contrary argument. -/
theorem two_injuries_can_share_the_description_harm_while_only_one_is_an_injury_to_the_agents_integrity
    (Kind : Type)
    (act : Kind)
    (harmsAction harmsAgent harm penalty : Kind → Prop)
    (fault : harmsAction act ∧ ¬ harmsAgent act)
    (general : ∀ x, harmsAction x → harm x)
    (penal : ∀ x, penalty x → harmsAgent x)
    : (harm act ∧ ¬ penalty act) ∧ ¬ (∀ x, harm x → penalty x) := by
  have injured := general _ fault.1
  have no := fun h => fault.2 (penal _ h)
  exact ⟨⟨injured,no⟩,fun rule => no (rule _ injured)⟩

end Aquinas.Prima
