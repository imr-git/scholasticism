import Scholasticism.Aquinas.EqualInnocenceAndTheUnequalMeasuresOfNaturalGifts

namespace Aquinas.Prima

/-- ST I. 96.4, arg. 1 Shepherds rather than kings. -/
theorem the_grant_over_cattle_in_augustines_reading_of_genesis_does_not_confer_ownership_of_another_rational_person
    (Being : Type)
    (human cattle : Being)
    (rational creatureOwned counseled : Being → Prop)
    (species : rational human ∧ ¬ rational cattle)
    (charge : creatureOwned cattle)
    (restriction : ∀ x, creatureOwned x → ¬ rational x)
    (care : counseled human)
    : (creatureOwned cattle ∧ ¬ creatureOwned human) ∧ (counseled human ∧ ¬ (∀ x, counseled x → creatureOwned x)) := by
  have n := fun h => restriction _ h species.1
  exact ⟨⟨charge,n⟩,care,fun all => n (all _ care)⟩

/-- ST I. 96.4, arg. 2 The temporal scope of Genesis 3:16. -/
theorem a_penal_subjection_first_announced_after_the_fault_cannot_account_for_every_form_of_prior_assistance
    (Period : Type)
    (early later : Period)
    (fault penalty care : Period → Prop)
    (history : ¬ fault early ∧ penalty later)
    (judgment : ∀ t, penalty t → fault t)
    (fellowship : care early)
    : ¬ penalty early ∧ fault later ∧ early ≠ later ∧ ¬ (∀ t, care t → penalty t) := by
  have n := fun h => history.1 (judgment _ h)
  exact ⟨n,judgment _ history.2,fun e => n (e ▸ history.2),fun all => n (all _ fellowship)⟩

/-- ST I. 96.4, arg. 3 An object of a good will. -/
theorem the_liberty_that_excludes_servitude_remains_compatible_with_direction_which_serves_the_subjects_good
    (Human : Type)
    (freeSubject : Human)
    (free servedByCounsel enslaved : Human → Prop)
    (standing : free freeSubject ∧ servedByCounsel freeSubject)
    (opposition : ∀ p, free p → ¬ enslaved p)
    : (servedByCounsel freeSubject ∧ ¬ enslaved freeSubject) ∧ ¬ (∀ p, servedByCounsel p → enslaved p) := by
  have n := opposition _ standing.1
  exact ⟨⟨standing.2,n⟩,fun all => n (all _ standing.2)⟩

/-- ST I. 96.4, s. c. The comparison with Dominations. -/
theorem the_dominations_among_good_angels_refute_an_incompatibility_of_ordered_authority_with_unfallen_dignity
    (Community : Type)
    (angels : Community)
    (unfallen ordered : Community → Prop)
    (good : unfallen angels)
    (dominations : ordered angels)
    : (∃ c, unfallen c ∧ ordered c) ∧ ¬ (∀ c, unfallen c → ¬ ordered c) := by
  exact ⟨⟨angels,good,dominations⟩,fun all => all _ good dominations⟩

/-- ST I. 96.4, co. The two beneficiaries of rule. -/
theorem an_authority_exercised_solely_for_the_rulers_advantage_would_frustrate_a_good_proper_to_the_subject
    (Office : Type)
    (original : Office)
    (servile appropriates distress : Office → Prop)
    (innocence : ¬ distress original)
    (seizure : ∀ o, servile o → appropriates o)
    (harm : ∀ o, appropriates o → distress o)
    : ¬ appropriates original ∧ ¬ servile original ∧ (∀ o, servile o → distress o) := by
  have n := fun h => innocence (harm _ h)
  exact ⟨n,fun h => n (seizure _ h),fun o h => harm _ (seizure _ h)⟩

/-- ST I. 96.4, co. Many agents and their common end. -/
theorem direction_to_a_common_end_requires_an_office_of_coordination_under_the_social_premise_without_making_the_members_slaves
    (Office : Type)
    (existsSociety : Prop)
    (aims guides servile privateOnly : Office → Prop)
    (social : existsSociety)
    (direction : existsSociety → (∃ o, guides o ∧ aims o))
    (publicGood : ∀ o, aims o → ¬ privateOnly o)
    (appropriation : ∀ o, servile o → privateOnly o)
    : ∃ o, guides o ∧ aims o ∧ ¬ servile o := by
  obtain ⟨o,work,good⟩ := direction social
  have h := government_for_a_common_good_need_not_be_servitude Office o aims guides servile privateOnly work good publicGood appropriation
  exact ⟨o,h.1,good,h.2⟩

/-- ST I. 96.4, co. The service of counsel. -/
theorem a_gift_entrusted_for_others_can_make_the_more_knowledgeable_person_a_servant_in_the_very_act_of_directing
    (Human : Type)
    (teacher learner : Human)
    (entrusted : Human → Prop)
    (counsels helps serves : Human → Human → Prop)
    (gift : entrusted teacher)
    (sharing : ∀ x, entrusted x → counsels x learner)
    (benefit : ∀ x y, counsels x y → helps x y)
    (service : ∀ x y, helps x y → serves x y)
    : (counsels teacher learner ∧ serves teacher learner) ∧ (∃ x, entrusted x ∧ serves x learner) := by
  have c := sharing _ gift
  have s := service _ _ (benefit _ _ c)
  exact ⟨⟨c,s⟩,⟨teacher,gift,s⟩⟩

/-- ST I. 96.4, ad arg. One reply for the three objections. -/
theorem the_three_objections_together_exclude_servile_appropriation_while_an_office_caring_for_free_persons_remains
    (Office : Type)
    (office : Office)
    (freeCare common guides servile privateOnly penal : Office → Prop)
    (standing : freeCare office ∧ ¬ penal office)
    (service : guides office ∧ common office)
    (finality : ∀ x, common x → ¬ privateOnly x)
    (appropriation : ∀ x, servile x → privateOnly x)
    : (freeCare office ∧ guides office ∧ ¬ servile office ∧ ¬ penal office) ∧ ¬ (∀ x, guides x → servile x) := by
  have h := government_for_a_common_good_need_not_be_servitude Office office common guides servile privateOnly service.1 service.2 finality appropriation
  exact ⟨⟨standing.1,h.1,h.2,standing.2⟩,fun all => h.2 (all _ h.1)⟩

end Aquinas.Prima
