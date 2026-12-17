import Scholasticism.Aquinas.TheTruthOfAWorkUnderItsRule

namespace Aquinas.Prima

/-- ST I. 21.3, arg. 1 The sorrow that concerns another’s misfortune. -/
theorem the_damascenes_classification_of_pity_under_sorrow_excludes_the_passion_from_an_impassible_agent
    (Kind : Type)
    (god : Kind)
    (affectedPity grieves merciful : Kind → Prop)
    (damascene : ∀ a, affectedPity a → grieves a)
    (impassible : ¬ grieves god)
    (restriction : ∀ a, merciful a → affectedPity a)
    : ¬ affectedPity god ∧ ¬ merciful god := by
  have n : ¬ affectedPity god := fun h => impassible (damascene _ h)
  exact ⟨n,fun h => n (restriction _ h)⟩

/-- ST I. 21.3, arg. 2 The fidelity of the speaker to his word. -/
theorem second_timothy_excludes_a_mercy_that_would_require_repudiating_what_god_has_said
    (Kind : Type)
    (merciful relinquishesJustice deniesWord deniesSelf : Kind → Prop)
    (relaxation : ∀ a, merciful a → relinquishesJustice a)
    (obligation : ∀ a, relinquishesJustice a → deniesWord a)
    (gloss : ∀ a, deniesWord a → deniesSelf a)
    (paul : ∀ a, ¬ deniesSelf a)
    : ¬ (∃ a, merciful a) := fun ⟨a,m⟩ => paul a (gloss _ (obligation _ (relaxation _ m)))

/-- ST I. 21.3, s. c. The Lord remembered for his wonders. -/
theorem the_psalms_praise_of_the_merciful_lord_refutes_an_unqualified_denial_of_the_predicate
    (Kind : Type)
    (lord : Kind)
    (merciful wondrousWorks : Kind → Prop)
    (psalm : merciful lord ∧ wondrousWorks lord)
    : ¬ (∀ x, wondrousWorks x → ¬ merciful x) := fun d => d _ psalm.2 psalm.1

/-- ST I. 21.3, co. From a missing perfection to relief. -/
theorem the_removal_of_anothers_defect_by_the_gift_of_perfection_is_mercy_in_effect
    (Person Kind : Type)
    (sufferer : Person)
    (lacking relieved : Person → Prop)
    (lacks supplied : Person → Kind → Prop)
    (grievesOver : Person → Prop)
    (deprivation : lacking sufferer)
    (analysis : ∀ x, lacking x → (∃ p, lacks x p))
    (source : ∀ p, lacks sufferer p → supplied sufferer p)
    (repair : ∀ x p, lacks x p → supplied x p → relieved x)
    (impassible : ¬ grievesOver sufferer)
    : relieved sufferer ∧ ¬ grievesOver sufferer := ⟨mercy_in_the_effect_of_removing_defect Person Kind lacking lacks supplied relieved analysis repair sufferer deprivation source,impassible⟩

/-- ST I. 21.3, co. Four descriptions of the same bestowal. -/
theorem the_same_grant_can_exhibit_goodness_justice_generosity_and_mercy_under_four_respects
    (Kind : Type)
    (gift : Kind)
    (perfection proportionate disinterested repairsLack good just liberal merciful : Kind → Prop)
    (caseData : perfection gift ∧ proportionate gift ∧ disinterested gift ∧ repairsLack gift)
    (names : (∀ a, perfection a → good a) ∧ (∀ a, proportionate a → just a) ∧ (∀ a, disinterested a → liberal a) ∧ (∀ a, repairsLack a → merciful a))
    : good gift ∧ just gift ∧ liberal gift ∧ merciful gift := ⟨names.1 _ caseData.1,names.2.1 _ caseData.2.1,names.2.2.1 _ caseData.2.2.1,names.2.2.2 _ caseData.2.2.2⟩

/-- ST I. 21.3, ad 1 The scope of the first objection. -/
theorem excluding_sorrow_leaves_open_the_effect_that_sorrow_usually_prompts
    (Kind : Type)
    (work : Kind)
    (relieves motivatedBySorrow effectiveMercy : Kind → Prop)
    (remedy : relieves work)
    (account : ∀ a, relieves a → effectiveMercy a)
    (impassible : ¬ motivatedBySorrow work)
    : effectiveMercy work ∧ ¬ (∀ a, effectiveMercy a → motivatedBySorrow a) := by
  have e := account _ remedy
  exact ⟨e,fun r => impassible (r _ e)⟩

/-- ST I. 21.3, ad 2 Two hundred denarii from the giver’s own goods. -/
theorem paying_two_hundred_on_a_debt_of_one_hundred_disposes_of_the_debt_and_leaves_a_free_gift
    (due paid : Nat)
    (debt : due = 100)
    (transfer : paid = 200)
    : due ≤ paid ∧ paid - due = 100 ∧ due < paid := by omega

/-- ST I. 21.3, ad 2 Personal forgiveness as a gift. -/
theorem remitting_an_injury_to_oneself_can_count_as_a_gift_without_any_material_transfer
    (Kind : Type)
    (pardon : Kind)
    (material benefits mercy alms personalClaim : Kind → Prop)
    (relinquished : personalClaim pardon)
    (personal : benefits pardon)
    (immaterial : ¬ material pardon)
    (benevolence : ∀ a, benefits a → mercy a)
    (scope : ∀ a, mercy a → alms a)
    : (personalClaim pardon ∧ alms pardon) ∧ ¬ (∀ a, alms a → material a) := by
  have h := Lombard.forgiving_an_enemy_is_a_work_of_mercy_even_when_no_material_good_is_transferred pardon material benefits mercy alms personal immaterial benevolence scope
  exact ⟨⟨relinquished,h.1⟩,h.2⟩

end Aquinas.Prima
