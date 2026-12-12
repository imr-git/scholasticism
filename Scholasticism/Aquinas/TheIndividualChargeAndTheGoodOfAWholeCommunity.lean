import Scholasticism.Aquinas.TheNeedForAGuardianAndTheFreedomOfTheOneGuarded

namespace Aquinas.Prima

/-- ST I. 113.2, arg. 1 Capacity and appointment. -/
theorem a_single_officers_power_to_guard_a_group_does_not_determine_the_distribution_of_the_personal_charges
    (Agent Person : Type)
    (guard : Agent)
    (first second : Person)
    (capable assigned : Agent → Person → Prop)
    (ability : capable guard first ∧ capable guard second)
    (offices : assigned guard first ∧ ¬ assigned guard second)
    : (capable guard first ∧ capable guard second ∧ first ≠ second) ∧ ¬ (∀ a p, capable a p → assigned a p) := by
  exact ⟨⟨ability.1,ability.2,fun e => offices.2 (e ▸ offices.1)⟩,fun r => offices.2 (r _ _ ability.2)⟩

/-- ST I. 113.2, arg. 2 How strong is the mediation rule?. -/
theorem only_one_guardian_would_follow_from_a_unique_lowest_angel_if_immediate_help_required_having_no_subordinate_whatever
    (Agent : Type)
    (bottom : Agent)
    (subordinate : Agent → Agent → Prop)
    (guardsDirectly : Agent → Prop)
    (rank : ∀ x, x ≠ bottom → (∃ y, subordinate y x))
    (needed : ∀ x y, guardsDirectly x → ¬ subordinate y x)
    : (∀ x, guardsDirectly x → x = bottom) ∧ (∀ x y, guardsDirectly x → guardsDirectly y → x = y) := by
  classical
  have last : ∀ x, guardsDirectly x → x = bottom := by
    intro x h
    by_contra n
    obtain ⟨y,sub⟩ := rank _ n
    exact needed _ _ h sub
  exact ⟨last,fun x y hx hy => (last _ hx).trans (last _ hy).symm⟩

/-- ST I. 113.2, arg. 3 The proposed equality of offices. -/
theorem equal_natures_of_wards_force_equal_offices_only_if_the_nature_fixes_the_weight_of_the_charge
    (Person Genus : Type)
    (first second : Person)
    (nature : Person → Genus)
    (charge responsibility : Person → Nat)
    (humanity : nature first = nature second)
    (distinctTask : responsibility first < responsibility second)
    (proportion : ∀ x y, responsibility x < responsibility y → charge x < charge y)
    : (nature first = nature second ∧ charge first < charge second) ∧ ¬ (∀ x y, nature x = nature y → charge x = charge y) := by
  have lt := proportion _ _ distinctTask
  exact ⟨⟨humanity,lt⟩,fun law => (Nat.ne_of_lt lt) (law _ _ humanity)⟩

/-- ST I. 113.2, s. c. The force of each in Jerome. -/
theorem jeromes_distributive_statement_supplies_a_guard_at_each_birth_without_itself_entailing_a_different_guard_across_all_births
    (people elect guardians : Nat)
    (assigned birth : Nat → Nat)
    (guards : Nat → Nat → Nat → Prop)
    (count : guardians = elect)
    (population : elect < people)
    (inRange : ∀ p, p < people → assigned p < guardians)
    (commission : ∀ p t, p < people → birth p ≤ t → guards (assigned p) p t)
    : (∀ p, p < people → guards (assigned p) p (birth p)) ∧ ¬ (∀ p q g, p < people → q < people → guards g p (birth p) → guards g q (birth q) → p = q) := by
  have h := Lombard.a_guardian_for_each_soul_from_birth_is_compatible_with_two_people_having_the_same_guardian people elect guardians assigned birth guards count population inRange commission
  obtain ⟨p,q,g,ip,iq,ne,gp,gq⟩ := h.2
  exact ⟨h.1,fun exclusive => ne (exclusive _ _ _ ip iq gp gq)⟩

/-- ST I. 113.2, co. Individual and specific permanence. -/
theorem when_the_rational_form_of_each_person_persists_a_charge_indexed_by_that_form_distinguishes_persons_with_one_common_nature
    (Person Soul Kind Agent : Type)
    (first second : Person)
    (soul : Person → Soul)
    (species : Person → Kind)
    (guardian : Person → Agent)
    (responsibility : Agent → Soul)
    (persists : Soul → Prop)
    (oneKind : species first = species second)
    (individuals : soul first ≠ soul second)
    (permanent : ∀ p, persists (soul p))
    (office : ∀ p, responsibility (guardian p) = soul p)
    : (species first = species second ∧ persists (soul first) ∧ persists (soul second)) ∧ guardian first ≠ guardian second := by
  refine ⟨⟨oneKind,permanent _,permanent _⟩,?_⟩
  intro same
  exact individuals ((office first).symm.trans ((congrArg responsibility same).trans (office second)))

/-- ST I. 113.2, co. What remains common under a personal assignment. -/
theorem individuals_assigned_to_distinct_personal_charges_can_share_the_same_public_guard
    (Person Agent : Type)
    (first second : Person)
    (guardian publicGuard : Person → Agent)
    (charge : Agent → Person)
    (distinct : first ≠ second)
    (proper : ∀ x, charge (guardian x) = x)
    (community : publicGuard first = publicGuard second)
    : (guardian first ≠ guardian second ∧ publicGuard first = publicGuard second) ∧ ¬ (∀ x y, publicGuard x = publicGuard y → guardian x = guardian y) := by
  have ne := distinct_personal_charges_require_distinct_guardians_on_the_proposed_assignment Person Agent first second guardian charge distinct proper
  exact ⟨⟨ne,community⟩,fun law => ne (law _ _ community)⟩

/-- ST I. 113.2, ad 1 A member in public and in private. -/
theorem an_officer_charged_with_the_public_effects_of_conduct_need_not_have_charge_of_the_hidden_affairs_of_each_member
    (Act : Type)
    (visible hidden : Act)
    (concernsAll concernsWard civic personal : Act → Prop)
    (publicAct : concernsAll visible ∧ concernsWard visible)
    (privateAct : ¬ concernsAll hidden ∧ concernsWard hidden)
    (generalOffice : ∀ w, civic w ↔ concernsAll w)
    (specificOffice : ∀ w, personal w ↔ concernsWard w)
    : (civic visible ∧ personal visible) ∧ (personal hidden ∧ ¬ civic hidden) ∧ ¬ (∀ w, personal w → civic w) := by
  have h := (specificOffice _).2 privateAct.2
  have n := fun c => privateAct.1 ((generalOffice _).1 c)
  exact ⟨⟨(generalOffice _).2 publicAct.1,(specificOffice _).2 publicAct.2⟩,⟨h,n⟩,fun law => n (law _ h)⟩

/-- ST I. 113.2, ad 2 A relation indexed by its subject matter. -/
theorem an_angel_who_directly_teaches_a_human_can_also_teach_a_subordinate_on_a_different_matter
    (Agent Truth : Type)
    (teacher lower human : Agent)
    (first second : Truth)
    (direct : Agent → Agent → Truth → Prop)
    (subordinate : Agent → Agent → Prop)
    (examples : direct teacher lower first ∧ direct teacher human second)
    (rank : subordinate lower teacher)
    (difference : first ≠ second)
    : (subordinate lower teacher ∧ direct teacher lower first ∧ direct teacher human second ∧ first ≠ second) ∧ ¬ (∀ a s t, subordinate s a → ¬ direct a human t) := by
  exact ⟨⟨rank,examples.1,examples.2,difference⟩,fun rule => rule _ _ _ rank examples.2⟩

/-- ST I. 113.2, ad 3 One clay and differing dispositions in Sirach. -/
theorem differently_ordered_vocations_can_change_the_dignity_of_a_charge_without_changing_the_nature_of_its_ward
    (Person End : Type)
    (first second : Person)
    (sharesNature : Person → Person → Prop)
    (vocation : Person → End)
    (rankEnd : End → Nat)
    (dignity : Person → Nat)
    (common : sharesNature first second)
    (ends : rankEnd (vocation first) < rankEnd (vocation second))
    (offices : ∀ x y, rankEnd (vocation x) < rankEnd (vocation y) → dignity x < dignity y)
    : (sharesNature first second ∧ dignity first < dignity second) ∧ vocation first ≠ vocation second := by
  exact ⟨⟨common,offices _ _ ends⟩,fun e => (Nat.ne_of_lt ends) (congrArg rankEnd e)⟩

end Aquinas.Prima
