import Scholasticism.Aquinas.ChoiceBeforeAdhesionAndThePermanenceOfTheAngelicEnd
import Scholasticism.Aquinas.FaithBlasphemy

namespace Aquinas.Prima

/-- ST I. 64.3, arg. 1 Augustine and an unhappy power. -/
theorem joy_in_a_dominion_excludes_every_sorrow_only_if_opposed_affects_cannot_concern_different_objects
    (Kind : Type)
    (dominion : Kind)
    (joys grieves : Kind → Prop)
    (augustine : joys dominion)
    (unrestricted : ∀ x y, joys x → ¬ grieves y)
    : (∃ x, joys x) ∧ ¬ (∃ y, grieves y) := by
  exact ⟨⟨dominion,augustine⟩,fun ⟨y,g⟩ => unrestricted _ _ augustine g⟩

/-- ST I. 64.3, arg. 2 Leviathan and anticipatory fear. -/
theorem a_universal_denial_of_fear_excludes_grief_only_if_every_present_object_of_grief_is_one_that_would_be_feared_in_prospect
    (Kind : Type)
    (grieves fears : Kind → Prop)
    (anticipation : ∀ x, grieves x → fears x)
    (job : ∀ x, ¬ fears x)
    : ¬ (∃ x, grieves x) ∧ ¬ (∃ x, fears x) := by
  exact ⟨fun ⟨x,h⟩ => job x (anticipation _ h),fun ⟨x,h⟩ => job x h⟩

/-- ST I. 64.3, arg. 3 The worm of conscience. -/
theorem the_inability_to_act_well_would_exclude_every_grief_at_fault_only_if_every_reason_for_grieving_over_it_were_good
    (Kind : Type)
    (overFault goodAct : Kind → Prop)
    (generalization : ∀ a, overFault a → goodAct a)
    (fixed : ∀ a, ¬ goodAct a)
    : ¬ (∃ a, overFault a) := by
  rintro ⟨a,h⟩
  exact fixed _ (generalization _ h)

/-- ST I. 64.3, s. c. The measure announced for Babylon. -/
theorem a_proportional_retribution_for_self_glorification_requires_positive_grief_for_the_more_grievous_fault
    (Person : Type)
    (human devil : Person)
    (gravity grief : Person → Nat)
    (excess : gravity human < gravity devil)
    (babylon : 0 < grief human)
    (proportion : ∀ x y, gravity x < gravity y → grief x ≤ grief y)
    : 0 < grief devil ∧ grief human ≤ grief devil := by
  have h := proportion _ _ excess
  exact ⟨Nat.lt_of_lt_of_le babylon h,h⟩

/-- ST I. 64.3, co. The thwarted will. -/
theorem a_frustrated_will_can_undergo_rational_sorrow_although_the_absence_of_bodily_organs_excludes_sensory_passion
    (Person Kind : Type)
    (demon : Person)
    (saved : Kind)
    (wantsLost : Person → Kind → Prop)
    (delivered : Kind → Prop)
    (frustrated sorrow passion embodied : Person → Prop)
    (envy : wantsLost demon saved)
    (salvation : delivered saved)
    (conflict : ∀ p f, wantsLost p f → delivered f → frustrated p)
    (will : ∀ p, frustrated p → sorrow p)
    (sense : ∀ p, passion p → embodied p)
    (immaterial : ¬ embodied demon)
    : (sorrow demon ∧ ¬ passion demon) ∧ ¬ (∀ p, sorrow p → passion p) := by
  have h := rational_sorrow_without_sensory_passion Person demon frustrated sorrow passion embodied (conflict _ _ envy salvation) will sense immaterial
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 64.3, co. The two ways the will can meet resistance. -/
theorem both_a_present_unwanted_event_and_an_absent_wanted_good_can_supply_the_resistance_characteristic_of_punitive_sorrow
    (Kind : Type)
    (event beatitude : Kind)
    (actual wants lacksWanted resists : Kind → Prop)
    (outcomes : actual event ∧ ¬ actual beatitude)
    (inclinations : ¬ wants event ∧ wants beatitude)
    (opposition : ∀ x, actual x → ¬ wants x → resists x)
    (absence : ∀ x, ¬ actual x → wants x → lacksWanted x)
    (deprivation : ∀ x, lacksWanted x → resists x)
    : (resists event ∧ resists beatitude) ∧ event ≠ beatitude := by
  exact ⟨⟨opposition _ outcomes.1 inclinations.1,deprivation _ (absence _ outcomes.2 inclinations.2)⟩,fun e => outcomes.2 (e ▸ outcomes.1)⟩

/-- ST I. 64.3, ad 1 One event under two aspects. -/
theorem joy_and_sorrow_can_coexist_about_one_thing_when_the_aspects_under_which_it_is_willed_and_resisted_are_distinct
    (Person Kind : Type)
    (event : Person)
    (gain loss : Kind)
    (welcomes resists joy sorrow : Person → Kind → Prop)
    (attitudes : welcomes event gain ∧ resists event loss)
    (incompatible : ∀ e r, welcomes e r → ¬ resists e r)
    (pleasures : ∀ e r, welcomes e r → joy e r)
    (griefs : ∀ e r, resists e r → sorrow e r)
    : (joy event gain ∧ sorrow event loss) ∧ gain ≠ loss := by
  refine ⟨⟨pleasures _ _ attitudes.1,griefs _ _ attitudes.2⟩,?_⟩
  intro e
  exact incompatible _ _ (e ▸ attitudes.1) attitudes.2

/-- ST I. 64.3, ad 2 Job and James. -/
theorem the_fear_that_restrains_from_sin_and_the_fear_of_future_punishment_have_different_verdicts_for_the_same_spirit
    (Kind : Type)
    (judgment reverence : Kind)
    (feared restrains : Kind → Prop)
    (james : feared judgment)
    (moral : feared reverence → restrains reverence)
    (obstinacy : ¬ restrains reverence)
    : (feared judgment ∧ ¬ feared reverence) ∧ judgment ≠ reverence := by
  have h := fun f => obstinacy (moral f)
  exact ⟨⟨james,h⟩,fun e => h (e ▸ james)⟩

/-- ST I. 64.3, ad 2 The reading in Aquinas’s commentary on Job. -/
theorem fearlessness_toward_earthly_assailants_does_not_decide_whether_the_same_spirit_dreads_divine_punishment
    (Kind : Type)
    (judgment human : Kind)
    (bodily feared : Kind → Prop)
    (mortal : bodily human)
    (natural : ∀ x, bodily x → ¬ feared x)
    (penalty : feared judgment)
    : (¬ feared human ∧ feared judgment) ∧ ¬ bodily judgment ∧ ¬ (∀ x, ¬ feared x) := by
  exact ⟨⟨natural _ mortal,penalty⟩,fun h => natural _ h penalty,fun all => all _ penalty⟩

/-- ST I. 64.3, ad 3 The good testified to by sorrow. -/
theorem grief_at_the_loss_of_a_natural_good_can_attest_a_good_nature_in_a_person_whose_will_still_approves_the_fault
    (Person : Type)
    (fallen : Person)
    (regrets lovesFault rejectsFault goodNature : Person → Prop)
    (pain : regrets fallen)
    (attachment : lovesFault fallen)
    (moral : ∀ p, lovesFault p → ¬ rejectsFault p)
    (witness : ∀ p, regrets p → goodNature p)
    : (goodNature fallen ∧ ¬ rejectsFault fallen) ∧ ¬ (∀ p, regrets p → rejectsFault p) := by
  have e := Aquinas.FaithBlasphemy.regret_for_a_penalty_does_not_entail_hatred_of_the_deed regrets lovesFault rejectsFault fallen pain attachment moral
  exact ⟨⟨witness _ pain,moral _ attachment⟩,e⟩

end Aquinas.Prima
