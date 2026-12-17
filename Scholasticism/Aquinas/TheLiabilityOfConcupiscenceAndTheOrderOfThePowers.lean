import Scholasticism.Aquinas.DesireHopeAndTheReturnToRest
import Scholasticism.Aquinas.ThePluralOfThePsalmAndTheSingularOfJohn

namespace Aquinas.TheLiabilityOfConcupiscenceAndTheOrderOfThePowers

/-- I-II.82.3, arg. 1. The objector combines John Damascene’s description of sin as contrary to nature with an unrestricted move from a natural power to the rectitude of its exercise. -/
theorem an_act_of_a_natural_power_is_excluded_from_fault_if_every_such_act_is_assumed_to_preserve_the_order_of_nature
    {A : Type}
    (desire : A)
    (fromNaturalPower fitting sinful : A → Prop)
    (origin : fromNaturalPower desire)
    (inference : ∀ a, fromNaturalPower a → fitting a)
    (damascene : ∀ a, sinful a → ¬ fitting a) :
    ¬ sinful desire := fun h => damascene _ h (inference _ origin)

/-- I-II.82.3, ad 1. Aquinas makes the order of reason a condition of an exercise fitting for human nature. The faculty of desire survives that distinction. -/
theorem two_acts_of_the_same_natural_power_can_differ_in_whether_they_observe_the_measure_of_reason
    {A : Type}
    (measured excess : A)
    (fromAppetite withinReason fitting : A → Prop)
    (source : fromAppetite measured ∧ fromAppetite excess)
    (contrast : withinReason measured ∧ ¬ withinReason excess)
    (measure : ∀ a, fromAppetite a → (fitting a ↔ withinReason a)) :
    (fitting measured ∧ ¬ fitting excess) ∧ ¬ (∀ a, fromAppetite a → fitting a) := by
  have n := fun h => contrast.2 ((measure _ source.2).mp h)
  exact ⟨⟨(measure _ source.1).mpr contrast.1,n⟩,fun all => n (all _ source.2)⟩

/-- I-II.82.3, arg. 2. Romans 7:5 serves as evidence that more than one passion is implicated. Equal inclusion alone gives no rule ranking their prominence. -/
theorem the_plural_passions_of_sins_in_romans_seven_do_not_single_out_one_passion_without_a_further_principle_of_priority
    {P : Type}
    (desire other : P)
    (implicated primary : P → Prop)
    (different : desire ≠ other)
    (effects : implicated desire ∧ implicated other)
    (test : primary desire ∧ ¬ primary other) :
    (∃ p q, implicated p ∧ implicated q ∧ p ≠ q) ∧ ¬ (∀ p q, implicated p → implicated q → (primary p ↔ primary q)) := ⟨⟨desire,other,effects.1,effects.2,different⟩,fun all => test.2 ((all _ _ effects.1 effects.2).mp test.1)⟩

/-- I-II.82.3, ad 2. Aquinas refers to his ordering of the passions. This deduction reconstructs how an arduous pursuit presupposes the more general object of desire. Its intensity in sensation is a separate premise of the reply. -/
theorem the_scope_of_desire_encompasses_the_arduous_good_that_hope_pursues_while_also_including_an_easy_good
    {O : Type}
    (prize easy : O)
    (good arduous desired : O → Prop)
    (worth : good prize)
    (difficulty : arduous prize)
    (accessibleGood : good easy)
    (ease : ¬ arduous easy)
    (appetite : ∀ x, good x → desired x) :
    (∃ x, desired x ∧ arduous x) ∧ (∃ x, desired x ∧ ¬ arduous x) ∧ ¬ (∀ x, good x → arduous x) := by
  have r := Aquinas.DesireHopeAndTheReturnToRest.the_range_of_simple_good_includes_arduous_goods_and_can_exceed_their_range good arduous prize easy worth difficulty accessibleGood ease
  obtain ⟨x,h,k⟩ := r.2.1
  exact ⟨⟨x,appetite _ h,k⟩,⟨easy,appetite _ accessibleGood,ease⟩,r.2.2.1⟩

/-- I-II.82.3, arg. 3. The objection invokes the rank of intellect in Ethics X.7, assumes the disorder extends to all powers and transfers the rank to defects of the powers. -/
theorem primacy_of_intellect_would_make_ignorance_the_principal_name_only_if_the_rank_of_every_defect_followed_the_rank_of_its_power
    {P D : Type}
    (intellect appetite : P)
    (ignorance desire : D)
    (higher : P → P → Prop)
    (defectOf : D → P → Prop)
    (namedBefore : D → D → Prop)
    (rank : higher intellect appetite)
    (impairments : defectOf ignorance intellect ∧ defectOf desire appetite)
    (extension : ∀ d e p q, defectOf d p → defectOf e q → higher p q → namedBefore d e) :
    namedBefore ignorance desire := extension _ _ _ _ impairments.1 impairments.2 rank

/-- I-II.82.3, ad 3. The reply appeals to the reasoning on passion in question 77. It assigns priority to the lower power as a cause obscuring practical reason while keeping ignorance among the material defects. -/
theorem the_lower_appetites_interference_with_a_particular_judgment_explains_how_ignorance_can_be_a_secondary_effect_in_one_route_to_fault
    {A : Type}
    (agent : A)
    (knows disturbed applies appearance choice obscured : A → Prop)
    (knowledge : knows agent)
    (passion : disturbed agent)
    (impediment : ∀ p, disturbed p → ¬ applies p)
    (seeming : appearance agent)
    (election : ∀ p, appearance p → disturbed p → choice p)
    (effect : ∀ p, knows p → ¬ applies p → obscured p) :
    (disturbed agent ∧ obscured agent ∧ choice agent) ∧ ¬ (∀ p, knows p → applies p) := by
  have r := Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion.habitual_knowledge_of_a_prohibition_can_survive_both_the_loss_of_its_particular_application_and_the_attraction_of_an_apparent_good agent knows disturbed applies appearance choice knowledge passion impediment seeming election
  exact ⟨⟨passion,effect _ r.1.1 r.1.2.2,r.1.2.1⟩,r.2⟩

/-- I-II.82.3, s. c.. The Summa’s compressed attribution calls concupiscence the liability of original sin. Augustine distinguishes the lasting weakness from its remitted liability; Lombard compares it with a past deed whose liability can still remain. -/
theorem augustines_release_of_liability_while_weakness_remains_limits_the_identity_language_of_the_counterauthority
    {C : Type}
    (deed inclination : C)
    (active liable : C → Prop)
    (ended : ¬ active deed)
    (unforgiven : liable deed)
    (continues : active inclination)
    (forgiven : ¬ liable inclination) :
    (∃ x, active x ∧ ¬ liable x) ∧ (∃ y, liable y ∧ ¬ active y) ∧ ¬ (∀ x, active x ↔ liable x) := by
  have r := Lombard.the_completed_offense_and_the_remaining_inclination_separate_continuance_of_an_act_from_continuance_of_its_liability deed inclination active liable ended unforgiven continues forgiven
  exact ⟨r.2.2.1,r.2.1,fun all => r.2.2.2.1 (fun x => (all x).mp)⟩

/-- I-II.82.3, co.. Aquinas begins with the will governing other powers toward an end, then traces the loss of original justice to their disordered pursuit of mutable goods. The formal and material descriptions answer different questions about the condition. -/
theorem the_loss_of_the_ordering_of_the_will_to_god_explains_both_the_formal_defect_and_the_material_disorder_of_the_lower_powers
    {A : Type}
    (person : A)
    (lacksJustice disordered seeksChangeable formal material : A → Prop)
    (loss : lacksJustice person)
    (governance : ∀ p, lacksJustice p → disordered p)
    (direction : ∀ p, disordered p → seeksChangeable p)
    (form : ∀ p, lacksJustice p → formal p)
    (matter : ∀ p, seeksChangeable p → material p) :
    (formal person ∧ material person) ∧ (disordered person ∧ seeksChangeable person) := by
  have r := Aquinas.MoralOriginalDisorder.formal_privation_and_material_concupiscence_differ_in_role lacksJustice disordered seeksChangeable formal material person loss governance direction form matter
  have h := governance _ loss
  exact ⟨r,h,direction _ h⟩

end Aquinas.TheLiabilityOfConcupiscenceAndTheOrderOfThePowers
