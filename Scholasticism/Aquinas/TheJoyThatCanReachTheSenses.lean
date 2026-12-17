import Scholasticism.Aquinas.MoralVirtuePassion
import Scholasticism.Aquinas.MoralMeasuredPassion

namespace Aquinas.TheJoyThatCanReachTheSenses

/-- Forming a power for its proper exercise differs from preventing its
exercise. A virtue whose own matter is an affect requires a due affect in
the appropriate exercise, without licensing disorder. -/
theorem perfecting_sensitive_appetite_can_require_its_exercise_and_exclude_its_disorder
    {A : Type} (exercised idle due disordered : A → Prop) (occasion : A) (obedient : exercised occasion)
    (formation : ∀ a, exercised a → due a) (inactivity : ∀ a, idle a → ¬ due a)
    (measured : ∀ a, due a → ¬ disordered a) :
    (due occasion ∧ ¬ disordered occasion ∧ ¬ idle occasion) ∧ ¬ (∀ a, exercised a → idle a) := by
  have active := MoralVirtuePassion.virtue_of_passion_orders_sensitive_exercise
    exercised idle due occasion obedient formation inactivity
  exact ⟨⟨formation occasion obedient,measured occasion (formation occasion obedient),active⟩,fun h => active (h occasion obedient)⟩

/-- Joy in the will accompanies a fully just action. The further reflection
of that joy in sensitive appetite is a different condition. A case with
both and one with volitional joy alone need not differ in what is due. -/
theorem volitional_joy_in_a_just_deed_need_not_always_issue_in_sensible_delight
    {A : Type} (just willJoy overflow senseJoy : A → Prop) (quiet abundant : A)
    (deeds : just quiet ∧ just abundant) (justice : ∀ a, just a → willJoy a)
    (further : ∀ a, overflow a → senseJoy a) (full : overflow abundant) (quietude : ¬ senseJoy quiet) :
    (willJoy quiet ∧ ¬ senseJoy quiet) ∧ (willJoy abundant ∧ senseJoy abundant) ∧
    ¬ (∀ a, just a → senseJoy a) := by
  exact ⟨⟨justice quiet deeds.1,quietude⟩,⟨justice abundant deeds.2,further abundant full⟩,
    fun h => quietude (h quiet deeds.1)⟩

/-- An additional sensitive response may extend rational order to a second
power. This is consistent with the reduction of disordered movement. -/
theorem greater_perfection_can_extend_governance_to_another_power_while_disorder_is_excluded
    {P F : Type} (governed disordered : P → F → Prop) (will appetite : F) (person : P)
    (different : will ≠ appetite) (choice : governed person will) (affect : governed person appetite)
    (measure : ∀ p f, governed p f → ¬ disordered p f) :
    (∃ x y, x ≠ y ∧ governed person x ∧ governed person y) ∧ ¬ disordered person appetite := by
  exact ⟨MoralMeasuredPassion.regulated_affection_extends_rational_good governed will appetite person different choice affect,
    measure person appetite affect⟩

/-- Paul's description in Romans 7 is of passions of sins. A condition that
qualifies certain passions does not license its extension to every affect. -/
theorem excluding_every_affection_that_inclines_to_sin_need_not_exclude_every_affection :
    let affection := fun (_x : Bool) => True
    let disorder := fun (x : Bool) => x = true
    let permitted := fun (x : Bool) => x = false
    (∀ x, disorder x → ¬ permitted x) ∧ (affection false ∧ permitted false) ∧
    ¬ (∀ x, affection x → ¬ permitted x) := by
  exact ⟨fun _ hx hy => Bool.noConfusion (hy.symm.trans hx),⟨trivial,rfl⟩,fun h => h false trivial rfl⟩

/-- Sharing goodness with an immaterial exemplar does not give a bodily
human agent the exemplar's manner of operation. -/
theorem human_goodness_does_not_require_sharing_the_absence_of_sensitive_appetite_in_an_immaterial_agent
    {B : Type} (good sensitive embodies : B → Prop) (immaterial human : B)
    (common : good immaterial ∧ good human) (without : ¬ sensitive immaterial)
    (body : embodies human) (nature : ∀ b, embodies b → sensitive b) :
    (good immaterial ∧ ¬ sensitive immaterial) ∧ (good human ∧ sensitive human) ∧
    ¬ (∀ b, good b → ¬ sensitive b) := by
  have feels := nature human body
  exact ⟨⟨common.1,without⟩,⟨common.2,feels⟩,fun h => h human common.2 feels⟩

end Aquinas.TheJoyThatCanReachTheSenses
