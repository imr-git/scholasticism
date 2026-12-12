import Scholasticism.Aquinas.MoralStain
import Scholasticism.Aquinas.MaterialCorruptibilityAndTheGoodConservedByNature

namespace Aquinas.TheStainOfAnActAndTheObjectOfLove

/-- I-II.86.1, arg. 1. The patristic argument takes the ray as an instance of efficacy without contamination and argues a fortiori to the Incarnation. The objector applies the contact principle to the human soul. -/
theorem the_sunbeam_that_dries_the_filth_without_contracting_it_is_a_counterexample_to_defilement_by_contact_alone
    {N : Type}
    (ray radiance : N)
    (reaches cleans affected : N → Prop)
    (exampleRay : reaches ray ∧ cleans ray ∧ ¬ affected ray)
    (higher : ¬ affected ray → ¬ affected radiance) :
    (cleans ray ∧ ¬ affected radiance) ∧ ¬ (∀ x, reaches x → affected x) := ⟨⟨exampleRay.2.1,higher exampleRay.2.2⟩,fun all => exampleRay.2.2 (all _ exampleRay.1)⟩

/-- I-II.86.1, ad 1. Aquinas distinguishes the direction of efficient causation. The agent’s own disordered adherence can impair the agent even when the object has no intrinsic power to defile by contact. -/
theorem a_lower_objects_lack_of_contaminating_power_is_compatible_with_the_agents_disordered_attachment_to_it
    {P O : Type}
    (person : P)
    (object : O)
    (choosesAgainstRule : P → O → Prop)
    (contactDefiles : O → P → Prop)
    (injured : P → Prop)
    (choice : choosesAgainstRule person object)
    (loss : ∀ p x, choosesAgainstRule p x → injured p)
    (external : ¬ contactDefiles object person) :
    (injured person ∧ ¬ contactDefiles object person) ∧ ¬ (∀ p x, choosesAgainstRule p x → contactDefiles x p) := ⟨⟨loss _ _ choice,external⟩,fun all => external (all _ _ choice)⟩

/-- I-II.86.1, arg. 2. The objector moves from rational appetite to an analogy with intellectual consideration. The transference of the mode of operation is an extra premise. -/
theorem transferring_the_intellects_immunity_to_the_will_requires_the_two_operations_to_share_the_same_condition_of_perfection
    {A : Type}
    (judging willing : A)
    (rational unstained : A → Prop)
    (kind : rational judging ∧ rational willing)
    (knowing : unstained judging)
    (transfer : ∀ a b, rational a → rational b → unstained a → unstained b) :
    unstained willing := transfer _ _ kind.1 kind.2 knowing

/-- I-II.86.1, ad 2. The intellect receives an intelligible in its own mode. Will moves toward the beloved. Hosea’s rebuke at Peor concerns the latter relation. -/
theorem knowing_an_evil_truthfully_and_attaching_oneself_to_what_is_evil_have_opposite_possible_effects_on_the_same_agent
    {P O : Type}
    (Israel : P)
    (idol : O)
    (understands clings : P → O → Prop)
    (informed disfigured : P → Prop)
    (cognition : understands Israel idol)
    (knowledge : ∀ p x, understands p x → informed p)
    (peorian : clings Israel idol)
    (attachment : ∀ p x, clings p x → disfigured p) :
    (informed Israel ∧ disfigured Israel) ∧ ¬ (∀ p x, understands p x → ¬ disfigured p) := by
  have d := attachment _ _ peorian
  exact ⟨⟨knowledge _ _ cognition,d⟩,fun all => all _ _ cognition d⟩

/-- I-II.86.1, arg. 3. The objector gives a case in which the opposite habit succeeds the first while its moral defect remains. This refutes identity of the stain with the first habit. -/
theorem the_passage_from_prodigality_to_the_opposed_habit_separates_the_first_habits_existence_from_the_persistence_of_its_stain
    {T : Type}
    (earlier later : T)
    (prodigal contrary priorStain : T → Prop)
    (firstHabit : prodigal earlier)
    (laterHabit : contrary later)
    (exclusion : ∀ t, contrary t → ¬ prodigal t)
    (persistence : priorStain later) :
    (contrary later ∧ priorStain later ∧ ¬ prodigal later) ∧ earlier ≠ later ∧ ¬ (∀ t, priorStain t → prodigal t) := by
  have n := exclusion _ laterHabit
  exact ⟨⟨laterHabit,persistence,n⟩,fun h => n (h ▸ firstHabit),fun all => n (all _ persistence)⟩

/-- I-II.86.1, ad 3. The analogy is two shadows cast by different bodies. The common absence of light need not identify two absences considered with their distinct causes. -/
theorem indexing_a_privation_to_its_producing_fault_distinguishes_two_stains_even_when_the_same_good_is_absent
    {F G S : Type}
    (prodigality avarice : F)
    (grace : G)
    (trace : F → S)
    (cause : S → F)
    (missing : S → G)
    (distinct : prodigality ≠ avarice)
    (history : ∀ f, cause (trace f) = f)
    (defect : missing (trace prodigality) = grace ∧ missing (trace avarice) = grace) :
    (missing (trace prodigality) = missing (trace avarice) ∧ trace prodigality ≠ trace avarice) ∧ ¬ (∀ s t, missing s = missing t → s = t) := by
  have same := defect.1.trans defect.2.symm
  have apart : trace prodigality ≠ trace avarice := fun eq => distinct ((history _).symm.trans ((congrArg cause eq).trans (history _)))
  exact ⟨⟨same,apart⟩,fun all => apart (all _ _ same)⟩

/-- I-II.86.1, s. c.. Sirach predicates stain of Solomon after his departure. Ephesians uses absence of stain in the purpose of Christ’s presentation of the Church. The second judgment has a different mode and bearer. -/
theorem solomons_stained_glory_and_the_intended_spotlessness_of_the_church_exemplify_distinct_uses_of_the_same_moral_image
    {P : Type}
    (Solomon church : P)
    (stained intendedSpotless presentlySpotless : P → Prop)
    (king : stained Solomon)
    (nuptial : intendedSpotless church)
    (incompatible : ∀ p, stained p → ¬ presentlySpotless p) :
    (stained Solomon ∧ ¬ presentlySpotless Solomon) ∧ intendedSpotless church := ⟨⟨king,incompatible _ king⟩,nuptial⟩

/-- I-II.86.1, co.. The two principles of good action determine the analogy. Voluntary disordered adherence accounts for the loss. The existence of innocent contact excludes a general physical contagion account. -/
theorem disordered_attachment_explains_a_loss_relative_to_the_lights_of_reason_and_grace_without_requiring_every_sensible_contact_to_be_a_stain
    {A : Type}
    (fault harmless : A)
    (adheres losesSplendor stained sensible : A → Prop)
    (choice : adheres fault)
    (light : ∀ x, adheres x → losesSplendor x)
    (figure : ∀ x, losesSplendor x → stained x)
    (contact : sensible harmless)
    (innocent : ¬ stained harmless) :
    (losesSplendor fault ∧ stained fault) ∧ ¬ (∀ a, sensible a → stained a) := by
  have s := Aquinas.MoralStain.disordered_attachment_explains_the_metaphor_of_stain adheres losesSplendor stained fault choice light figure
  exact ⟨⟨light _ choice,s⟩,fun all => innocent (all _ contact)⟩

end Aquinas.TheStainOfAnActAndTheObjectOfLove
