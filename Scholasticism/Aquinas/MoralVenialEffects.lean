import Scholasticism.Aquinas.MoralVenialMortal

namespace Aquinas.MoralVenialEffects

/-- I-II.89.1. Stain in the proper sense concerns lasting loss of habitual splendor, whereas venial disorder can obstruct its exercise. -/
theorem venial_disorder_impedes_use_while_preserving_habitual_splendor
    {A : Type}
    (venial impedesUse preservesHabit properStain : A → Prop)
    (a : A)
    (fault : venial a)
    (effect : ∀ x, venial x → impedesUse x ∧ preservesHabit x)
    (stain : ∀ x, properStain x → ¬ preservesHabit x) :
    impedesUse a ∧ ¬ properStain a := ⟨(effect a fault).1, fun h => stain a h (effect a fault).2⟩

/-- I-II.89.2. Paul’s image fits attachments that can be removed while the foundation of the spiritual building remains. -/
theorem removable_material_can_leave_the_foundation_intact
    {A : Type}
    (attachment removed foundationRemains saved : A → Prop)
    (a : A)
    (material : attachment a ∧ removed a)
    (foundation : foundationRemains a)
    (promise : ∀ x, removed x → foundationRemains x → saved x) :
    attachment a ∧ saved a := ⟨material.1, promise a material.2 foundation⟩

/-- I-II.89.3. Given original harmony, subjection to God guarantees the subjection of the lower powers and rules out an isolated first venial disorder. -/
theorem the_first_disorder_in_innocence_cannot_begin_below_the_highest_power
    {A : Type}
    (highestSubject lowerOrdered venialAlone : A → Prop)
    (a : A)
    (harmony : ∀ x, highestSubject x → lowerOrdered x)
    (lowerDisorder : ∀ x, venialAlone x → ¬ lowerOrdered x)
    (remaining : highestSubject a) :
    ¬ venialAlone a := fun h => lowerDisorder a h (harmony a remaining)

/-- I-II.89.4. On Aquinas’s account angelic choices carry through the order of the fixed end, leaving neither of the two cases open to mere venial disorder. -/
theorem the_fixed_angelic_end_precludes_a_merely_venial_choice
    {A : Type}
    (fromCharity fromAvertedEnd merelyVenial : A → Prop)
    (choice : A)
    (division : fromCharity choice ∨ fromAvertedEnd choice)
    (upright : ∀ x, fromCharity x → ¬ merelyVenial x)
    (aversion : ∀ x, fromAvertedEnd x → ¬ merelyVenial x) :
    ¬ merelyVenial choice := fun h => division.elim (fun c => upright choice c h) (fun d => aversion choice d h)

/-- I-II.89.5. An unconsented first movement does not acquire deliberate mortal gravity merely from the agent’s unbelief. -/
theorem absence_of_faith_does_not_supply_missing_deliberate_consent
    {A : Type}
    (unbelieving consent mortal : A → Prop)
    (movement : A)
    (agent : unbelieving movement)
    (firstMotion : ¬ consent movement)
    (imputation : ∀ x, mortal x → consent x) :
    unbelieving movement ∧ ¬ mortal movement := ⟨agent, fun h => firstMotion (imputation movement h)⟩

/-- I-II.89.6. Aquinas argues that the first exercise of reason either orders the self to its due end with remission or culpably fails to do so. -/
theorem first_deliberation_leaves_no_case_of_venial_and_original_fault_alone
    {A : Type}
    (directed remitted mortal original : A → Prop)
    (a : A)
    (alternatives : directed a ∨ mortal a)
    (grace : ∀ x, directed x → remitted x)
    (forgiveness : ∀ x, remitted x → ¬ original x) :
    ¬ (original a ∧ ¬ mortal a) := by
  intro h
  rcases alternatives with d | m
  · exact forgiveness a (grace a d) h.1
  · exact h.2 m

end Aquinas.MoralVenialEffects
