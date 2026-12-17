import Scholasticism.Lombard.SatisfactionAndConfessionArguments
import Scholasticism.Aquinas.ParticularAvoidabilityAndTheMovementOfExistingCharity

namespace Aquinas.ThePracticesOfDailyPenanceAndTheScopeOfRitualCleansing

/-- III.87.3, arg. 1. The objection infers lack of any contribution from the sufficiency of interior repentance. The reasoning presupposes that an exterior practice cannot dispose the person to that sufficient movement. -/
theorem a_sufficient_penitential_movement_would_exclude_the_role_of_an_exterior_practice_only_if_sufficiency_excluded_every_disposing_cause
    {R : Type}
    (rite : R)
    (contributes : R → Prop)
    (inwardSuffices : Prop)
    (sufficient : inwardSuffices)
    (exclusivity : ∀ r, inwardSuffices → ¬ contributes r) :
    ¬ contributes rite := exclusivity _ sufficient

/-- III.87.3, ad 1. Aquinas assigns an indirect role to an exterior practice. Explicit rejection or an act including this rejection can be its proximate effect in the person. -/
theorem a_practice_that_moves_the_person_to_penitence_can_contribute_through_its_effect_on_the_will
    {R P : Type}
    (rite : R)
    (person : P)
    (inclines : R → P → Prop)
    (rejects pardoned : P → Prop)
    (occasion : inclines rite person)
    (disposition : ∀ r p, inclines r p → rejects p)
    (effect : ∀ p, rejects p → pardoned p) :
    rejects person ∧ pardoned person := by
  have h := disposition _ _ occasion
  exact ⟨h,effect _ h⟩

/-- III.87.3, arg. 2. From the common scope of blessed water or striking the breast, the objection argues to the removal of all faults in a single exercise. Its conclusion depends on making application as uniform as the general scope. -/
theorem equal_reference_of_the_practice_to_each_venial_fault_would_imply_discharge_of_all_if_every_personal_obstacle_were_excluded
    {F : Type}
    (firstFault : F)
    (withinScope cleared : F → Prop)
    (common : ∀ f, withinScope f)
    (firstPardon : cleared firstFault)
    (transfer : ∀ f, withinScope f → cleared firstFault → cleared f) :
    ∀ f, cleared f := fun f => transfer f (common f) firstPardon

/-- III.87.3, ad 2. Like insincerity in baptism, an obstacle in the recipient qualifies what an outward practice achieves. The distinction permits two venial faults in a common scope to differ in actual remission. -/
theorem a_single_practice_can_extend_to_both_faults_while_actual_attachment_blocks_its_effect_for_one
    {F : Type}
    (released retained : F)
    (scope attached cleared : F → Prop)
    (common : ∀ f, scope f)
    (attitudes : ¬ attached released ∧ attached retained)
    (efficacy : ∀ f, scope f → ¬ attached f → cleared f)
    (obstacle : ∀ f, attached f → ¬ cleared f) :
    (cleared released ∧ ¬ cleared retained) ∧ released ≠ retained := by
  have a := efficacy _ (common _) attitudes.1
  have n := obstacle _ attitudes.2
  exact ⟨⟨a,n⟩,fun eq => n (eq ▸ a)⟩

/-- III.87.3, arg. 3. First Corinthians 3 supplies the image of passing through fire. The inference assumes that the remission in question requires full payment and that every effective practice must itself bear the matching burden. -/
theorem little_penal_burden_would_preclude_full_discharge_under_an_exclusively_penal_measure_of_the_remedy
    {A : Type}
    (act : A)
    (bearsFullWeight dischargesAll : A → Prop)
    (light : ¬ bearsFullWeight act)
    (measure : ∀ a, dischargesAll a → bearsFullWeight a) :
    ¬ dischargesAll act := fun h => light (measure _ h)

/-- III.87.3, ad 3. Aquinas distinguishes guilt from the entire temporal penalty. A practice can stir charity in different degrees. A mortal-fault-free recipient of blessed water need not thereby attain complete discharge. -/
theorem two_acts_can_agree_in_remission_of_guilt_while_the_fervor_accounting_for_discharge_of_penalty_differs
    {A : Type}
    (less more : A)
    (guiltRemoved allDebtRemoved ferventEnough : A → Prop)
    (remission : guiltRemoved less ∧ guiltRemoved more)
    (degree : ¬ ferventEnough less ∧ ferventEnough more)
    (proportionate : ∀ a, allDebtRemoved a ↔ ferventEnough a) :
    (guiltRemoved less ∧ ¬ allDebtRemoved less) ∧ (guiltRemoved more ∧ allDebtRemoved more) ∧ less ≠ more := by
  have n : ¬ allDebtRemoved less := fun h => degree.1 ((proportionate _).1 h)
  exact ⟨⟨remission.1,n⟩,⟨remission.2,(proportionate _).2 degree.2⟩,fun eq => degree.1 (eq ▸ degree.2)⟩

/-- III.87.3, s. c.. The counterauthority invokes the prayer for forgiveness and the beating of the breast. The believer’s own forgiveness of others is explicit in the longer shared Augustinian passage at IV.16 c.4. Mere recitation cannot guarantee the truthful movement signified. -/
theorem the_lords_prayer_spoken_by_two_people_can_convey_a_truthful_petition_in_one_and_an_unfulfilled_profession_in_the_other
    {P : Type}
    (sincere unyielding : P)
    (recites forgives truthfulPrayer : P → Prop)
    (utterance : recites sincere)
    (otherSays : recites unyielding)
    (performs : forgives sincere)
    (refuses : ¬ forgives unyielding)
    (meaning : ∀ p, truthfulPrayer p ↔ recites p ∧ forgives p) :
    truthfulPrayer sincere ∧ ¬ truthfulPrayer unyielding ∧ ¬ (∀ p, recites p → truthfulPrayer p) := Lombard.the_petition_for_forgiveness_requires_the_truth_of_the_professed_forgiveness_of_others sincere unyielding recites forgives truthfulPrayer utterance otherSays performs refuses meaning

/-- III.87.3, co.. The determination distinguishes sacraments conferring grace, acts expressing detestation, and practices awakening reverence. In recipients capable of free response the first brings such movement, while in the third the rejection is implicit. -/
theorem infused_grace_expressed_in_movement_explicit_rejection_and_fervent_reverence_supply_three_routes_to_the_relevant_condition
    {A : Type}
    (infuses explicit fervent rejects : A → Prop)
    (infusedMovement : ∀ a, infuses a → explicit a ∨ fervent a)
    (expressed : ∀ a, explicit a → rejects a)
    (virtual : ∀ a, fervent a → rejects a) :
    ∀ a, infuses a ∨ explicit a ∨ fervent a → rejects a := by
  have routes := Aquinas.Tertia.explicit_detestation_and_fervent_reverence_can_reach_the_same_penitential_condition A explicit fervent rejects expressed virtual
  intro a h
  exact routes _ (h.elim (infusedMovement a) id)

/-- III.87.4, arg. 1. The gloss invoked by the objection treats the accusers as guilty of grave sin and assigns an effect regarding lighter matters to the ceremonies. The proposed counterexample requires a moral rather than a legal sense of the latter. -/
theorem the_accusers_in_john_eight_would_count_as_counterexamples_if_ceremonial_remission_meant_pardon_of_a_moral_venial_fault
    {P : Type}
    (accuser : P)
    (mortalRemains cleansed venialPardoned : P → Prop)
    (story : mortalRemains accuser ∧ cleansed accuser)
    (identification : ∀ p, cleansed p → venialPardoned p) :
    ∃ p, mortalRemains p ∧ venialPardoned p := ⟨accuser,story.1,identification _ story.2⟩

/-- III.87.4, ad 1. The reply interprets venialia in the gloss as legal irregularities or impurities. A discharge of such a condition has a different object from the venial fault whose moral pardon the objection meant to prove. -/
theorem the_legal_impurity_removed_by_the_ceremony_can_differ_from_the_moral_fault_whose_pardon_requires_grace
    {P X : Type}
    (person : P)
    (impurity fault : X)
    (legal : X → Prop)
    (cleared : P → X → Prop)
    (rite : cleared person impurity)
    (classification : legal impurity ∧ ¬ legal fault)
    (range : ∀ x, cleared person x → legal x) :
    (cleared person impurity ∧ ¬ cleared person fault) ∧ impurity ≠ fault := ⟨⟨rite,fun h => classification.2 (range _ h)⟩,fun eq => classification.2 (eq ▸ classification.1)⟩

/-- III.87.4, arg. 2. The second objection juxtaposes two requirements about new infusion. A counterexample additionally needs a recipient who has a mortal fault and actually receives venial remission without a new infusion. -/
theorem absence_of_new_infusion_would_leave_a_mortal_fault_unremitted_while_a_venial_fault_was_pardoned_if_this_were_possible_in_the_same_recipient
    {P : Type}
    (person : P)
    (venialPardon mortalPardon newGift : P → Prop)
    (venialCase : venialPardon person ∧ ¬ newGift person)
    (mortalRule : ∀ p, mortalPardon p → newGift p) :
    venialPardon person ∧ ¬ mortalPardon person := ⟨venialCase.1,fun h => venialCase.2 (mortalRule _ h)⟩

/-- III.87.4, ad 2. Aquinas insists on an act arising from grace. The absence of a new habitual gift in a person already in grace cannot be transferred to a person in whom a retained mortal fault excludes that very habit. -/
theorem lack_of_a_new_infusion_differs_from_lack_of_the_existing_grace_needed_for_its_act
    {P : Type}
    (person : P)
    (grave habit acts venialPardon : P → Prop)
    (obstacle : grave person)
    (exclusion : ∀ p, grave p → ¬ habit p)
    (requiresAct : ∀ p, venialPardon p → acts p)
    (source : ∀ p, acts p → habit p) :
    ¬ acts person ∧ ¬ venialPardon person := by
  have n : ¬ acts person := fun h => exclusion _ obstacle (source _ h)
  exact ⟨n,fun h => n (requiresAct _ h)⟩

/-- III.87.4, arg. 3. The argument takes greater distance between moral species to imply at least the same separability in remission. The transfer needs that further principle in addition to an instance with two venial faults. -/
theorem transferring_separate_remission_from_two_venial_faults_to_a_venial_and_a_mortal_fault_requires_a_rule_about_distance
    {F : Type}
    (first second mortal : F)
    (further : F → F → F → Prop)
    (separatelyPardoned : F → F → Prop)
    (venialCase : separatelyPardoned first second)
    (distance : further first mortal second)
    (monotone : ∀ x y z, separatelyPardoned x z → further x y z → separatelyPardoned x y) :
    separatelyPardoned first mortal := monotone _ _ _ venialCase distance

/-- III.87.4, ad 3. The reply distinguishes the two effects on the habit of grace. A venial attachment can impede a particular movement without abolishing every movement of charity. A retained mortal offense excludes the underlying habit. -/
theorem retaining_one_venial_fault_can_leave_the_graced_act_by_which_another_is_remitted_while_retaining_a_mortal_fault_cannot
    {P : Type}
    (venialCase graveCase : P)
    (oneVenial retainedGrave acts grace : P → Prop)
    (light : oneVenial venialCase ∧ acts venialCase)
    (grave : retainedGrave graveCase)
    (source : ∀ p, acts p → grace p)
    (exclusion : ∀ p, retainedGrave p → ¬ grace p) :
    (oneVenial venialCase ∧ grace venialCase) ∧ (¬ grace graveCase ∧ ¬ acts graveCase) := by
  have n := exclusion _ grave
  exact ⟨⟨light.1,source _ light.2⟩,n,fun h => n (source _ h)⟩

/-- III.87.4, s. c.. The contrary argument attaches a moral interpretation to the prison and the last coin of Matthew 5. Its literal image gives the condition of departure. The application makes the interpretive links explicit. -/
theorem the_prison_and_the_last_coin_in_matthew_five_require_a_figurative_identification_to_speak_of_mortal_and_venial_guilt
    {P : Type}
    (person : P)
    (released paidLast venialCleared : P → Prop)
    (departure : released person)
    (condition : ∀ p, released p → paidLast p)
    (figure : ∀ p, paidLast p → venialCleared p) :
    paidLast person ∧ venialCleared person := by
  have payment := condition _ departure
  exact ⟨payment,figure _ payment⟩

/-- III.87.4, co.. Romans 4 supplies the ground in grace for divine nonimputation. The gloss includes venial sin in its scope. That premise combines with the exclusion of grace by mortal fault. -/
theorem under_the_gloss_on_the_meaning_of_nonimputation_in_romans_four_even_a_venial_pardon_requires_the_grace_excluded_by_a_retained_grave_fault
    {P : Type}
    (person : P)
    (grave grace nonimputed venialPardoned : P → Prop)
    (obstacle : grave person)
    (exclusion : ∀ p, grave p → ¬ grace p)
    (gloss : ∀ p, venialPardoned p → nonimputed p)
    (paul : ∀ p, nonimputed p → grace p) :
    ¬ venialPardoned person := Aquinas.Tertia.an_unremitted_mortal_fault_excludes_the_grace_required_for_remission_of_a_venial_fault P person grave grace venialPardoned obstacle exclusion (fun p h => paul p (gloss p h))

end Aquinas.ThePracticesOfDailyPenanceAndTheScopeOfRitualCleansing
