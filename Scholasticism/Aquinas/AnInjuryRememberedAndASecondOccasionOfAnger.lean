import Scholasticism.Aquinas.MoralAngerEffects

namespace Aquinas.AnInjuryRememberedAndASecondOccasionOfAnger

/-- Aquinas moves from the experienced presence of a contrary to the violence
of the movement to repel it. The explanation of blood and vital spirits depends
on his further premise assigning heat to pursuit and cold to withdrawal. -/
theorem a_present_wrong_can_explain_the_bodily_heat_of_a_vehement_pursuit_of_redress
    {E : Type} (angry pressed pursues vehement heat outward : E → Prop) (e : E)
    (passion : angry e) (present : ∀ x, angry x → pressed x)
    (redress : ∀ x, angry x → pursues x) (force : ∀ x, pressed x → vehement x)
    (correspondence : ∀ x, pursues x → vehement x → heat x)
    (signs : ∀ x, heat x → outward x) : heat e ∧ outward e := by
  have state := MoralAngerEffects.heat_of_anger_in_aquinas_physiology angry pursues vehement heat
    e passion (fun x h => ⟨redress x h, force x (present x h)⟩) correspondence
  exact ⟨state, signs e state⟩

/-- Gregory's agitated speaker can make an audible outcry and still fail to
recognize a familiar person or grasp what his own words mean. -/
theorem an_outcry_and_visible_signs_need_not_establish_recognition_or_understanding
    {E : Type} (cries sign recognizes understands : E → Prop) (e : E)
    (voice : cries e) (body : sign e) (confusion : ¬ recognizes e ∧ ¬ understands e) :
    (cries e ∧ sign e) ∧ ¬ (∀ x, sign x → recognizes x) ∧ ¬ (∀ x, cries x → understands x) :=
  ⟨⟨voice, body⟩, fun h => confusion.1 (h e body), fun h => confusion.2 (h e voice)⟩

/-- Need reveals the existing love. Its causal priority is compatible with greater
felt intensity in resisting a particular injury to the excellence that was loved. -/
theorem the_love_already_present_can_be_more_keenly_felt_when_its_good_is_harmed
    {E G : Type} (beloved : E → G) (loves injured reacts : E → Prop) (felt : E → Nat)
    (quiet hurt : E) (same : beloved quiet = beloved hurt) (prior : loves quiet ∧ loves hurt)
    (loss : injured hurt) (answer : ∀ e, loves e → injured e → reacts e)
    (revelation : ∀ a b, beloved a = beloved b → loves a → reacts b → felt a < felt b) :
    reacts hurt ∧ felt quiet < felt hurt ∧ ¬ (∀ a b, beloved a = beloved b → felt a = felt b) := by
  have reply := answer hurt prior.2 loss
  have more := revelation quiet hurt same prior.1 reply
  exact ⟨reply, more, fun h => Nat.ne_of_lt more (h quiet hurt same)⟩

/-- Sweetness in possessing a loved good and bitterness in pursuing punishment
can both have bodily heat. The material sign leaves the formal tendencies open. -/
theorem heat_in_the_loving_and_the_angry_person_does_not_settle_the_end_pursued
    {E : Type} (hot sweet bitter : E → Prop) (love anger : E)
    (gentle : hot love ∧ sweet love) (penal : hot anger ∧ bitter anger)
    (opposed : ∀ x, bitter x → ¬ sweet x) :
    love ≠ anger ∧ ¬ (∀ x, hot x → sweet x) ∧ ¬ (∀ x, hot x → ¬ bitter x) := by
  have harsh := opposed anger penal.2
  exact ⟨fun h => harsh (h ▸ gentle.2), fun h => harsh (h anger penal.1), fun h => h anger penal.1 penal.2⟩

/-- At equal elapsed time a cause can decay or be renewed. The fourth number
models the fire comparison: a more intense fire can exhaust the same fuel sooner.
The numbers exhibit compatible claims, without purporting to measure passions. -/
theorem an_unrenewed_memory_and_a_repeated_injury_need_not_give_the_same_history :
    let fading := fun t : Nat => 4 - t
    let renewed := fun t : Nat => 4 + t
    let fuel := fun intensity t : Nat => 4 - intensity * t
    fading 1 > fading 2 ∧ fading 4 = 0 ∧ renewed 1 < renewed 2 ∧
    fuel 2 2 = 0 ∧ 0 < fuel 1 2 := by decide

/-- A second, graver injury can lower the first estimate as well as divide the
power directed at it. The total can rise while anger with the original offender falls. -/
theorem a_greater_second_anger_can_add_to_the_total_and_lessen_anger_with_the_first_offender :
    let previous : Nat := 4
    let firstAfter : Nat := 2
    let secondAfter : Nat := 6
    (firstAfter < previous ∧ previous < secondAfter) ∧ previous < firstAfter + secondAfter ∧
    ¬ (previous ≤ firstAfter) := by decide

/-- In the last reply division of the available impulse and reassessment of the
earlier injury are distinct grounds. The second injury can raise total activation
despite a decline in both the first share and the first comparative estimate. -/
theorem dividing_attention_and_revising_the_first_estimate_can_each_weaken_anger_at_its_first_object
    (old diverted second firstEstimate revisedEstimate : Nat)
    (division : 0 < diverted ∧ diverted ≤ old) (greater : old < second)
    (comparison : old < second → revisedEstimate < firstEstimate) :
    (old - diverted < old ∧ revisedEstimate < firstEstimate) ∧ old < (old - diverted) + second := by
  have revised := comparison greater
  omega

/-- The comparative claim requires an order-preserving correspondence as well as
the existence of a bodily change. These hypotheses reconstruct Aquinas's account
of a present contrary eliciting the most vehement pursuit in the comparison. -/
theorem the_comparative_claim_about_heat_requires_a_comparison_of_the_strength_of_pursuits
    {E : Type} (strength heat : E → Nat) (pursuit : E → Prop) (anger : E)
    (active : pursuit anger) (contrary : ∀ e, pursuit e → strength e ≤ strength anger)
    (correspondence : ∀ e f, pursuit e → pursuit f → strength e ≤ strength f → heat e ≤ heat f)
    (withdrawal : ∀ e, ¬ pursuit e → heat e ≤ heat anger) :
    ∀ e, heat e ≤ heat anger := by
  intro e
  by_cases hp : pursuit e
  · exact correspondence e anger hp active (contrary e hp)
  · exact withdrawal e hp

end Aquinas.AnInjuryRememberedAndASecondOccasionOfAnger
