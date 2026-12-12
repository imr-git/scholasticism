import Scholasticism.Aquinas.MoralGifts

namespace Aquinas.ThePhysiciansApprenticeAndTheInheritanceOfTheChildren

/-- I-II.68.2 arg. 1 and ad 1. The objection moves from a higher mode of acting to an optional class of works. Holding the work fixed refutes that passage. -/
theorem a_commanded_work_can_be_performed_under_a_higher_direction
    {W : Type} (work : W) :
    ∃ (obligatory : W → Prop) (directed : W → Bool → Prop),
      obligatory work ∧ directed work true ∧ ¬ (∀ w, directed w true → ¬ obligatory w) :=
  ⟨fun w => w = work, fun w _ => w = work, rfl, rfl, fun rule => rule work rfl rfl⟩

/-- I-II.68.2 arg. 2 and ad 2. A disposition concerning each human and divine object can coexist with a dependence on guidance for acting toward a supernatural end. -/
theorem covering_every_object_does_not_entail_every_required_mode_of_action : 
    ∃ (disposed : Bool → Prop) (canAct : Bool → Bool → Prop),
      (∀ object, disposed object) ∧ canAct true true ∧ ¬ canAct true false := by
  exact ⟨fun _ => True, fun object guided => object = false ∨ guided = true,
    fun _ => trivial, Or.inr rfl, fun h => h.elim Bool.noConfusion Bool.noConfusion⟩

/-- I-II.68.2 arg. 3 and ad 3. The distinction between knowing a defect and being able to remedy it matters. Universal coverage by rational remedies fails when either prerequisite is missing in one case. -/
theorem a_single_defect_beyond_human_knowledge_or_power_defeats_an_all_sufficient_remedy
    {D : Type} (knows canRemove humanRemedy divineRemedy : D → Prop) (d : D)
    (limit : ¬ knows d ∨ ¬ canRemove d)
    (conditions : ∀ x, humanRemedy x → knows x ∧ canRemove x)
    (divine : ∀ x, divineRemedy x) :
    (¬ ∀ x, humanRemedy x) ∧ ∃ x, divineRemedy x ∧ ¬ humanRemedy x := by
  have gap : ¬ humanRemedy d := fun h => limit.elim
    (fun unknown => unknown (conditions d h).1) (fun unable => unable (conditions d h).2)
  exact ⟨fun all => gap (all d), d, divine d, gap⟩

/-- I-II.68.2 s.c. The two authorities give necessity at the ends. A counterexample to inference by order alone isolates the premise needed to extend their testimony to the intermediate gifts. -/
theorem necessity_at_both_ends_requires_a_further_rule_to_reach_the_middle_gifts
    (necessary : Nat → Prop) (fear : necessary 0) (wisdom : necessary 6)
    (connected : necessary 0 → necessary 6 → ∀ i, i ≤ 6 → necessary i) :
    (∀ i, i ≤ 6 → necessary i) ∧
      ∃ profile : Nat → Prop, profile 0 ∧ profile 6 ∧ ¬ profile 3 := by
  refine ⟨connected fear wisdom, fun i => i = 0 ∨ i = 6, Or.inl rfl, Or.inr rfl, ?_⟩
  decide

/-- I-II.68.2 co. With the relevant instruction absent the apprentice cannot act in the way the trained physician can. The greater dignity of a capacity does not imply a more complete possession of it. -/
theorem a_physicians_ability_and_an_apprentices_dependence_are_relative_to_the_art
    {A : Type} (physician pupil : A) (practises instructed : A → Prop)
    (trained : practises physician) (unassisted : ¬ instructed pupil)
    (need : practises pupil → instructed pupil) :
    (practises physician ∧ ¬ practises pupil) ∧ physician ≠ pupil := by
  have gap : ¬ practises pupil := fun h => unassisted (need h)
  exact ⟨⟨trained, gap⟩, fun same => gap (same ▸ trained)⟩

/-- I-II.68.2 co. Action by the natural light is compatible with God's operation in every voluntary act. Additional prompting is not required for every connatural act. -/
theorem natural_action_without_special_prompting_can_still_depend_on_divine_operation
    {A : Type} (acts concurs speciallyPrompted : A → Prop) (a : A)
    (naturalAct : acts a) (firstCause : ∀ x, acts x → concurs x) (ordinary : ¬ speciallyPrompted a) :
    (acts a ∧ concurs a) ∧ ¬ (∀ x, acts x → speciallyPrompted x) :=
  ⟨⟨naturalAct, firstCause a naturalAct⟩, fun rule => ordinary (rule a naturalAct)⟩

/-- I-II.68.2 co. Paul moves from those led to sons and heirs. Aquinas also holds that no one attains the inheritance without the Spirit's leading. This additional direction is needed for necessity. -/
theorem the_promise_to_children_requires_the_leading_premise_for_the_converse
    {A : Type} (inherits led receptive : A → Prop) (a : A) (endAttained : inherits a)
    (onlyLed : ∀ x, inherits x → led x) (gift : ∀ x, led x → receptive x) :
    (led a ∧ receptive a) ∧
      ∃ (follows heir : Bool → Prop), (∀ x, follows x → heir x) ∧ ¬ (∀ x, heir x → follows x) := by
  have ready := MoralGifts.divine_leading_requires_receptivity_to_the_spirit inherits led receptive
    a endAttained onlyLed gift
  exact ⟨⟨onlyLed a endAttained, ready⟩, fun x => x = true, fun _ => True,
    fun _ _ => trivial, fun rule => Bool.noConfusion (rule false trivial)⟩

/-- I-II.68.2 s.c. The corresponding Greek sentence predicates unjustifiability of anger. Even granting an exclusion at the level of the person, it fails to imply the Latin condition that every justified person has fear. -/
theorem excluding_unjust_anger_does_not_supply_a_universal_requirement_of_fear :
    ∃ justified fears unjustAnger : Bool → Prop,
      (∀ p, unjustAnger p → ¬ justified p) ∧
      ¬ (∀ p, justified p → fears p) := by
  exact ⟨fun p => p = true, fun _ => False, fun p => p = false,
    fun p anger just => Bool.noConfusion (anger.symm.trans just),
    fun rule => rule true rfl⟩

end Aquinas.ThePhysiciansApprenticeAndTheInheritanceOfTheChildren
