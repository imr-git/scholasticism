universe u

namespace Aquinas

/-- ST I–II, q. 112, a. 1. A principal cause acts by its own power.
    The effect of grace exceeds the unaided power of every creature. -/
theorem principal_cause_of_grace_is_god {Agent : Type u} {god : Agent}
    {created withinOwnPower principal : Agent → Prop}
    (creator_or_creature : ∀ a, a = god ∨ created a)
    (principal_power : ∀ a, principal a → withinOwnPower a)
    (grace_exceeds_nature : ∀ a, created a → ¬ withinOwnPower a) :
    ∀ a, principal a → a = god := by
  intro a h
  cases creator_or_creature a with
  | inl divine => exact divine
  | inr creature => exact (grace_exceeds_nature a creature (principal_power a h)).elim

/-- ST III, q. 62, a. 1, corpus and ad 3. All causal predicates concern the
    same effect of grace. The reading of Titus 3:5 supplies a genuine operation
    through the washing. The division of efficient causes supplies its mode. -/
theorem baptism_is_an_instrument
    {Agent : Type u} (god washing : Agent)
    (savedThroughWashing : Prop) (actsThrough : Agent → Agent → Prop)
    (efficient principal instrumental : Agent → Prop)
    (titus_3_5 : savedThroughWashing)
    (aquinas_reading : savedThroughWashing → actsThrough god washing)
    (operation : ∀ a i, actsThrough a i → efficient i)
    (causal_division : ∀ i, efficient i → principal i ∨ instrumental i)
    (principal_grace : ∀ i, principal i → i = god)
    (created_washing : washing ≠ god) :
    instrumental washing ∧ ¬ principal washing := by
  have secondary : ¬ principal washing := fun h => created_washing (principal_grace washing h)
  have causes := operation god washing (aquinas_reading titus_3_5)
  refine ⟨?_, secondary⟩
  cases causal_division washing causes with
  | inl primary => exact (secondary primary).elim
  | inr instrument => exact instrument

/-- The conclusion of I–II.112.1 supplies the principal-cause premise of
    III.62.1. This proof stays within Aquinas's own theory. -/
theorem baptismal_efficacy_from_created_power
    {Agent : Type u} {god washing : Agent} {created withinOwnPower : Agent → Prop}
    {savedThroughWashing : Prop} {actsThrough : Agent → Agent → Prop}
    {efficient principal instrumental : Agent → Prop}
    (division : ∀ a, a = god ∨ created a)
    (ownPower : ∀ a, principal a → withinOwnPower a)
    (exceeds : ∀ a, created a → ¬ withinOwnPower a)
    (titus : savedThroughWashing)
    (reading : savedThroughWashing → actsThrough god washing)
    (operation : ∀ a i, actsThrough a i → efficient i)
    (modes : ∀ i, efficient i → principal i ∨ instrumental i)
    (distinction : washing ≠ god) :
    efficient washing ∧ instrumental washing ∧ ¬ principal washing := by
  have onlyGod := principal_cause_of_grace_is_god division ownPower exceeds
  exact ⟨operation god washing (reading titus),
    baptism_is_an_instrument god washing savedThroughWashing actsThrough efficient
      principal instrumental titus reading operation modes onlyGod distinction⟩

/-- A sign can accompany the gift on every occasion without being an efficient
    cause. False denotes the principal agent and true the created token. -/
theorem accompanying_sign_can_lack_efficacy :
    ∃ (signOccurs graceGiven : Unit → Prop) (actsThrough : Bool → Bool → Prop)
      (efficient principal instrumental : Bool → Prop),
      signOccurs () ∧ graceGiven () ∧ (∀ e, signOccurs e → graceGiven e) ∧
      principal false ∧ (∀ a i, actsThrough a i → efficient i) ∧
      (∀ i, efficient i → principal i ∨ instrumental i) ∧
      (∀ i, principal i → i = false) ∧
      (true : Bool) ≠ false ∧ ¬ actsThrough false true ∧ ¬ instrumental true := by
  let present : Unit → Prop := fun _ => True
  let divine : Bool → Prop := fun i => i = false
  exact ⟨present, present, fun _ _ => False, divine, divine, fun _ => False,
    True.intro, True.intro, fun _ h => h, rfl, fun _ _ h => h.elim,
    fun _ h => Or.inl h, fun _ h => h, Bool.noConfusion, id, id⟩

end Aquinas
