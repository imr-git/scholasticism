import Scholasticism.Aquinas.TheBeginningOfPrideAndTheBeginningOfSin

namespace Aquinas.AHeadAsAnOriginAndAsAnEndThatDirects

/-- I-II.84.3, arg. 1. The analogy compares plant roots with the mouth. Exclusive headship follows only by adding a restriction to one primary root. -/
theorem the_inference_from_root_to_a_unique_head_requires_that_every_metaphorical_head_be_the_first_source_of_nourishment
    {V : Type}
    (avarice : V)
    (head root : V → Prop)
    (single : ∀ v, root v → v = avarice)
    (plantAnalogy : ∀ v, head v → root v) :
    ∀ v, head v → v = avarice := fun v h => single v (plantAnalogy v h)

/-- I-II.84.3, ad 1. Lombard’s reading of Gregory has faults mediated by the principal vices issuing from pride. Aquinas uses proximate origin to explain how a secondary source participates in the meaning of head. -/
theorem a_secondary_source_can_be_a_head_for_its_own_followers_while_itself_descending_from_an_earlier_root
    {V : Type}
    (pride head first second : V)
    (capital : V → Prop)
    (origin : V → V → Prop)
    (specific : capital head)
    (descendants : origin head first ∧ origin head second)
    (source : ∀ v, capital v → origin pride v)
    (ancestry : ∀ x y z, origin x y → origin y z → origin x z)
    (distinguish : pride ≠ head) :
    (origin head first ∧ origin head second) ∧ (origin pride first ∧ origin pride second) ∧ pride ≠ head := by
  have r := fun f (h : origin head f) => Lombard.capital_vices_can_mediate_the_origin_of_particular_faults pride f capital origin ⟨head,specific,h⟩ source ancestry
  exact ⟨descendants,⟨r _ descendants.1,r _ descendants.2⟩,distinguish⟩

/-- I-II.84.3, arg. 2. The objection observes organization in a natural body and denies due order to sin. The conclusion needs the extra identification of the relevant orders. -/
theorem the_objection_excludes_headship_from_a_disordered_act_by_treating_every_directive_order_as_due_moral_order
    {A : Type}
    (wrong : A)
    (head orderedDue : A → Prop)
    (defect : ¬ orderedDue wrong)
    (assumption : ∀ a, head a → orderedDue a) :
    ¬ head wrong := fun h => defect (assumption _ h)

/-- I-II.84.3, ad 2. Augustine describes the corruption of measure, form or order. The reply places moral defect on the side of aversion, while the object sought can still explain how one act serves another. -/
theorem loss_of_due_order_and_direction_to_a_partial_good_can_be_true_of_the_same_act_under_different_descriptions
    {A G : Type}
    (act : A)
    (endGood : G)
    (sought serves : A → G → Prop)
    (defect rightlyOrdered : A → Prop)
    (conversion : sought act endGood)
    (aim : ∀ a g, sought a g → serves a g)
    (aversion : defect act)
    (privation : ∀ a, defect a → ¬ rightlyOrdered a) :
    (serves act endGood ∧ ¬ rightlyOrdered act) ∧ ¬ (∀ a g, serves a g → rightlyOrdered a) := by
  have s := aim _ _ conversion
  have n := privation _ aversion
  exact ⟨⟨s,n⟩,fun all => n (all _ _ s)⟩

/-- I-II.84.3, arg. 3. The objection uses the legal sense of capital. Its extension across kinds would frustrate selecting one moral species by the penalty. -/
theorem the_penal_sense_can_range_over_offenses_from_distinct_kinds_and_so_cannot_by_itself_select_a_single_kind
    {A K : Type}
    (first second : A)
    (kind : A → K)
    (incursPenalty : A → Prop)
    (cases : incursPenalty first ∧ incursPenalty second)
    (species : kind first ≠ kind second) :
    ¬ (∃ k, ∀ a, incursPenalty a → kind a = k) := by
  rintro ⟨k,h⟩
  exact species ((h _ cases.1).trans (h _ cases.2).symm)

/-- I-II.84.3, ad 3. The reply limits what the objection actually established. A simple interpretation of the two criteria exhibits the missing implication. -/
theorem the_penalty_sense_of_capital_supplies_no_inference_to_the_directive_sense_without_a_connection_between_their_criteria
    {A : Type}
    (penal other : A)
    (distinct : penal ≠ other) :
    ∃ directs : A → Prop, directs other ∧ ¬ directs penal := ⟨fun a => a = other,rfl,distinct⟩

/-- I-II.84.3, s. c.. Gregory first calls pride queen, then enumerates vainglory among her offspring and explains that the pursuit of a vain name gives rise to envy at a rival’s success. -/
theorem gregorys_sequence_from_vainglory_to_envy_supplies_a_concrete_secondary_origin_in_the_enumeration
    {V : Type}
    (pride glory envy : V)
    (childOf : V → V → Prop)
    (givesRise : V → V → Prop)
    (queen : childOf glory pride)
    (rival : childOf envy glory)
    (direction : ∀ x y, childOf y x → givesRise x y)
    (distinct : glory ≠ pride) :
    (givesRise pride glory ∧ givesRise glory envy) ∧ ¬ (∀ v, givesRise v envy → v = pride) := by
  have g := direction _ _ rival
  exact ⟨⟨direction _ _ queen,g⟩,fun all => distinct (all _ g)⟩

/-- I-II.84.3, co.. An art concerned with an end directs the subordinate activities serving it. The determination extends the analogy to one specific motive directing distinct actions. -/
theorem two_distinct_subordinate_acts_can_have_one_directive_vice_when_they_serve_the_same_characteristic_end
    {V A : Type}
    (head : V)
    (first second : A)
    (forEnd guidedBy : A → V → Prop)
    (capital : V → Prop)
    (chief : capital head)
    (subordinate : forEnd first head ∧ forEnd second head)
    (authority : ∀ a h, capital h → forEnd a h → guidedBy a h)
    (different : first ≠ second) :
    (guidedBy first head ∧ guidedBy second head) ∧ ¬ (∀ a b, guidedBy a head → guidedBy b head → a = b) := by
  have r := fun a h => Aquinas.MoralCapitalVices.a_capital_vice_directs_other_faults_by_the_end forEnd guidedBy capital head a chief h authority
  have a := r first subordinate.1
  have b := r second subordinate.2
  exact ⟨⟨a,b⟩,fun all => different (all _ _ a b)⟩

end Aquinas.AHeadAsAnOriginAndAsAnEndThatDirects
