import Scholasticism.Aquinas.MoralDelightCauses

namespace Aquinas.ThePsalmOfRemembranceAndHopeDeferred

/-- I-II.32.3 co., ad 1. The three modes of presence are instantiated
at a fixed good: actual attainment, an estimated power of attainment,
and presence in apprehension alone. The order is an order of these
modes, holding fixed the good whose presence is compared. -/
inductive Presence where
  | remembered | hopedFor | attained
  deriving DecidableEq

def degree : Presence → Nat
  | .remembered => 0
  | .hopedFor => 1
  | .attained => 2

theorem the_order_of_presence_ranks_hope_between_recollection_and_actual_attainment
    (greaterJoy : Presence → Presence → Prop)
    (measure : ∀ a b, degree b < degree a → greaterJoy a b) :
    greaterJoy .attained .hopedFor ∧ greaterJoy .hopedFor .remembered ∧
      greaterJoy .attained .remembered :=
  Aquinas.MoralDelightCauses.present_possession_hope_and_memory
    (fun a b => degree b < degree a) greaterJoy .attained .hopedFor .remembered
    (by decide) (by decide) measure (fun _ _ _ h k => Nat.lt_trans k h)

/-- I-II.32.3 arg. 1, co., ad 1. What has ceased to be present in fact
can be present to memory now. An anticipated good can be taken as
attainable although the expectation eventually proves mistaken. -/
theorem remembered_and_expected_goods_can_be_present_in_thought_without_present_or_future_possession :
    ∃ recollect expects acquiredNow eventuallyAcquired represented estimatedReach : Bool → Prop,
      (recollect false ∧ represented false ∧ ¬ acquiredNow false) ∧
      (expects true ∧ represented true ∧ estimatedReach true ∧ ¬ acquiredNow true ∧ ¬ eventuallyAcquired true) ∧
      ¬ (∀ g, estimatedReach g → eventuallyAcquired g) := by
  refine ⟨fun g => g = false, fun g => g = true, fun _ => False, fun _ => False,
    fun _ => True, fun g => g = true, ⟨rfl,trivial,id⟩, ⟨rfl,trivial,rfl,id,id⟩, ?_⟩
  exact fun all => all true rfl

/-- I-II.32.3 s.c. Romans 12 and the psalm supply independent witnesses.
If the second testimony attests groaning alone, it does not by itself
entail a remembered joy. The other witness can still stand. -/
theorem the_psalm_read_as_rejoicing_supplies_a_witness_that_a_report_of_groaning_alone_does_not
    {P : Type} (psalmist : P) (remembers hopes rejoices : P → Prop)
    (psalm : remembers psalmist ∧ rejoices psalmist) (command : Prop) (paul : command)
    (canFulfil : command → ∃ p, hopes p ∧ rejoices p) :
    ((∃ p, remembers p ∧ rejoices p) ∧ (∃ p, hopes p ∧ rejoices p)) ∧
    (∃ (rem groans glad hopeful : Bool → Prop), (rem false ∧ groans false) ∧
      (hopeful true ∧ glad true) ∧ ¬ ∃ p, rem p ∧ glad p) := by
  refine ⟨⟨⟨psalmist,psalm⟩,canFulfil paul⟩,fun p => p = false,fun p => p = false,
    fun p => p = true,fun p => p = true,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  rintro ⟨p,h,k⟩
  exact Bool.noConfusion (h.symm.trans k)

/-- I-II.32.3 arg. 2, ad 2. The present estimate of a future good
and its continued absence while a person waits can produce different
affections at once. Proverbs speaks to the latter respect. -/
theorem hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person
    {G : Type} (g : G) (goodExpected waiting held glad grieves : G → Prop)
    (prospect : goodExpected g) (delay : waiting g) (unfulfilled : ¬ held g)
    (fromHope : ∀ x, goodExpected x → glad x)
    (fromDelay : ∀ x, waiting x → ¬ held x → grieves x) :
    glad g ∧ grieves g ∧ ¬ held g ∧ ¬ (∀ x, grieves x → ¬ glad x) := by
  have j := fromHope g prospect
  have s := fromDelay g delay unfulfilled
  exact ⟨j,s,unfulfilled,fun all => all g s j⟩

/-- I-II.32.3 arg. 3, ad 3. Love and longing can make a good pleasant
in apprehension without an estimate that obtaining it is in one's
power. The further condition in hope differentiates its causal role. -/
theorem the_pleasure_of_loving_and_desiring_can_precede_any_prospect_of_attainment :
    ∃ loves longs hopes attainable enjoys : Bool → Prop,
      (∀ t, hopes t ↔ longs t ∧ attainable t) ∧
      (loves false ∧ longs false ∧ enjoys false ∧ ¬ hopes false) ∧
      (loves true ∧ longs true ∧ enjoys true ∧ hopes true) := by
  refine ⟨fun _ => True,fun _ => True,fun t => t = true,fun t => t = true,
    fun _ => True,?_,⟨trivial,trivial,trivial,by decide⟩,⟨trivial,trivial,trivial,rfl⟩⟩
  intro t; cases t <;> decide

end Aquinas.ThePsalmOfRemembranceAndHopeDeferred
