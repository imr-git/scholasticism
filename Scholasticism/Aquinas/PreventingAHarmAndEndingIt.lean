import Scholasticism.Aquinas.MoralFearObjects
import Scholasticism.Aquinas.TheDueCircumstanceAndTheIntendedEnd

namespace Aquinas.PreventingAHarmAndEndingIt

/-- A possibility of avoiding a harm before its onset is compatible
with the impossibility of removing it once it has arrived. The scope
of the missing remedy is essential to the first objection. -/
theorem a_harm_that_cannot_be_cured_can_leave_open_the_hope_needed_for_fear
    {E : Type} (threat certain : E) (canAvert canCure stillHopes fearful imminentEvil : E → Prop)
    (preventable : canAvert threat ∧ ¬ canCure threat) (closed : ¬ canAvert certain)
    (prospect : ∀ e, stillHopes e ↔ canAvert e)
    (requiresHope : ∀ e, fearful e → stillHopes e)
    (danger : imminentEvil threat) (inView : ∀ e, imminentEvil e → stillHopes e → ¬ canCure e → fearful e) :
    (stillHopes threat ∧ fearful threat ∧ ¬ canCure threat) ∧ (¬ stillHopes certain ∧ ¬ fearful certain) ∧
      ¬ (∀ e, ¬ canCure e → ¬ fearful e) := by
  have hope := (prospect threat).2 preventable.1
  have fear := inView threat danger hope preventable.2
  have ended := fun h : stillHopes certain => closed ((prospect certain).1 h)
  exact ⟨⟨hope,fear,preventable.2⟩,⟨ended,fun h => ended (requiresHope certain h)⟩,fun all => all threat preventable.2 fear⟩

/-- The article moves from lack or difficulty of relief to the perceived
duration of the harm. An expectation of great duration can prove false
and still help explain why the prospect was feared. -/
theorem the_anticipated_duration_of_a_hard_to_remedy_harm_can_increase_fear_even_if_relief_later_comes
    {E : Type} (e : E) (hardToCure appearsLasting judgedGraver fearedMore actuallyLasts : E → Prop)
    (hard : hardToCure e) (expectation : ∀ x, hardToCure x → appearsLasting x)
    (burden : ∀ x, appearsLasting x → judgedGraver x) (response : ∀ x, judgedGraver x → fearedMore x)
    (relief : ¬ actuallyLasts e) :
    (appearsLasting e ∧ fearedMore e ∧ ¬ actuallyLasts e) ∧ ¬ (∀ x, fearedMore x → actuallyLasts x) := by
  have fear := MoralFearObjects.irremediability_increases_fear_by_duration hardToCure appearsLasting judgedGraver
    fearedMore e hard expectation burden response
  exact ⟨⟨expectation e hard,fear,relief⟩,fun all => relief (all e fear)⟩

/-- A constant positive burden per period is an explicit interpretation
of suffering the same thing for twice the time. The unbounded assertion
concerns the sequence of finite periods, without assigning infinity a
natural-number value or measuring all evils on a single scale. -/
theorem doubling_the_time_doubles_a_constant_burden_and_its_finite_totals_have_no_upper_bound
    (rate periods : Nat) (positive : 0 < rate) :
    (periods + periods) * rate = periods * rate + periods * rate ∧
    (∀ bound, ∃ length, bound < length * rate) := by
  refine ⟨Nat.add_mul _ _ _,?_⟩
  intro bound
  exact ⟨bound+1,Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) (Nat.le_mul_of_pos_right (bound+1) positive)⟩

/-- Death can be regarded as naturally irreversible without being
feared at every time. The second reply invokes the earlier distinction
between knowledge that death will occur and its appearance as near. -/
theorem natural_irreversibility_does_not_supply_the_missing_proximity_in_the_example_of_death
    {P : Type} (p : P) (knowsDeath seesNear fears recognizesNoReturn : P → Prop)
    (knows : knowsDeath p) (distant : ¬ seesNear p) (needsNear : ∀ x, fears x → seesNear x)
    (natural : recognizesNoReturn p) :
    (knowsDeath p ∧ recognizesNoReturn p ∧ ¬ fears p) ∧ ¬ (∀ x, recognizesNoReturn x → fears x) := by
  have earlier := MoralFearObjects.natural_death_when_it_seems_remote knowsDeath seesNear fears p knows distant needsNear
  exact ⟨⟨earlier.1,natural,earlier.2⟩,fun all => earlier.2 (all p natural)⟩

/-- Aristotle's white thing and Cajetan's heat have a degree that is
independent of duration. The comparison in the determination concerns
the circumstance of experiencing a fixed degree for longer. -/
theorem equal_intrinsic_degree_can_be_preserved_when_the_duration_and_total_exposure_increase
    (degree brief prolonged : Nat) (positive : 0 < degree) (later : brief < prolonged) :
    ∃ quality exposure : Nat → Nat,
      quality brief = quality prolonged ∧ exposure brief < exposure prolonged ∧
      ¬ (∀ s t, quality s = quality t → exposure s = exposure t) := by
  have increases := Nat.mul_lt_mul_of_pos_right later positive
  exact ⟨fun _ => degree,fun duration => duration * degree,rfl,increases,
    fun all => Nat.ne_of_lt increases (all brief prolonged rfl)⟩

/-- The comparison between remedies is made for a feared evil.
Two views can agree that recovery would be difficult while differing
about the ability to escape in the first place. -/
theorem the_same_difficulty_of_recovery_leaves_prevention_undetermined :
    ∃ canPrevent hardToCure : Bool → Prop,
      (∀ b, hardToCure b) ∧ canPrevent true ∧ ¬ canPrevent false ∧
      ¬ (∀ b, hardToCure b → ¬ canPrevent b) := by
  refine ⟨fun b => b = true,fun _ => True,fun _ => trivial,rfl,by decide,?_⟩
  exact fun all => all true trivial rfl

/-- I-II.18.3 supplies the earlier argument about a time condition
outside the specification of a kind. Here its two instances are
episodes of the same harm distinguished by duration and burden. -/
theorem a_temporal_circumstance_can_make_one_instance_of_the_same_kind_of_harm_graver
    {E K : Type} (long short : E) (kind : E → K) (prolonged : E → Prop) (burden : E → Nat)
    (species : kind long = kind short) (lasts : prolonged long) (brief : ¬ prolonged short)
    (difference : burden short < burden long) :
    (kind long = kind short ∧ long ≠ short ∧ burden short < burden long) ∧
    ¬ (∀ a b, kind a = kind b → (prolonged a ↔ prolonged b)) := by
  have circumstance := TheDueCircumstanceAndTheIntendedEnd.an_accident_can_belong_to_the_deed_without_entering_its_essential_description
    long short kind prolonged species lasts brief
  exact ⟨⟨species,circumstance.1,difference⟩,circumstance.2⟩

end Aquinas.PreventingAHarmAndEndingIt
