import Scholasticism.Aquinas.MoralVirtueConnection

namespace Aquinas.OrdinaryVirtueAndReadinessForGreatExpenditure

/-- I-II.65.1, objections 1 and 3, response. A restricted field of practice or
study can yield proficiency in one subject while leaving the other untouched. -/
theorem proficiency_in_separate_matters_does_not_by_itself_connect_them :
    ∃ (practised inclined : Bool → Prop), (∀ v, practised v ↔ inclined v) ∧
      inclined true ∧ ¬ inclined false := by
  exact ⟨(· = true), (· = true), fun _ => Iff.rfl, rfl, Bool.noConfusion⟩

/-- I-II.65.1 co. Gregory's account treats the four virtues as general
conditions of a good act. Firmness on its own does not vindicate the act. -/
theorem firmness_without_moderation_cannot_meet_the_four_conditions
    {A : Type} (firm moderate upright discerning : A → Prop) (act : A)
    (steadfast : firm act) (immoderate : ¬ moderate act) :
    firm act ∧ ¬ (discerning act ∧ upright act ∧ moderate act ∧ firm act) :=
  ⟨steadfast, fun all => immoderate all.2.2.1⟩

/-- I-II.65.1 co. On the division by matters, articles 58.4-5 give both
directions of the bridge through prudence. Separate premises express what
counts as good choice and how a due end is habitually received in each field. -/
theorem good_choice_in_one_matter_and_the_ends_of_prudence_connect_the_perfections
    {A V : Type} (perfect chooses judges rightParticular rightEnd : A → V → Prop)
    (prudent : A → Prop) (agent : A) (given : V) (formed : perfect agent given)
    (choice : ∀ x v, perfect x v → chooses x v)
    (means : ∀ x v, chooses x v → judges x v)
    (deliberation : ∀ x v, judges x v → prudent x)
    (scope : ∀ x v, prudent x → rightParticular x v)
    (principles : ∀ x v, rightParticular x v → rightEnd x v)
    (formation : ∀ x v, prudent x → rightEnd x v → perfect x v) :
    ∀ v, perfect agent v := by
  apply MoralVirtueConnection.perfect_moral_virtues_are_connected_through_prudence
    perfect rightEnd prudent agent given formed
  · intro x v hv
    exact (MoralVirtueDivision.good_choice_requires_prudence_and_first_principles
      (fun a => perfect a v) (fun a => chooses a v) (fun a => judges a v)
      prudent (fun a => rightParticular a v) x hv (fun a => choice a v)
      (fun a => means a v) (fun a => deliberation a v) (fun a => scope a v)).1
  · intro x hp v
    exact MoralVirtueDivision.practical_reason_requires_well_disposed_ends prudent
      (fun a => rightParticular a v) (fun a => rightEnd a v) (fun a => rightEnd a v)
      x hp (fun a => scope a v) (fun a => principles a v) (fun _ h => h)
  · exact formation

/-- I-II.65.1 co., ad 1 and ad 4. The end governing one class of acts is
among the principles of the same practical wisdom required by all. -/
theorem disorder_in_one_end_leaves_room_for_local_self_control_but_excludes_perfect_virtue
    {V : Type} (restrained requiredEnd perfect : V → Prop) (prudent : Prop) (anger desire : V)
    (selfControl : restrained anger) (defect : ¬ requiredEnd desire)
    (principles : prudent → ∀ v, requiredEnd v) (choice : ∀ v, perfect v → prudent) :
    restrained anger ∧ ¬ prudent ∧ ∀ v, ¬ perfect v := by
  have impaired : ¬ prudent := fun h => defect (principles h desire)
  exact ⟨selfControl, impaired, fun v h => impaired (choice v h)⟩

/-- I-II.65.1 ad 1-2. The liberal person's readiness has content in a future
with the means and a little exercise. It need not be present possession of
the acquired habit of magnificence. -/
theorem readiness_for_magnificence_permits_a_later_acquisition
    {S : Type} (resources exercised magnificent : S → Prop)
    (accessible : S → S → Prop) (now later : S)
    (presentLack : ¬ magnificent now)
    (preparation : ∀ s, accessible now s → resources s → exercised s → magnificent s)
    (occasion : accessible now later) (wealth : resources later) (practice : exercised later) :
    ¬ magnificent now ∧ magnificent later ∧ now ≠ later := by
  have acquired := preparation later occasion wealth practice
  exact ⟨presentLack, acquired, fun h => presentLack (h.symm ▸ acquired)⟩

/-- I-II.65.1 ad 3. An understanding of principles is common to sciences.
A common necessary condition entails neither mastery of the other science nor
a converse dependence of first principles on its conclusions. -/
theorem a_common_first_principle_can_support_separately_possessed_sciences :
    ∃ (principles first second : Bool → Prop),
      (∀ x, first x → principles x) ∧ (∀ x, second x → principles x) ∧
      (∃ x, first x ∧ ¬ second x) ∧ (∃ x, principles x ∧ ¬ first x) := by
  exact ⟨fun _ => True, (· = true), (· = false), fun _ _ => trivial,
    fun _ _ => trivial, ⟨true, rfl, Bool.noConfusion⟩, ⟨false, trivial, Bool.noConfusion⟩⟩

/-- I-II.65.1 ad 4. A false common principle can defeat a geometric science
while leaving an individual correct judgment intact. -/
theorem a_correct_particular_judgment_is_compatible_with_lacking_the_principle_of_a_science
    {S : Type} (accepts : S → Prop) (geometer localVerdict : Prop) (wholeAndPart : S)
    (correct : localVerdict) (mistake : ¬ accepts wholeAndPart)
    (required : geometer → accepts wholeAndPart) : localVerdict ∧ ¬ geometer :=
  ⟨correct, fun h => mistake (required h)⟩

/-- The positive branch of I-II.65.1 ad 1 uses two premises: ordinary life
provides recurring occasions and sustained good practice forms the habit. -/
theorem good_practice_throughout_ordinary_life_establishes_habits_in_the_matters_it_repeatedly_supplies
    {V : Type} (ordinary recurring practisedWell acquired : V → Prop) (rare : V)
    (life : ∀ v, ordinary v → recurring v)
    (exercise : ∀ v, ordinary v → practisedWell v)
    (formation : ∀ v, recurring v → practisedWell v → acquired v)
    (absent : ¬ acquired rare) :
    (∀ v, ordinary v → acquired v) ∧ ¬ ordinary rare := by
  have allOrdinary : ∀ v, ordinary v → acquired v := fun v h =>
    formation v (life v h) (exercise v h)
  exact ⟨allOrdinary,fun h => absent (allOrdinary rare h)⟩

end Aquinas.OrdinaryVirtueAndReadinessForGreatExpenditure
