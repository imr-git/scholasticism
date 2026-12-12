import Scholasticism.Aquinas.MoralVirtueSubjects
import Scholasticism.Aquinas.VitalPowers
import Scholasticism.Aquinas.TheColorOfASurfaceAndTheGraceOfASoul

namespace Aquinas.TheSubjectOfVirtueAndTheSurfaceOfABody

/-- First route: a habit perfects a power. When its immediate subject is
unique, the faculty reached by that argument is the very proposed subject. -/
theorem the_faculty_perfected_by_the_habit_identifies_the_unique_immediate_subject
    {H P : Type} (human : H → Prop) (faculty : P → Prop) (perfects inheres : H → P → Prop)
    (v : H) (candidate : P) (virtue : human v)
    (scope : ∀ x, human x → ∃ p, faculty p ∧ perfects x p)
    (bearer : ∀ x p, perfects x p → inheres x p) (located : inheres v candidate)
    (unique : ∀ p, inheres v p → p = candidate) :
    faculty candidate ∧ ∃ p, faculty p ∧ inheres v p ∧ p = candidate := by
  obtain ⟨p,power,whereAt⟩ := MoralVirtueSubjects.virtue_inheres_in_the_power_it_perfects
    human faculty perfects inheres v virtue scope bearer
  have eq := unique p whereAt
  exact ⟨eq ▸ power,⟨candidate,eq ▸ power,located,rfl⟩⟩

/-- Second route: pass from the proper exercise through the faculty eliciting
it. Third route: an end can be that exercise or a product reached through it.
The latter route reaches the faculty without identifying an effect with a deed. -/
theorem an_end_attained_through_an_exercise_still_leads_back_to_an_operative_faculty
    {A G P : Type} (issues : A → P → Prop) (exerciseAsEnd productOf : G → A → Prop)
    (e : G) (choice : (∃ a, exerciseAsEnd e a) ∨ ∃ a, productOf e a)
    (principle : ∀ a, ∃ p, issues a p) :
    ∃ a p, issues a p ∧ (exerciseAsEnd e a ∨ productOf e a) := by
  rcases choice with ⟨a,act⟩ | ⟨a,effect⟩
  · obtain ⟨p,origin⟩ := principle a
    exact ⟨a,p,origin,Or.inl act⟩
  · obtain ⟨p,origin⟩ := principle a
    exact ⟨a,p,origin,Or.inr effect⟩

/-- An operation and its product may be distinct although each is intelligible
through the same immediate principle. This follows the second branch rather
than treating every end as immanent. -/
theorem a_completed_work_can_remain_a_distinct_end_reached_from_one_faculty :
    let exercised := fun kind : Bool => kind = false
    let product := fun kind : Bool => kind = true
    let source := fun _ : Bool => true
    (exercised false ∧ product true ∧ source false = source true) ∧ ¬ exercised true :=
  ⟨⟨rfl,rfl,rfl⟩,by decide⟩

/-- A sleeper is already alive while currently not seeing. If identity of the
principle of life with the actuality of seeing entailed vision wherever life
is present, the same person would at once be seeing and not seeing. -/
theorem the_life_of_a_sleeping_subject_leaves_room_for_living_to_name_another_exercise
    {E S : Type} (soul sight : E) (sleeper : S) (presentIn : E → S → Prop) (seeing : S → Prop)
    (alive : presentIn soul sleeper) (rest : ¬ seeing sleeper)
    (identity : soul = sight → ∀ s, presentIn soul s → seeing s) :
    soul ≠ sight ∧ ¬ (∀ s, presentIn soul s → seeing s) :=
  ⟨Prima.a_living_subject_can_lack_a_second_actuality E S soul sight sleeper presentIn seeing alive rest identity,
    fun all => rest (all sleeper alive)⟩

/-- The evaluation of an agent through the right exercise of a faculty does
not identify that faculty with the principle constituting the living person.
Two living persons can differ in disposition towards a particular exercise. -/
theorem an_agents_goodness_in_respect_of_an_operation_can_vary_while_both_agents_are_alive :
    let living := fun _ : Bool => True
    let disposed := fun p : Bool => p = true
    (living true ∧ living false) ∧ (disposed true ∧ ¬ disposed false) ∧
    ¬ (∀ p, living p → disposed p) := by
  exact ⟨⟨trivial,trivial⟩,⟨rfl,by decide⟩,fun all => (by decide : false ≠ true) (all false trivial)⟩

/-- The same substantial bearer supports the faculty and its habit in a
mediated order. The non-subsistence of the faculty leaves intact its role
as the proximate subject. A second bearer need not have this same habit. -/
theorem the_power_and_its_habit_can_have_one_substantial_bearer_without_the_power_subsisting
    {S A : Type} (bears : S → A → Prop) (depends : A → A → Prop) (subsists : A → Prop)
    (s other : S) (power habit : A) (hasHabit : bears s habit) (ordering : depends habit power)
    (ground : ∀ x a b, bears x a → depends a b → bears x b) (accidental : ∀ a, ¬ subsists a)
    (noHabit : ¬ bears other habit) :
    (∃ x, bears x power ∧ bears x habit ∧ depends habit power) ∧ ¬ subsists power ∧ s ≠ other := by
  obtain ⟨ordered,nonSubstantial⟩ :=
    TheColorOfASurfaceAndTheGraceOfASoul.a_body_can_bear_color_through_a_surface_while_no_accident_is_a_subject_in_its_own_right
      bears depends subsists s power habit hasHabit ordering ground accidental
  exact ⟨ordered,nonSubstantial,fun eq => noHabit (eq ▸ hasHabit)⟩

/-- The operative route adds a connection between the habit and its proper
exercise. Directing the exercise perfects the faculty that elicits it. This
locates the habit irrespective of which of the two kinds of end is reached. -/
theorem the_habit_directing_the_work_reaches_a_subject_even_when_the_end_is_a_product
    {H A P G : Type} (directs : H → A → Prop) (elicits : P → A → Prop) (inheres : H → P → Prop)
    (attainedBy : G → A → Prop) (v : H) (e : G)
    (path : ∃ a, directs v a ∧ attainedBy e a)
    (faculty : ∀ a, ∃ p, elicits p a)
    (mediate : ∀ h a p, directs h a → elicits p a → inheres h p) :
    ∃ p a, inheres v p ∧ directs v a ∧ elicits p a ∧ attainedBy e a := by
  obtain ⟨a,work,goal⟩ := path
  obtain ⟨p,issues⟩ := faculty a
  exact ⟨p,a,mediate v a p work issues,work,issues,goal⟩

end Aquinas.TheSubjectOfVirtueAndTheSurfaceOfABody
