import Scholasticism.Aquinas.MoralIntellectualVirtues
import Scholasticism.Aquinas.PrudenceInAction

namespace Aquinas.TheBorrowedCounselAndTheTruthOfPracticalJudgment

/-- Living well requires the manner as well as the object of the action.
Right choice orders appropriate means to a due end; one can perform an
outwardly due act by impulse without meeting this condition of exercise. -/
theorem the_due_deed_done_by_impulse_does_not_meet_the_conditions_for_a_life_of_right_choice
    {A : Type} (living choosing endRight meansRight prudent due : A → Prop) (wise impulsive : A)
    (goodLife : living wise) (election : ∀ a, living a → choosing a)
    (parts : ∀ a, choosing a → endRight a ∧ meansRight a) (reason : ∀ a, meansRight a → prudent a)
    (appearance : due impulsive) (impulse : ¬ choosing impulsive) :
    (endRight wise ∧ meansRight wise ∧ prudent wise) ∧ (due impulsive ∧ ¬ living impulsive) ∧
    ¬ (∀ a, due a → living a) := by
  have endAndHabit := MoralIntellectualVirtues.living_well_requires_prudence
    living choosing endRight meansRight prudent wise goodLife election parts reason
  have lacks := fun h => impulse (election impulsive h)
  exact ⟨⟨endAndHabit.1,(parts wise (election wise goodLife)).2,endAndHabit.2⟩,
    ⟨appearance,lacks⟩,fun h => lacks (h impulsive appearance)⟩

/-- A saw's goodness can persist after the sawyer who produced it has
stopped making it. In the human agent the exercise under assessment is
the present choice, so the persistence of the artifact cannot substitute for it. -/
theorem a_finished_tool_can_still_function_after_its_making_without_substituting_for_its_users_choice
    {T : Type} (making cuts directs actsWell : T → Prop) (finished current : T)
    (product : ¬ making finished ∧ cuts finished) (unused : ¬ directs finished)
    (good : actsWell current) (judgment : ∀ t, actsWell t → directs t) :
    (cuts finished ∧ ¬ making finished) ∧ ¬ actsWell finished ∧ finished ≠ current ∧
    ¬ (∀ t, cuts t → actsWell t) := by
  have lacks := fun h => unused (judgment finished h)
  exact ⟨⟨product.2,product.1⟩,lacks,fun eq => lacks (eq ▸ good),fun h => lacks (h finished product.2)⟩

/-- Distinguish mere compliance from taking advice into one's own
deliberation. The good counsel may be the same on both occasions. -/
theorem receiving_advice_is_compatible_with_ones_own_judgment_but_mere_compliance_does_not_supply_it
    {P : Type} (advised judges wills perfect outward : P → Prop) (learner follower : P)
    (received : advised learner ∧ advised follower) (understands : judges learner)
    (sameWork : outward learner ∧ outward follower) (without : ¬ judges follower)
    (full : ∀ p, perfect p → judges p ∧ wills p) :
    ¬ (∀ p, advised p → ¬ judges p) ∧ (outward follower ∧ ¬ perfect follower) ∧
    learner ≠ follower ∧ ¬ (∀ p, advised p → outward p → perfect p) := by
  have engaged := PrudenceInAction.being_governed_does_not_remove_an_agents_own_practical_judgment
    advised judges learner received.1 understands
  have lacking := fun h => without (full follower h).1
  exact ⟨engaged,⟨sameWork.2,lacking⟩,fun eq => without (eq ▸ understands),
    fun h => lacking (h follower received.2 sameWork.2)⟩

/-- Fix a right end and a fitting course of action. Two possible courses
of events may agree about both while differing in whether the expected
result occurs. Practical rectitude is not omniscient prediction. -/
theorem the_same_fitting_choice_can_face_two_outcomes_without_an_infallible_forecast :
    let fitting := fun (_event : Bool) => True
    let forecastSucceeds := fun (event : Bool) => event = true
    (fitting true ∧ fitting false) ∧ (forecastSucceeds true ∧ ¬ forecastSucceeds false) ∧
    ¬ (∀ e, fitting e → forecastSucceeds e) := by
  exact ⟨⟨trivial,trivial⟩,⟨rfl,by decide⟩,fun h => (by decide : false ≠ true) (h false trivial)⟩

/-- A praise of maximal usefulness has the form of a comparative judgment.
By itself it neither excludes other equally useful gifts nor supplies the
necessity of a disposition for living well. -/
theorem being_among_the_most_useful_gifts_does_not_by_itself_supply_the_necessity_premise :
    let rank := fun (_gift : Bool) => (1 : Nat)
    let necessary := fun (gift : Bool) => gift = true
    (∀ g, rank g ≤ rank false) ∧ rank false = rank true ∧ ¬ necessary false ∧
    ¬ (∀ g, (∀ k, rank k ≤ rank g) → necessary g) := by
  exact ⟨fun _ => Nat.le_refl _,rfl,by decide,fun all => (by decide : false ≠ true) (all false (fun _ => Nat.le_refl _))⟩

end Aquinas.TheBorrowedCounselAndTheTruthOfPracticalJudgment
