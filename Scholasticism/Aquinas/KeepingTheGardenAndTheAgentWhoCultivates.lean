import Scholasticism.Aquinas.FittingHabitationsForAngelsHumansAndTheBlessed

namespace Aquinas.Prima

/-- ST I. 102.3, arg. 1 Does Genesis make every cultivation punitive?. -/
theorem agriculture_can_exist_without_penal_toil_if_the_work_remains_when_the_affliction_is_removed
    (Act : Type)
    (tilling : Act)
    (farming distress delightful : Act → Prop)
    (work : farming tilling ∧ delightful tilling)
    (condition : ∀ a, delightful a → ¬ distress a)
    : (farming tilling ∧ ¬ distress tilling) ∧ ¬ (∀ a, farming a → distress a) := by
  have n := condition _ work.2
  exact ⟨⟨work.1,n⟩,fun all => n (all _ work.1)⟩

/-- ST I. 102.3, arg. 2 What keeping safeguards. -/
theorem keeping_possession_against_forfeiture_and_guarding_against_an_invader_answer_different_risks
    (Course : Type)
    (fidelity breach : Course)
    (invaded forfeits keeps : Course → Prop)
    (peace : ∀ h, ¬ invaded h)
    (outcomes : keeps fidelity ∧ forfeits breach)
    (cannotKeep : ∀ h, forfeits h → ¬ keeps h)
    : (¬ invaded breach ∧ ¬ keeps breach) ∧ ¬ (∀ h, ¬ invaded h → keeps h) ∧ fidelity ≠ breach := by
  have n := cannotKeep _ outcomes.2
  exact ⟨⟨peace _,n⟩,fun all => n (all _ (peace _)),fun e => n (e ▸ outcomes.1)⟩

/-- ST I. 102.3, arg. 3 The object of an act and its beneficiary. -/
theorem tending_one_thing_for_anothers_benefit_does_not_reverse_their_order_as_means_and_end
    (Thing Act : Type)
    (garden human : Thing)
    (work : Act)
    (object beneficiary : Act → Thing)
    (cultivates : object work = garden)
    (forHuman : beneficiary work = human)
    (distinct : garden ≠ human)
    : object work ≠ beneficiary work ∧ ¬ (∀ a, object a = beneficiary a) := by
  have n : object work ≠ beneficiary work := fun e => distinct (cultivates.symm.trans (e.trans forHuman))
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 102.3, s. c. The instruction in Genesis 2:15. -/
theorem the_latin_and_greek_discussion_of_genesis_preserves_the_charge_to_work_and_keep_while_leaving_its_arguments_to_be_interpreted
    (Reading Being : Type)
    (divine humanReading : Reading)
    (god human garden : Being)
    (worker tended : Reading → Being)
    (first : worker divine = god ∧ tended divine = human)
    (second : worker humanReading = human ∧ tended humanReading = garden)
    (difference : god ≠ human ∧ human ≠ garden)
    : divine ≠ humanReading ∧ worker divine ≠ worker humanReading ∧ tended divine ≠ tended humanReading := by
  have w : worker divine ≠ worker humanReading := fun e => difference.1 (first.1.symm.trans (e.trans second.1))
  have t : tended divine ≠ tended humanReading := fun e => difference.2 (first.2.symm.trans (e.trans second.2))
  exact ⟨fun e => w (congrArg worker e),w,t⟩

/-- ST I. 102.3, co. Who cultivates on Augustine’s preferred reading?. -/
theorem the_creator_can_act_on_an_existing_person_to_make_that_person_just_just_as_cultivation_can_make_existing_land_fruitful
    (Stage : Type)
    (illuminated withdrawn : Stage)
    (existsPerson receives just : Stage → Prop)
    (person : existsPerson illuminated ∧ existsPerson withdrawn)
    (grace : receives illuminated ∧ ¬ receives withdrawn)
    (dependence : ∀ s, just s → receives s)
    (operation : just illuminated)
    : (just illuminated ∧ existsPerson withdrawn ∧ ¬ just withdrawn) ∧ ¬ (∀ s, existsPerson s → just s) := by
  have n := fun h => grace.2 (dependence _ h)
  exact ⟨⟨operation,person.2,n⟩,fun all => n (all _ person.2)⟩

/-- ST I. 102.3, co. The human as agent on the other reading. -/
theorem cultivation_that_reveals_a_natural_capacity_and_fidelity_that_prevents_expulsion_both_benefit_the_person
    (Act : Type)
    (work keeping : Act)
    (instructive delightful retains benefits : Act → Prop)
    (experience : instructive work)
    (pleasure : ∀ a, instructive a → delightful a)
    (fidelity : retains keeping)
    (enjoyment : ∀ a, delightful a → benefits a)
    (protection : ∀ a, retains a → benefits a)
    : (instructive work ∧ benefits work) ∧ (retains keeping ∧ benefits keeping) := by
  have h := cultivating_and_keeping_the_garden_can_benefit_the_person Act work keeping delightful retains benefits (pleasure _ experience) fidelity enjoyment protection
  exact ⟨⟨experience,h.1⟩,⟨fidelity,h.2⟩⟩

end Aquinas.Prima
