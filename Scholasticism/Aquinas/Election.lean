import Scholasticism.Aquinas.Providence

namespace Aquinas.Prima

/-- ST I.23.1. Predestination as a part of providence. -/
theorem direction_to_a_supernatural_end
    (E F : Type)
    (glory : F)
    (destined naturallyAttainable directed : E → F → Prop)
    (inProvidentialPlan : E → F → Prop)
    (excess : ∀ x, ¬ naturallyAttainable x glory)
    (elevation : ∀ x f, destined x f → ¬ naturallyAttainable x f → directed x f)
    (providence : ∀ x f, directed x f → inProvidentialPlan x f)
    : ∀ x, destined x glory → directed x glory ∧ inProvidentialPlan x glory := by
  intro x h
  have d := elevation x glory h (excess x)
  exact ⟨d, providence x glory d⟩

/-- ST I.23.2. Where the plan and its execution are found. -/
theorem the_plan_and_its_execution_in_the_recipient
    (E F : Type)
    (god : E)
    (goalFor : E → F)
    (belongsTo : F → E → Prop)
    (predestined called glorified : E → Prop)
    (plan : ∀ x, predestined x → belongsTo (goalFor x) god)
    (vocation : ∀ x, predestined x → called x)
    (execution : ∀ x, called x → predestined x → glorified x)
    : ∀ x, predestined x → belongsTo (goalFor x) god ∧ called x ∧ glorified x := fun x h => ⟨plan x h, vocation x h, execution x (vocation x h) h⟩

/-- ST I.23.3. Reprobation, permission and penalty. -/
theorem permission_of_fault_and_penalty_for_fault
    (E : Type)
    (fallsShort culpable permitted punishable : E → Prop)
    (providentialPermission : ∀ x, fallsShort x → permitted x)
    (justice : ∀ x, culpable x → punishable x)
    (failure : ∃ x, fallsShort x ∧ culpable x)
    : ∃ x, permitted x ∧ culpable x ∧ punishable x := by
  obtain ⟨x, fails, fault⟩ := failure
  exact ⟨x, providentialPermission x fails, fault, justice x fault⟩

/-- ST I.23.4. Love, election and predestination. -/
theorem predestination_presupposes_election_and_love
    (E : Type)
    (predestined intendedForGlory chosen loved : E → Prop)
    (direction : ∀ x, predestined x → intendedForGlory x)
    (choice : ∀ x, intendedForGlory x → chosen x)
    (loveOfGood : ∀ x, chosen x → loved x)
    : ∀ x, predestined x → chosen x ∧ loved x := fun x h => ⟨choice x (direction x h), loveOfGood x (choice x (direction x h))⟩

/-- ST I.23.5. Merit within the total effect of grace. -/
theorem merit_cannot_be_an_external_ground_of_the_whole_gift
    (E : Type)
    (merit gift externalGround : E → Prop)
    (grace : ∀ m, merit m → gift m)
    (independence : ∀ m, externalGround m → ¬ gift m)
    : ∀ m, merit m → ¬ externalGround m := fun m h cause => independence m cause (grace m h)

/-- ST I.23.6. Infallibility with a free proximate cause. -/
theorem infallible_order_and_free_execution
    (E F : Type)
    (predestined attains : E → Prop)
    (meansOf : E → F)
    (chosenThrough actsFreely : E → F → Prop)
    (efficacy : ∀ x, predestined x → attains x)
    (order : ∀ x, predestined x → chosenThrough x (meansOf x))
    (liberty : ∀ x f, chosenThrough x f → actsFreely x f)
    : ∀ x, predestined x → attains x ∧ ∃ f, actsFreely x f := fun x h => ⟨efficacy x h, ⟨meansOf x, liberty x (meansOf x) (order x h)⟩⟩

/-- ST I.23.7. Determination of persons before their number. -/
theorem fixed_persons_determine_the_count
    (E : Type)
    (elect included : E → Prop)
    (number : (E → Prop) → Nat)
    (certainty : ∀ x, elect x → included x)
    (exclusion : ∀ x, included x → elect x)
    : elect = included ∧ number elect = number included := by
  have same : elect = included := funext (fun x => propext ⟨certainty x, exclusion x⟩)
  exact ⟨same, congrArg number same⟩

/-- ST I.23.8. Prayer as an appointed means. -/
theorem prayer_as_a_secondary_cause_in_the_plan
    (E F : Type)
    (predestined attains : E → Prop)
    (prescribed performed : F → E → Prop)
    (prayer : F)
    (efficacy : ∀ x, predestined x → attains x)
    (order : ∀ f x, prescribed f x → attains x → performed f x)
    : ∀ x, predestined x → prescribed prayer x → attains x ∧ performed prayer x := fun x h uses => ⟨efficacy x h, order prayer x uses (efficacy x h)⟩

/-- ST I.24.1. The book of life as an image of election. -/
theorem enrollment_as_knowledge_of_those_elected
    (E : Type)
    (elected knownAsChosen inscribed : E → Prop)
    (record : ∀ x, elected x ↔ knownAsChosen x)
    (figure : ∀ x, inscribed x ↔ knownAsChosen x)
    : ∀ x, inscribed x ↔ elected x := fun x => (figure x).trans (record x).symm

/-- ST I.24.2. The proper end of inscription. -/
theorem the_office_of_the_enrolled_is_glory
    (E F : Type)
    (glory : F)
    (inscribed : E → Prop)
    (principalGoal : E → F)
    (supernatural finalGoal : F → Prop)
    (election : ∀ x, inscribed x → supernatural (principalGoal x) ∧ finalGoal (principalGoal x))
    (endIdentification : ∀ f, supernatural f → finalGoal f → f = glory)
    : ∀ x, inscribed x → principalGoal x = glory := fun x h => endIdentification (principalGoal x) (election x h).1 (election x h).2

/-- ST I.24.3. Erasure in a qualified sense. -/
theorem qualified_erasure_with_an_unchanging_register
    (E T : Type)
    (person : E)
    (early late : T)
    (grace conditionalEntry : E → T → Prop)
    (elected strict : E → Prop)
    (earlyGrace : grace person early)
    (fallen : ¬ grace person late)
    (relative : ∀ x t, conditionalEntry x t ↔ grace x t)
    (fixed : ∀ x, strict x ↔ elected x)
    : conditionalEntry person early ∧ ¬ conditionalEntry person late ∧ (strict person ↔ elected person) := ⟨(relative person early).mpr earlyGrace, fun h => fallen ((relative person late).mp h), fixed person⟩

end Aquinas.Prima
