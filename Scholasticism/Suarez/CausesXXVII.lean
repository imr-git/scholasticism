import Aesop

namespace Suarez.Causes

/-- DM XXVII.1, §§2–9. Form gives matter its determinate substantial character, which is why
    Suárez ranks form above matter in that respect. A good can move an agent to act and so have
    priority where purposes are concerned. The highest degree of productive causation and the
    highest degree of final causation can belong to the same being. -/
theorem dm_27_01_orders_of_causal_perfection {α : Type u}
    (substantialActOf ranksHigherAsConstituent movesToAct priorInIntention sameSupremeBeingCanExercise : α → α → Prop)
    (form matter intendedGood agent : α)
    (actualization : substantialActOf form matter)
    (perfection : substantialActOf form matter → ranksHigherAsConstituent form matter)
    (attraction : movesToAct intendedGood agent)
    (order : movesToAct intendedGood agent → priorInIntention intendedGood agent)
    (supreme : sameSupremeBeingCanExercise intendedGood agent) :
    ranksHigherAsConstituent form matter ∧ priorInIntention intendedGood agent ∧ sameSupremeBeingCanExercise intendedGood agent := by
  aesop

/-- DM XXVII.2, §§4–7, 15–19, 24. An intended work can explain why the maker acts, and the maker
    can produce that very work. The work has priority in intention and the maker in production.
    Suárez also allows reciprocal dependence between matter and form in different respects.
    Strict priority in a single respect would rule out a causal circle in that respect. -/
theorem dm_27_02_reciprocal_causes {α : Type u}
    (movesToAct realizes : α → α → Prop)
    (priorIn : α → α → α → Prop)
    (intendedGood agent intention execution : α)
    (finality : movesToAct intendedGood agent)
    (efficiency : realizes agent intendedGood)
    (first : movesToAct intendedGood agent → priorIn intendedGood agent intention)
    (second : realizes agent intendedGood → priorIn agent intendedGood execution)
    (asymmetry : ∀ r, priorIn intendedGood agent r → ¬ priorIn agent intendedGood r) :
    priorIn intendedGood agent intention ∧ priorIn agent intendedGood execution ∧ intention ≠ execution := by
  have hi := first finality
  have he := second efficiency
  refine ⟨hi, he, ?_⟩
  intro same
  cases same
  exact asymmetry intention hi he

/-- DM XXVII.2, §§4–6, 15–19, 24. A material form needs matter as its bearer. Matter needs the
    form to have this particular substantial character. Each dependence has its own object, so
    neither makes something prior to itself in the same respect. A rational soul needs matter to
    exercise its role as the body’s form, which limits how far the example extends. -/
theorem dm_27_02_reciprocal_intrinsic_dependence {α : Type u}
    (educedMaterialFormOf dependsForInherence substantialActOf dependsForItsDeterminateForm survivesAsAConstituentAfterLoss receivesItsExistenceAsConstituentFrom : α → α → Prop)
    (f m : α)
    (reception : educedMaterialFormOf f m → dependsForInherence f m)
    (actualization : substantialActOf f m → dependsForItsDeterminateForm m f)
    (united : educedMaterialFormOf f m ∧ substantialActOf f m)
    (persistence : survivesAsAConstituentAfterLoss m f)
    (continuity : survivesAsAConstituentAfterLoss m f → ¬ receivesItsExistenceAsConstituentFrom m f) :
    dependsForInherence f m ∧ dependsForItsDeterminateForm m f ∧ ¬ receivesItsExistenceAsConstituentFrom m f := by
  aesop

end Suarez.Causes
