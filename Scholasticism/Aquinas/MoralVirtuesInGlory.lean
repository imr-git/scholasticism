import Scholasticism.Aquinas.MoralVirtueComparisons

namespace Aquinas.MoralVirtuesInGlory

/-- I-II.67.1. Godward adherence preserves the formal order of fortitude even when mortal danger is absent. -/
theorem formal_rational_order_can_persist_without_earthly_struggle
    {A : Type}
    (adheres rationalOrder mortalDanger : A → Prop)
    (blessed : A)
    (steadfast : adheres blessed)
    (perfected : ∀ x, adheres x → rationalOrder x)
    (peace : ¬ mortalDanger blessed) :
    rationalOrder blessed ∧ ¬ mortalDanger blessed := ⟨perfected blessed steadfast, peace⟩

/-- I-II.67.2. Persistence follows the subject: retained intelligible species and lost bodily phantasms have different subjects. -/
theorem intelligible_form_survives_loss_of_bodily_images
    {D : Type}
    (retainedInIntellect dependsOnBody persists : D → Prop)
    (species image : D)
    (intellect : retainedInIntellect species)
    (imagination : dependsOnBody image)
    (incorruptible : ∀ d, retainedInIntellect d → persists d)
    (dissolution : ∀ d, dependsOnBody d → ¬ persists d) :
    persists species ∧ ¬ persists image := ⟨incorruptible species intellect, dissolution image imagination⟩

/-- I-II.67.3. Believing the unseen and seeing the beatifying object cannot coexist under those descriptions in the same subject. -/
theorem faith_and_vision_exclude_each_other_for_the_same_object
    {A O : Type}
    (faith vision beatified : A → O → Prop)
    (a : A)
    (g : O)
    (glory : beatified a g)
    (sight : ∀ x obj, beatified x obj → vision x obj)
    (unseen : ∀ x obj, faith x obj → ¬ vision x obj) :
    ¬ faith a g := fun h => unseen a g h (sight a g glory)

/-- I-II.67.4. Hope tends to a good still unpossessed, so fruition excludes hope of that same good. -/
theorem attainment_of_the_hoped_for_end_terminates_hope
    {A O : Type}
    (hopes possesses enjoys : A → O → Prop)
    (a : A)
    (g : O)
    (fruition : enjoys a g)
    (possession : ∀ x obj, enjoys x obj → possesses x obj)
    (expectation : ∀ x obj, hopes x obj → ¬ possesses x obj) :
    ¬ hopes a g := fun h => expectation a g h (possession a g fruition)

/-- I-II.67.5. Faith and vision share the genus of cognition while their opposed specific modes exclude numerical identity. -/
theorem a_generic_agreement_does_not_preserve_the_same_cognition
    {C : Type}
    (cognition obscure : C → Prop)
    (faith vision : C)
    (believes : cognition faith ∧ obscure faith)
    (sees : cognition vision ∧ ¬ obscure vision) :
    cognition faith ∧ cognition vision ∧ faith ≠ vision := ⟨believes.1, sees.1, fun eq => sees.2 (eq ▸ believes.2)⟩

/-- I-II.67.6. Glory removes dispositions bearing essential imperfection, whereas love as such is compatible with present possession. -/
theorem charity_can_be_the_same_love_under_two_conditions
    {H : Type}
    (presentOnWay remainsInGlory essentiallyLacksObject lovesPossessed : H → Prop)
    (charity : H)
    (way : presentOnWay charity)
    (love : lovesPossessed charity)
    (compatibility : ∀ h, lovesPossessed h → ¬ essentiallyLacksObject h)
    (consummation : ∀ h, presentOnWay h → ¬ essentiallyLacksObject h → remainsInGlory h) :
    presentOnWay charity ∧ remainsInGlory charity := ⟨way, consummation charity way (compatibility charity love)⟩

end Aquinas.MoralVirtuesInGlory
