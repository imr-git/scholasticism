import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.MoralGoodWill

/-- I-II.19.1. Willing with different moral species cannot have the same object under its relevant aspect. -/
theorem object_specifies_good_or_bad_willing
    {A G S : Type}
    (object : A → G)
    (fromObject : G → S)
    (species : A → S)
    (x y : A)
    (formal : ∀ a, species a = fromObject (object a))
    (distinction : species x ≠ species y) :
    object x ≠ object y := by
  intro h
  exact distinction ((formal x).trans ((congrArg fromObject h).trans (formal y).symm))

/-- I-II.19.2. Circumstances that leave the object of willing unchanged leave its goodness unchanged. -/
theorem constant_formal_object_constant_will_goodness
    {A G : Type}
    (object : A → G)
    (goodObject : G → Prop)
    (goodWill : A → Prop)
    (x y : A)
    (criterion : ∀ a, goodWill a ↔ goodObject (object a))
    (same : object x = object y) :
    goodWill x ↔ goodWill y := by
  rw [criterion, criterion, same]

/-- I-II.19.3. The will is evaluated by its object as proposed under reason’s apprehension. -/
theorem reason_presents_object_to_will
    {A G : Type}
    (proposed : A → G)
    (object : A → G)
    (goodObject : G → Prop)
    (goodWill : A → Prop)
    (a : A)
    (rational : ∀ x, object x = proposed x)
    (criterion : ∀ x, goodWill x ↔ goodObject (object x)) :
    goodWill a ↔ goodObject (proposed a) := by rw [criterion, rational]

/-- I-II.19.4. Reason measures the will with a light derived from divine reason, so the dependence passes through reason to eternal law. -/
theorem eternal_law_as_remote_measure
    {R : Type}
    (derives : R → R → Prop)
    (will humanReason eternalLaw : R)
    (proximate : derives will humanReason)
    (illumination : derives humanReason eternalLaw)
    (orderedCauses : ∀ x y z, derives x y → derives y z → derives x z) :
    derives will eternalLaw := orderedCauses will humanReason eternalLaw proximate illumination

/-- I-II.19.5. Willing what one’s judgment represents as evil remains defective even if the thing is good in itself. -/
theorem acting_against_erring_conscience
    {P G : Type}
    (appearsEvil wills illWill : P → G → Prop)
    (objectivelyGood : G → Prop)
    (p : P)
    (g : G)
    (error : objectivelyGood g ∧ appearsEvil p g)
    (disagreement : wills p g)
    (formal : ∀ x y, wills x y → appearsEvil x y → illWill x y) :
    objectivelyGood g ∧ illWill p g := ⟨error.1, formal p g disagreement error.2⟩

/-- I-II.19.6. Involuntary ignorance of a circumstance excuses, whereas voluntarily sustained ignorance cannot supply that excuse. -/
theorem culpable_and_inculpable_error
    {A : Type}
    (ignoranceInvoluntary excusedForError blameworthy negligent : A → Prop)
    (mistaken careless : A)
    (innocent : ignoranceInvoluntary mistaken)
    (nonvoluntary : ∀ x, ignoranceInvoluntary x → excusedForError x)
    (culpable : negligent careless)
    (voluntary : ∀ x, negligent x → blameworthy x)
    (limit : ∀ x, blameworthy x → ¬ excusedForError x) :
    excusedForError mistaken ∧ ¬ excusedForError careless := ⟨nonvoluntary mistaken innocent, limit careless (voluntary careless culpable)⟩

/-- I-II.19.7. An intention added after the original volition cannot be its causal principle. -/
theorem later_intention_does_not_retroactively_inform
    {E : Type}
    (before givesReason : E → E → Prop)
    (original later : E)
    (timing : before original later)
    (prior : ∀ x y, givesReason x y → before x y)
    (asymmetry : ∀ x y, before x y → ¬ before y x) :
    ¬ givesReason later original := fun h => asymmetry original later timing (prior later original h)

/-- I-II.19.8. An obstacle to a journey can prevent actual arrival while leaving the aim intact. -/
theorem intended_magnitude_does_not_ensure_execution
    {A : Type}
    (intends obstructed reaches : A → Prop)
    (journey : A)
    (destination : intends journey)
    (impediment : obstructed journey)
    (blocked : ∀ x, obstructed x → ¬ reaches x) :
    ¬ (∀ x, intends x → reaches x) := fun allArrive => blocked journey impediment (allArrive journey destination)

/-- I-II.19.9. Right willing meets its measure through the supreme good which is the divine will’s proper object. -/
theorem divine_will_measures_good_will
    {P G : Type}
    (right conforms : P → Prop)
    (ordered measures : P → G → Prop)
    (supreme : G)
    (p : P)
    (endOfWill : ∀ x, right x → ordered x supreme)
    (exemplar : ∀ x, ordered x supreme → measures x supreme)
    (likeness : ∀ x, measures x supreme → conforms x)
    (good : right p) :
    conforms p := likeness p (exemplar p (endOfWill p good))

/-- I-II.19.10. Different legitimate charges can support opposed material wishes under a shared reference to the common good. -/
theorem opposite_material_objects_and_right_wills
    {P G : Type}
    (intends : P → G → Prop)
    (suitableToOffice orderedToCommon : P → G → Prop)
    (upright : P → Prop)
    (judge family : P)
    (sentence preservation : G)
    (publicDuty : intends judge sentence ∧ suitableToOffice judge sentence ∧ orderedToCommon judge sentence)
    (familyDuty : intends family preservation ∧ suitableToOffice family preservation ∧ orderedToCommon family preservation)
    (norm : ∀ p g, intends p g → suitableToOffice p g → orderedToCommon p g → upright p)
    (difference : sentence ≠ preservation) :
    upright judge ∧ upright family ∧ sentence ≠ preservation := ⟨norm judge sentence publicDuty.1 publicDuty.2.1 publicDuty.2.2, norm family preservation familyDuty.1 familyDuty.2.1 familyDuty.2.2, difference⟩

end Aquinas.MoralGoodWill
