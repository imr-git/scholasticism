import Scholasticism.Aquinas.PersonalUnion
import Scholasticism.Lombard.AssumptionAndCompleteHumanityArguments

namespace Aquinas.UnionAsResult

/-- III.2.8 arg.1 and ad 1. Even a shared terminus leaves a distinction
    between the act directed to it and the relation considered as obtained. -/
theorem one_terminus_can_specify_an_act_and_its_result_under_different_descriptions
    {Aspect Person : Type} (act result : Aspect) (son : Person) (term : Aspect → Person)
    (signifiesAction : Aspect → Prop) (takesTo : term act = son) (restsIn : term result = son)
    (active : signifiesAction act) (relational : ¬ signifiesAction result) :
    term act = term result ∧ act ≠ result :=
  ⟨takesTo.trans restsIn.symm, fun same => relational (same ▸ active)⟩

/-- III.2.8 co., s.c. The very same two ends can be interchanged in the
    resulting relation although they cannot be interchanged in assumption. -/
theorem reciprocity_of_union_does_not_license_reversing_the_assuming_and_assumed
    : ∃ joined takes : Bool → Bool → Prop,
    (∀ a b, joined a b ↔ joined b a) ∧ joined true false ∧ ¬ takes true false ∧
    takes false true ∧ joined ≠ takes := by
  obtain ⟨takes, joined, act, noReverse, symmetry, _, reverse⟩ :=
    PersonalUnion.reciprocal_union_directional_assumption
  exact ⟨joined, takes, symmetry, reverse, noReverse, act,
    fun eq => noReverse (eq ▸ reverse)⟩

/-- III.2.8 arg.2 and ad 2. Lombard III.1 distinguishes the common work
    from the unique recipient. With assumption specified as taking to self,
    the Father unites human nature to the Son without himself assuming it. -/
theorem the_father_can_unite_to_the_son_without_being_the_person_who_assumes
    {Person : Type} (father son spirit : Person) (effects : Person → Person → Prop)
    (assumes : Person → Prop) (common : ∀ p, effects p son)
    (terminus : ∀ p q, effects p q → q = son) (distinct : father ≠ son)
    (toSelf : ∀ p, assumes p ↔ effects p p) :
    (effects father son ∧ effects spirit son) ∧ ¬ assumes father ∧ assumes son := by
  have shared := Lombard.all_three_can_effect_an_assumption_with_one_personal_recipient
    father son spirit effects common terminus distinct
  exact ⟨shared.1, fun taken => distinct (terminus father father ((toSelf father).mp taken)),
    (toSelf son).mpr (common son)⟩

/-- III.2.8 co. The Son is man, but this concrete predication does not
    identify the Son with the abstract nature assumed. A nature had in
    common by others is present without making those others this person. -/
theorem concrete_human_predication_does_not_identify_all_its_bearers_with_the_word
    {Person Nature : Type} (son another : Person) (humanity : Nature)
    (hasNature : Person → Nature → Prop) (human : Person → Prop)
    (predication : ∀ p, human p ↔ hasNature p humanity)
    (assumed : hasNature son humanity) (shared : hasNature another humanity)
    (distinct : another ≠ son) :
    human son ∧ ¬ (∀ p, human p → p = son) :=
  ⟨(predication son).mpr assumed, fun unique => distinct (unique another ((predication another).mpr shared))⟩

/-- III.2.8 arg.3, ad 3. Damascene's 'incarnation' identifies the assumed
    flesh. The word 'assumption' identifies taking to oneself. Vary the
    nature while keeping the same recipient, or vary the recipient while
    keeping the same nature. The two determinations are independent. -/
theorem naming_the_recipient_and_naming_the_nature_determine_different_features
    {Person Nature : Type} (p q : Person) (flesh other : Nature)
    (persons : p ≠ q) (natures : flesh ≠ other) :
    ∃ takesTo incarnate : Person × Nature → Prop,
      takesTo (p, flesh) ∧ incarnate (p, flesh) ∧
      takesTo (p, other) ∧ ¬ incarnate (p, other) ∧
      ¬ takesTo (q, flesh) ∧ incarnate (q, flesh) := by
  exact ⟨fun pair => pair.1 = p, fun pair => pair.2 = flesh,
    rfl, rfl, rfl, Ne.symm natures, Ne.symm persons, rfl⟩

end Aquinas.UnionAsResult
