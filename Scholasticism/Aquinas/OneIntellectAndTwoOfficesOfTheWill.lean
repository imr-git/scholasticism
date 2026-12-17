import Scholasticism.Aquinas.MoralTheologicalVirtues

namespace Aquinas.OneIntellectAndTwoOfficesOfTheWill

inductive Faculty where
  | intellect | will
  deriving DecidableEq
inductive Office where
  | assent | pursuit | union
  deriving DecidableEq

def seat : Office → Faculty
  | .assent => .intellect
  | .pursuit | .union => .will

/-- The enumeration is conditional on the stated division of offices and
the single corresponding habit for each. The two appetitive offices
share the will while differing in the way they direct it to the end. -/
theorem the_division_by_office_yields_exactly_three_habits_with_two_belonging_to_the_will
    {H : Type} (role : H → Office) (assign : Office → H)
    (covers : ∀ h, assign (role h) = h) (fits : ∀ o, role (assign o) = o) :
    (∀ h, h = assign .assent ∨ h = assign .pursuit ∨ h = assign .union) ∧
    (assign .assent ≠ assign .pursuit ∧ assign .assent ≠ assign .union ∧ assign .pursuit ≠ assign .union) ∧
    (seat (role (assign .pursuit)) = .will ∧ seat (role (assign .union)) = .will) := by
  have distinguishes : ∀ {o t}, assign o = assign t → o = t :=
    fun {o t} eq => (fits o).symm.trans ((congrArg role eq).trans (fits t))
  constructor
  · intro h
    cases tag : role h with
    | assent => exact Or.inl (tag ▸ (covers h).symm)
    | pursuit => exact Or.inr (Or.inl (tag ▸ (covers h).symm))
    | union => exact Or.inr (Or.inr (tag ▸ (covers h).symm))
  · exact ⟨⟨fun eq => Office.noConfusion (distinguishes eq),
      fun eq => Office.noConfusion (distinguishes eq),fun eq => Office.noConfusion (distinguishes eq)⟩,
      by simp [fits, seat]⟩

/-- The earlier separation of the hopeful movement from assent and
union does not by itself distinguish assent from union. The additional
difference concerns that last pair. -/
theorem revealed_assent_intention_of_attainable_good_and_union_in_love_are_pairwise_distinct
    {A : Type} (assents tends unites : A → Prop) (faith hope charity : A)
    (believing : assents faith) (hoping : tends hope) (loving : unites charity)
    (desire : ∀ x, tends x → ¬ assents x) (seeking : ¬ unites hope) (assentAlone : ¬ unites faith) :
    faith ≠ hope ∧ faith ≠ charity ∧ hope ≠ charity := by
  have pair := MoralTheologicalVirtues.faith_hope_and_charity_supply_three_operations
    assents tends unites faith hope charity believing hoping loving desire seeking
  exact ⟨pair.1,fun eq => assentAlone (eq.symm ▸ loving),pair.2⟩

/-- Intention and conformity are both within the ordinary inclination of
the will. Counting one additional natural intellectual habit cannot
settle the number of gifts needed for an end beyond that inclination. -/
theorem natural_inclination_to_intend_and_conform_at_one_end_does_not_supply_either_at_the_higher_end
    {E : Type} (intends conforms : E → Prop) (lower higher : E)
    (ordinary : intends lower ∧ conforms lower) (limit : ¬ intends higher ∧ ¬ conforms higher) :
    lower ≠ higher ∧ (intends lower ∧ conforms lower) ∧
    ¬ (∀ e, intends e) ∧ ¬ (∀ e, conforms e) :=
  ⟨fun eq => limit.1 (eq ▸ ordinary.1),ordinary,fun all => limit.1 (all higher),fun all => limit.2 (all higher)⟩

/-- Being unseen and as yet unpossessed describe faith and hope without
deciding their excellence under two different measures. -/
theorem imperfection_in_sight_and_possession_does_not_decide_the_excellence_of_faith_and_hope
    {A : Type} (unseen unpossessed above excellent : A → Prop) (faith hope ordinary : A)
    (believing : unseen faith ∧ above faith) (hoping : unpossessed hope ∧ above hope)
    (gift : ∀ a, above a → excellent a) (within : (unseen ordinary ∨ unpossessed ordinary) ∧ ¬ excellent ordinary) :
    (excellent faith ∧ excellent hope) ∧ ¬ (∀ a, unseen a ∨ unpossessed a → ¬ excellent a) ∧
    ¬ (∀ a, unseen a ∨ unpossessed a → excellent a) :=
  ⟨⟨gift _ believing.2,gift _ hoping.2⟩,fun all => all faith (Or.inl believing.1) (gift _ believing.2),
    fun all => within.2 (all ordinary within.1)⟩

end Aquinas.OneIntellectAndTwoOfficesOfTheWill
