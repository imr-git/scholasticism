import Scholasticism.Aquinas.MoralVirtuePassion

namespace Aquinas.MoralVirtueSpecies

/-- I-II.60.1. Appetitive objects may receive rational order differently even under a single rational principle. -/
theorem different_relations_to_reason_specify_habits
    {H R S : Type}
    (relation : H → R)
    (species : H → S)
    (a b : H)
    (participation : relation a ≠ relation b)
    (specification : ∀ x y, species x = species y → relation x = relation y) :
    species a ≠ species b := fun h => participation (specification a b h)

/-- I-II.60.2. A single action can violate both another person’s due and the rational measure of the agent’s anger. -/
theorem external_due_and_interior_measure_can_both_fail
    {A : Type}
    (violatesDue excessiveAnger unjust violatesMeekness : A → Prop)
    (a : A)
    (outward : violatesDue a)
    (inward : excessiveAnger a)
    (justice : ∀ x, violatesDue x → unjust x)
    (meekness : ∀ x, excessiveAnger x → violatesMeekness x) :
    unjust a ∧ violatesMeekness a := ⟨justice a outward, meekness a inward⟩

/-- I-II.60.3. Filial duty and gratitude share the rendering of a due while the titles under which it is owed distinguish the virtues. -/
theorem a_common_due_admits_distinct_titles
    {H D : Type}
    (rendersDue : H → Prop)
    (title : H → D)
    (piety gratitude : H)
    (parents : rendersDue piety)
    (benefactors : rendersDue gratitude)
    (titles : title piety ≠ title gratitude) :
    rendersDue piety ∧ rendersDue gratitude ∧ piety ≠ gratitude := ⟨parents, benefactors, fun eq => titles (congrArg title eq)⟩

/-- I-II.60.4. Fear and daring admit the same rational measure for the response to danger. -/
theorem opposite_passions_can_share_one_virtue
    {P M V : Type}
    (measureOf : P → M)
    (governing : M → V)
    (fear daring : P)
    (opposed : fear ≠ daring)
    (danger : measureOf fear = measureOf daring) :
    fear ≠ daring ∧ governing (measureOf fear) = governing (measureOf daring) := ⟨opposed, congrArg governing danger⟩

/-- I-II.60.5. Passional kinds follow the sensitive object and virtue follows the relation of that object to reason. -/
theorem one_kind_of_passion_can_fall_under_several_virtues
    {O P R V : Type}
    (passionKind : O → P)
    (rationalRelation : O → R)
    (virtueKind : O → V)
    (x y : O)
    (pleasure : passionKind x = passionKind y)
    (formalObjects : rationalRelation x ≠ rationalRelation y)
    (specification : ∀ a b, virtueKind a = virtueKind b → rationalRelation a = rationalRelation b) :
    passionKind x = passionKind y ∧ virtueKind x ≠ virtueKind y := ⟨pleasure, fun h => formalObjects (specification x y h)⟩

end Aquinas.MoralVirtueSpecies
