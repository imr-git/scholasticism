import Scholasticism.Aquinas.MoralHumanLegislation

namespace Aquinas.MoralForceOfLaw

/-- I-II.96.1. The common good extends across persons, activities and time and requires direction suited to that scope. -/
theorem law_is_general_because_its_end_is_common
    {L : Type}
    (commonEnd manyPersons manyActs continuing : L → Prop)
    (l : L)
    (aim : commonEnd l)
    (publicScope : ∀ x, commonEnd x → manyPersons x ∧ manyActs x)
    (succession : ∀ x, commonEnd x → continuing x) :
    manyPersons l ∧ manyActs l ∧ continuing l := ⟨(publicScope l aim).1, (publicScope l aim).2, succession l aim⟩

/-- I-II.96.2. A public measure proportioned to a community can leave a vice unprohibited where the common discipline cannot bear universal prohibition. -/
theorem civil_prohibition_need_not_cover_every_vice
    {A : Type}
    (vice withinPublicCapacity prohibited : A → Prop)
    (a : A)
    (fault : vice a)
    (limit : ¬ withinPublicCapacity a)
    (measure : ∀ x, prohibited x → withinPublicCapacity x) :
    ¬ (∀ x, vice x → prohibited x) := fun h => limit (measure a (h a fault))

/-- I-II.96.3. A virtue can furnish public acts through either a direct contribution to the common good or the discipline supporting it. -/
theorem human_law_reaches_virtue_through_the_common_good
    {A : Type}
    (directlyPublic supportsDiscipline relevantToLaw : A → Prop)
    (a : A)
    (connection : directlyPublic a ∨ supportsDiscipline a)
    (immediate : ∀ x, directlyPublic x → relevantToLaw x)
    (indirect : ∀ x, supportsDiscipline x → relevantToLaw x) :
    relevantToLaw a := connection.elim (immediate a) (indirect a)

/-- I-II.96.4. A human command incompatible with an overriding divine obligation cannot impose a duty to carry out that command. -/
theorem a_command_contrary_to_divine_good_cannot_bind_to_compliance
    {A : Type}
    (contraryToDivine compatibleWithDivine boundToObey : A → Prop)
    (command : A)
    (conflict : contraryToDivine command)
    (incompatibility : ∀ x, contraryToDivine x → ¬ compatibleWithDivine x)
    (order : ∀ x, boundToObey x → compatibleWithDivine x) :
    ¬ boundToObey command := fun h => incompatibility command conflict (order command h)

/-- I-II.96.5. Someone who willingly follows a law remains under its direction while escaping coercion contrary to will. -/
theorem direction_by_law_and_coercion_by_law_differ
    {A : Type}
    (followsWillingly directed coerced : A → Prop)
    (a : A)
    (goodWill : followsWillingly a)
    (ruleOfAction : ∀ x, followsWillingly x → directed x)
    (coercion : ∀ x, coerced x → ¬ followsWillingly x) :
    directed a ∧ ¬ coerced a := ⟨ruleOfAction a goodWill, fun h => coercion a h goodWill⟩

/-- I-II.96.6. When literal compliance would endanger the community and recourse cannot wait, necessity can excuse literal observance. -/
theorem urgent_exception_follows_the_purpose_of_the_common_rule
    {A : Type}
    (literalHarms urgent cannotConsult exemptLiteral : A → Prop)
    (emergency : A)
    (danger : literalHarms emergency)
    (haste : urgent emergency)
    (timeLimit : ∀ x, urgent x → cannotConsult x)
    (commonEnd : ∀ x, literalHarms x → cannotConsult x → exemptLiteral x) :
    exemptLiteral emergency := commonEnd emergency danger (timeLimit emergency haste)

end Aquinas.MoralForceOfLaw
