import Scholasticism.Aquinas.FaithInteriorAct

namespace Aquinas.FaithConfession

/-- II-II.3.1, co.. An outward act belongs to a virtue when it serves its proper end, as speech expresses what is conceived in faith. -/
theorem confessing_faith_is_an_exterior_act_of_the_same_virtue
    {A : Type}
    (expressesBelief servesFaithEnd actOfFaith : A → Prop)
    (speech : A)
    (words : expressesBelief speech)
    (sign : ∀ x, expressesBelief x → servesFaithEnd x)
    (specification : ∀ x, servesFaithEnd x → actOfFaith x) :
    actOfFaith speech := specification speech (sign speech words)

/-- II-II.3.2, co.. The affirmative obligation falls due when silence would withhold the honor owed to God or injure those relying on the profession. -/
theorem a_positive_precept_can_require_profession_on_a_particular_occasion
    {A : Type}
    (divineHonor neighborNeeds dueProfession : A → Prop)
    (occasion : A)
    (caseAtHand : divineHonor occasion ∨ neighborNeeds occasion)
    (worship : ∀ x, divineHonor x → dueProfession x)
    (charity : ∀ x, neighborNeeds x → dueProfession x) :
    dueProfession occasion := caseAtHand.elim (worship occasion) (charity occasion)

end Aquinas.FaithConfession
