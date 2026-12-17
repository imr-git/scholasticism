import Scholasticism.Aquinas.FaithCause

namespace Aquinas.FaithEffects

/-- II-II.7.1, co.. Fear of punishment and fear of separation from the divine good have different objects, the latter presupposing charity. -/
theorem judgment_of_punishment_and_love_of_god_ground_different_fears
    {A : Type}
    (expectsPenalty lovesDivineGood servileFear filialFear : A → Prop)
    (a b : A)
    (judgmentOfPenalty : expectsPenalty a)
    (adherence : lovesDivineGood b)
    (servile : ∀ x, expectsPenalty x → servileFear x)
    (filial : ∀ x, lovesDivineGood x → filialFear x) :
    servileFear a ∧ filialFear b := ⟨servile a judgmentOfPenalty, filial b adherence⟩

/-- II-II.7.2, co.. Purification from disordered attachment begins by turning to a higher good, which presupposes belief in the God approached. -/
theorem faith_begins_the_upward_movement_of_purification
    {A : Type}
    (beginsPurification turnsToGod believes : A → Prop)
    (a : A)
    (change : beginsPurification a)
    (direction : ∀ x, beginsPurification x → turnsToGod x)
    (approach : ∀ x, turnsToGod x → believes x) :
    believes a := approach a (direction a change)

end Aquinas.FaithEffects
