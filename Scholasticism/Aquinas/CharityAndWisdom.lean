import Scholasticism.Aquinas.CharityPrecepts

namespace Aquinas.CharityAndWisdom

/-- II-II.45.1, co. The argument from the highest cause in sacred doctrine applies to Paul’s account of the Spirit searching the depths of God. -/
theorem disclosure_by_the_spirit_supplies_a_highest_cause_for_judgment
    {C : Type} (god : C) (above : C → C → Prop)
    (disclosed judgedBy : C → Prop) (highest : ∀ c, above god c)
    (spiritualDisclosure : disclosed god) (wisdom : ∀ c, disclosed c → judgedBy c) :
    ∃ c, judgedBy c ∧ ∀ other, above c other :=
  SacredDoctrine.wisdom_from_the_highest_cause god above judgedBy disclosed highest
    spiritualDisclosure wisdom

/-- II-II.45.2, co.. Aquinas relates wisdom to charity through the inward affinity that makes a person judge rightly about divine things. -/
theorem love_can_cause_a_connatural_judgment_whose_act_is_intellectual
    {A : Type}
    (lovesGod hasAffinity judgesThroughAffinity : A → Prop)
    (person : A)
    (charity : lovesGod person)
    (union : ∀ p, lovesGod p → hasAffinity p)
    (judgment : ∀ p, hasAffinity p → judgesThroughAffinity p) :
    hasAffinity person ∧ judgesThroughAffinity person := ⟨union person charity, judgment person (union person charity)⟩

/-- II-II.45.3, co.. What wisdom contemplates can also supply the rule by which a practical question is judged. -/
theorem wisdom_can_direct_a_human_act_by_a_divine_rule
    {R A : Type}
    (contemplates : R → Prop)
    (appliesTo directs : R → A → Prop)
    (ruleOfLife : R)
    (deed : A)
    (truth : contemplates ruleOfLife)
    (practicalBearing : appliesTo ruleOfLife deed)
    (counsel : ∀ r a, contemplates r → appliesTo r a → directs r a) :
    ∃ r, contemplates r ∧ directs r deed := ⟨ruleOfLife, truth, counsel ruleOfLife deed truth practicalBearing⟩

/-- II-II.45.4, co.. The gift of wisdom presupposes connaturality through charity and cannot subsist in a state of fault that excludes charity. -/
theorem a_judgment_requiring_charitable_affinity_is_incompatible_with_loss_of_charity
    {P : Type}
    (wisdom affinity charity mortalFault : P → Prop)
    (person : P)
    (gift : wisdom person)
    (connaturality : ∀ p, wisdom p → affinity p)
    (source : ∀ p, affinity p → charity p)
    (opposition : ∀ p, mortalFault p → ¬ charity p) :
    ¬ mortalFault person := fun h => opposition person h (source person (connaturality person gift))

/-- II-II.45.5, co.. A person can receive sufficient guidance for their own life without also receiving the capacity to teach the divine mysteries to others. -/
theorem wisdom_sufficient_for_ones_salvation_is_distinct_from_a_teaching_gift
    {P : Type}
    (sufficientJudgment teachesMysteries : P → Prop)
    (person : P)
    (personalNeed : sufficientJudgment person)
    (distribution : ¬ teachesMysteries person) :
    ¬ (∀ p, sufficientJudgment p → teachesMysteries p) := fun h => distribution (h person personalNeed)

/-- II-II.45.6, co.. Aquinas relates the beatitude of peacemakers to wisdom through the work of ordering that which constitutes peace. -/
theorem wisdom_can_contribute_to_peace_by_bringing_acts_under_due_order
    {P S : Type}
    (wise : P → Prop)
    (restoresOrder makesPeace : P → S → Prop)
    (person : P)
    (situation : S)
    (wisdom : wise person)
    (ordering : restoresOrder person situation)
    (peace : ∀ p s, wise p → restoresOrder p s → makesPeace p s) :
    makesPeace person situation := peace person situation wisdom ordering

end Aquinas.CharityAndWisdom
