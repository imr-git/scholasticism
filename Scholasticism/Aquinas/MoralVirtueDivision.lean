import Scholasticism.Aquinas.MoralIntellectualVirtues

namespace Aquinas.MoralVirtueDivision

/-- I-II.58.1. The sense of mos as inclination locates moral virtue in appetite and distinguishes a speculative virtue. -/
theorem inclination_sets_moral_virtue_apart
    {H : Type}
    (moral inclines appetite speculative : H → Prop)
    (science : H)
    (meaning : ∀ h, moral h → inclines h)
    (motive : ∀ h, inclines h → appetite h)
    (known : speculative science)
    (distinction : ∀ h, speculative h → ¬ appetite h) :
    ¬ moral science := fun h => distinction science known (motive science (meaning science h))

/-- I-II.58.2. Knowing a universal rule while resisting its application defeats the inference from universal knowledge to good action. -/
theorem resistant_appetite_defeats_intellectual_sufficiency
    {A : Type}
    (knowsRule resists choosesWell : A → Prop)
    (agent : A)
    (universal : knowsRule agent)
    (resistance : resists agent)
    (application : ∀ x, resists x → ¬ choosesWell x) :
    ¬ (∀ x, knowsRule x → choosesWell x) := fun h => application agent resistance (h agent universal)

/-- I-II.58.3. The two principles of deliberate action divide virtue according to which principle the habit perfects. -/
theorem two_principles_classify_human_virtue
    {H P : Type}
    (virtue : H → Prop)
    (faculty : H → P)
    (reason appetite : P)
    (intellectual moral : H → Prop)
    (h : H)
    (human : virtue h)
    (principles : ∀ v, virtue v → faculty v = reason ∨ faculty v = appetite)
    (rational : ∀ v, faculty v = reason → intellectual v)
    (appetitive : ∀ v, faculty v = appetite → moral v) :
    intellectual h ∨ moral h := by
  rcases principles h human with r | a
  · exact Or.inl (rational h r)
  · exact Or.inr (appetitive h a)

/-- I-II.58.4. Good choice calls for right deliberation about means, which presupposes understanding of practical principles. -/
theorem good_choice_requires_prudence_and_first_principles
    {A : Type}
    (moral choosesWell judgesMeans prudent graspsPrinciples : A → Prop)
    (agent : A)
    (formed : moral agent)
    (choice : ∀ x, moral x → choosesWell x)
    (means : ∀ x, choosesWell x → judgesMeans x)
    (counsel : ∀ x, judgesMeans x → prudent x)
    (foundation : ∀ x, prudent x → graspsPrinciples x) :
    prudent agent ∧ graspsPrinciples agent := by
  have p := counsel agent (means agent (choice agent formed))
  exact ⟨p, foundation agent p⟩

/-- I-II.58.5. Prudence extends to particular acts and therefore requires the appetitive habit which makes their due ends appear good. -/
theorem practical_reason_requires_well_disposed_ends
    {A : Type}
    (prudent habituallyJudgesParticulars habituallyRightEnd moral : A → Prop)
    (agent : A)
    (practical : prudent agent)
    (concrete : ∀ x, prudent x → habituallyJudgesParticulars x)
    (principle : ∀ x, habituallyJudgesParticulars x → habituallyRightEnd x)
    (connaturality : ∀ x, habituallyRightEnd x → moral x) :
    moral agent := connaturality agent (principle agent (concrete agent practical))

end Aquinas.MoralVirtueDivision
