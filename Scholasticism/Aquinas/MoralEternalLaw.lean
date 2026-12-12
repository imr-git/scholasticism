import Scholasticism.Aquinas.MoralEffectsOfLaw

namespace Aquinas.MoralEternalLaw

/-- I-II.93.1. The exemplar of things made functions as law insofar as that wisdom directs created motions to their due ends. -/
theorem divine_wisdom_is_law_insofar_as_it_directs
    {R : Type}
    (exemplar directs hasCharacterOfLaw : R → Prop)
    (wisdom : R)
    (creation : exemplar wisdom)
    (providence : directs wisdom)
    (ruleOfGovernment : ∀ x, directs x → hasCharacterOfLaw x) :
    exemplar wisdom ∧ hasCharacterOfLaw wisdom := ⟨creation, ruleOfGovernment wisdom providence⟩

/-- I-II.93.2. Participation in truth discloses a likeness of the eternal law without immediate sight of its essence. -/
theorem knowing_common_truths_gives_indirect_knowledge_of_eternal_law
    {A : Type}
    (knowsPrinciples participates knowsByEffect : A → Prop)
    (a : A)
    (principles : knowsPrinciples a)
    (truth : ∀ x, knowsPrinciples x → participates x)
    (likeness : ∀ x, participates x → knowsByEffect x) :
    knowsByEffect a := likeness a (truth a principles)

/-- I-II.93.3. The rule of a subordinate governor participates in the order given by the ruling principle above it. -/
theorem right_laws_of_subordinate_rulers_derive_from_the_highest_rule
    {L : Type}
    (rightRule participates derivesFromHighest : L → Prop)
    (l : L)
    (rational : rightRule l)
    (hierarchy : ∀ x, rightRule x → participates x)
    (governance : ∀ x, participates x → derivesFromHighest x) :
    derivesFromHighest l := governance l (hierarchy l rational)

/-- I-II.93.4. Even a necessary created thing falls under the order governing its being and operation. -/
theorem created_necessity_does_not_exempt_a_thing_from_eternal_law
    {A : Type}
    (necessary created governed underLaw : A → Prop)
    (a : A)
    (nature : necessary a ∧ created a)
    (providence : ∀ x, created x → governed x)
    (eternalRule : ∀ x, governed x → underLaw x) :
    necessary a ∧ underLaw a := ⟨nature.1, eternalRule a (providence a nature.2)⟩

/-- I-II.93.5. A natural being can follow the principles impressed on it without comprehending the precept governed by those principles. -/
theorem natural_inclination_orders_an_irrational_creature_without_recognition
    {A : Type}
    (impressed directed understandsPrecept : A → Prop)
    (a : A)
    (nature : impressed a)
    (order : ∀ x, impressed x → directed x)
    (irrational : ¬ understandsPrecept a) :
    directed a ∧ ¬ understandsPrecept a := ⟨order a nature, irrational⟩

/-- I-II.93.6. A failure on the side of action does not place its agent beyond the order governing what the agent undergoes. -/
theorem failure_of_obedience_leaves_subjection_by_consequence
    {A : Type}
    (disobeys undergoesOrder subjectToOrder : A → Prop)
    (a : A)
    (fault : disobeys a)
    (consequence : ∀ x, disobeys x → undergoesOrder x)
    (governance : ∀ x, undergoesOrder x → subjectToOrder x) :
    subjectToOrder a := governance a (consequence a fault)

end Aquinas.MoralEternalLaw
