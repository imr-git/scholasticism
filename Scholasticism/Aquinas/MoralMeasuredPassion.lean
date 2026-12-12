import Scholasticism.Aquinas.MoralPassions

namespace Aquinas.MoralMeasuredPassion

/-- I-II.24.1. Command or voluntary permission brings the movement of sensitive appetite into moral evaluation. -/
theorem passions_evaluated_through_voluntariness
    {A : Type}
    (commanded permitted voluntary morallyAssessable : A → Prop)
    (a : A)
    (control : commanded a ∨ permitted a)
    (direct : ∀ x, commanded x → voluntary x)
    (indirect : ∀ x, permitted x → voluntary x)
    (moral : ∀ x, voluntary x → morallyAssessable x) :
    morallyAssessable a := moral a (control.elim (direct a) (indirect a))

/-- I-II.24.2. A regulated movement of sensitive appetite satisfies the wider Peripatetic description and falls outside the narrower Stoic description. -/
theorem two_senses_of_passion
    {A : Type}
    (sensitive regulated peripatetic stoic : A → Prop)
    (p : A)
    (motion : sensitive p)
    (order : regulated p)
    (peripateticUsage : ∀ x, sensitive x → peripatetic x)
    (stoicUsage : ∀ x, stoic x → ¬ regulated x) :
    peripatetic p ∧ ¬ stoic p := ⟨peripateticUsage p motion, fun h => stoicUsage p h order⟩

/-- I-II.24.3. When both will and sensitive appetite follow reason its order extends to a further human power. -/
theorem regulated_affection_extends_rational_good
    {P F : Type}
    (governed : P → F → Prop)
    (will appetite : F)
    (p : P)
    (different : will ≠ appetite)
    (rationalWilling : governed p will)
    (regulatedPassion : governed p appetite) :
    ∃ x y, x ≠ y ∧ governed p x ∧ governed p y := ⟨will, appetite, different, rationalWilling, regulatedPassion⟩

/-- I-II.24.4. Sorrow precisely at another’s good departs from the rational order through its specified object. -/
theorem envy_has_a_disordered_formal_object
    {A G : Type}
    (envies sadAt moralDefect : A → G → Prop)
    (othersGood : G → Prop)
    (a : A)
    (g : G)
    (envy : envies a g)
    (sorrow : ∀ x y, envies x y → sadAt x y ∧ othersGood y)
    (disorder : ∀ x y, sadAt x y → othersGood y → moralDefect x y) :
    moralDefect a g := disorder a g (sorrow a g envy).1 (sorrow a g envy).2

end Aquinas.MoralMeasuredPassion
