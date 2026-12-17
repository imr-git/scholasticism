import Scholasticism.Aquinas.MoralSinSubject

namespace Aquinas.MoralSinCauses

/-- I-II.75.1. The will aims at a changeable good and a failure of guidance explains an unintended disorder in the act. -/
theorem a_positive_act_and_its_disorder_have_different_causal_accounts
    {A : Type}
    (chosenGood guidanceMissing positiveAct disordered intendsDisorder : A → Prop)
    (a : A)
    (will : chosenGood a)
    (defect : guidanceMissing a)
    (purpose : ¬ intendsDisorder a)
    (agency : ∀ x, chosenGood x → positiveAct x)
    (order : ∀ x, positiveAct x → guidanceMissing x → disordered x) :
    positiveAct a ∧ disordered a ∧ ¬ intendsDisorder a := ⟨agency a will, order a (agency a will) defect, purpose⟩

/-- I-II.75.2. The apparent good moves appetite, the absence of the rule permits disorder, and election completes the voluntary act. -/
theorem an_apparent_good_needs_voluntary_completion
    {A : Type}
    (apparentGood lacksRule elects attraction sin : A → Prop)
    (a : A)
    (objectOffered : apparentGood a)
    (missing : lacksRule a)
    (choice : elects a)
    (motive : ∀ x, apparentGood x → attraction x)
    (completion : ∀ x, attraction x → lacksRule x → elects x → sin x) :
    sin a := completion a (motive a objectOffered) missing choice

/-- I-II.75.3. A suggestion to which one refuses consent witnesses the insufficiency of external inducement. -/
theorem external_suggestion_is_insufficient_without_consent
    {A : Type}
    (suggested consent sin : A → Prop)
    (a : A)
    (external : suggested a)
    (refusal : ¬ consent a)
    (completion : ∀ x, sin x → consent x) :
    ¬ (∀ x, suggested x → sin x) := fun h => refusal (completion a (h a external))

/-- I-II.75.4. An agent can choose one disordered act as a means to the end of another and thus give the former a further formal ordering. -/
theorem one_fault_can_give_another_its_end
    {A G : Type}
    (seeks : A → G → Prop)
    (chosenFor : A → A → Prop)
    (takesEnd : A → G → Prop)
    (simony ambition : A)
    (distinction : G)
    (motive : seeks ambition distinction)
    (instrument : chosenFor simony ambition)
    (finality : ∀ x y g, chosenFor x y → seeks y g → takesEnd x g) :
    takesEnd simony distinction := finality simony ambition distinction instrument motive

end Aquinas.MoralSinCauses
