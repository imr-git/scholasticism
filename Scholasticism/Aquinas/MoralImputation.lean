import Scholasticism.Aquinas.MoralExterior

namespace Aquinas.MoralImputation

/-- I-II.21.1. A voluntary act departing from its due rational rule lacks the right order to its end that defines sin. -/
theorem moral_evil_as_departure_from_rule
    {A : Type}
    (voluntary evil departs disordered sinful : A → Prop)
    (a : A)
    (choice : voluntary a)
    (defect : evil a)
    (reason : ∀ x, voluntary x → evil x → departs x)
    (norm : ∀ x, departs x → disordered x)
    (account : ∀ x, voluntary x → disordered x → sinful x) :
    sinful a := account a choice (norm a (reason a choice defect))

/-- I-II.21.2. Evil is imputable to the agent through mastery over the voluntary act. -/
theorem voluntary_mastery_and_blame
    {A : Type}
    (voluntary controlled imputable evil blameworthy : A → Prop)
    (a : A)
    (will : voluntary a)
    (defect : evil a)
    (mastery : ∀ x, voluntary x → controlled x)
    (responsibility : ∀ x, controlled x → imputable x)
    (blame : ∀ x, imputable x → evil x → blameworthy x) :
    blameworthy a := blame a (responsibility a (mastery a will)) defect

/-- I-II.21.3. An injury to one member gives rise to claims by that member and by the community of which the member is a part. -/
theorem injury_to_a_member_concerns_the_community
    {P A : Type}
    (member : P → P → Prop)
    (injured owedRedress : A → P → Prop)
    (injuredPerson community : P)
    (deed : A)
    (harm : injured deed injuredPerson)
    (part : member injuredPerson community)
    (common : ∀ a p c, injured a p → member p c → injured a c)
    (justice : ∀ a p, injured a p → owedRedress a p) :
    owedRedress deed injuredPerson ∧ owedRedress deed community := ⟨justice deed injuredPerson harm, justice deed community (common deed injuredPerson community harm part)⟩

/-- I-II.21.4. The ruler who cares for the common good judges acts that bear upon the community; God governs the universal community. -/
theorem divine_government_and_moral_recompense
    {P A : Type}
    (governs cares : P → Prop)
    (affectsCommon : A → Prop)
    (judges : P → A → Prop)
    (god : P)
    (act : A)
    (divineRule : governs god)
    (ruler : ∀ p, governs p → cares p)
    (common : affectsCommon act)
    (justice : ∀ p a, cares p → affectsCommon a → judges p a) :
    judges god act := justice god act (ruler god divineRule) common

end Aquinas.MoralImputation
