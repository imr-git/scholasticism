import Scholasticism.Aquinas.CharityAndAlms

namespace Aquinas.CharityAndCorrection

/-- II-II.33.1, co.. Aquinas distinguishes fraternal help under charity from correction under justice by the good immediately intended. -/
theorem correcting_for_the_persons_good_and_for_the_community_have_different_ends
    {A G : Type}
    (endOf : A → G)
    (fraternal judicial : A)
    (amendment commonRight : G)
    (help : endOf fraternal = amendment)
    (justice : endOf judicial = commonRight)
    (ends : amendment ≠ commonRight) :
    fraternal ≠ judicial := fun h => ends (help.symm.trans ((congrArg endOf h).trans justice))

/-- II-II.33.2, co.. An occasion lacking a circumstance necessary for helpful admonition excludes an obligation to admonish at that moment. -/
theorem an_affirmative_precept_need_not_bind_at_every_instant
    {S : Type}
    (appropriate presentlyObligatory : S → Prop)
    (occasion : S)
    (circumstances : ¬ appropriate occasion)
    (precept : ∀ s, presentlyObligatory s → appropriate s) :
    ¬ (∀ s, presentlyObligatory s) := fun every => circumstances (precept occasion (every occasion))

/-- II-II.33.3, co.. A person outside an office can still act from the charity that supplies fraternal assistance. -/
theorem seeking_a_neighbors_good_can_extend_beyond_holders_of_office
    {P : Type}
    (office helpsFraternally : P → Prop)
    (neighbor : P)
    (lay : ¬ office neighbor)
    (care : helpsFraternally neighbor) :
    ¬ (∀ p, helpsFraternally p → office p) := fun h => lay (h neighbor care)

/-- II-II.33.4, co.. The fraternal office extends to a superior under the conditions of charity and reverence Aquinas reads in First Timothy. -/
theorem a_subordinate_can_offer_a_superior_a_respectful_appeal
    {P : Type}
    (under : P → P → Prop)
    (actsForGood respectful mayAdmonish : P → P → Prop)
    (student superior : P)
    (position : under student superior)
    (care : actsForGood student superior)
    (manner : respectful student superior)
    (correction : ∀ a b, under a b → actsForGood a b → respectful a b → mayAdmonish a b) :
    mayAdmonish student superior := correction student superior position care manner

/-- II-II.33.5, co.. A person aware of the same fault can include themselves in the call to amend, avoiding the claim to personal exemption. -/
theorem sharing_a_fault_allows_a_humble_invitation_to_joint_repentance
    {P : Type}
    (needsRepentance invited : P → Prop)
    (speaker hearer : P)
    (ownFault : needsRepentance speaker)
    (othersFault : needsRepentance hearer)
    (mutualAppeal : ∀ p, needsRepentance p → invited p) :
    invited speaker ∧ invited hearer := ⟨mutualAppeal speaker ownFault, mutualAppeal hearer othersFault⟩

/-- II-II.33.6, co.. Fraternal admonition is governed by the purpose of amendment, allowing it to be withheld when it is expected to produce the opposite result. -/
theorem a_remedy_likely_to_worsen_the_fault_fails_its_own_end
    {A : Type}
    (worsens aptForAmendment requiredAsRemedy : A → Prop)
    (warning : A)
    (forecast : worsens warning)
    (contrary : ∀ a, worsens a → ¬ aptForAmendment a)
    (endRule : ∀ a, requiredAsRemedy a → aptForAmendment a) :
    ¬ requiredAsRemedy warning := fun h => contrary warning forecast (endRule warning h)

/-- II-II.33.7, co.. Where only the wrongdoer’s own amendment is needed and a private approach suffices, unnecessary disclosure would sacrifice a further good. -/
theorem private_amendment_can_preserve_both_conscience_and_reputation
    {A : Type}
    (restores protectsReputation : A → Prop)
    (privateApproach : A)
    (amendment : restores privateApproach)
    (discretion : protectsReputation privateApproach) :
    ¬ (∀ a, restores a → ¬ protectsReputation a) := fun h => h privateApproach amendment discretion

/-- II-II.33.8, co.. Matthew’s introduction of witnesses lies between a private appeal and a public hearing when each step precedes the next. -/
theorem a_limited_hearing_can_form_an_intermediate_stage
    {S : Type}
    (precedes : S → S → Prop)
    (privateAppeal witnesses publicHearing : S)
    (firstStep : precedes privateAppeal witnesses)
    (nextStep : precedes witnesses publicHearing)
    (order : ∀ x y z, precedes x y → precedes y z → precedes x z) :
    precedes privateAppeal publicHearing := order privateAppeal witnesses publicHearing firstStep nextStep

end Aquinas.CharityAndCorrection
