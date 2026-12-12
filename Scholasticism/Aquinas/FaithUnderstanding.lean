import Scholasticism.Aquinas.FaithEffects

namespace Aquinas.FaithUnderstanding

/-- II-II.8.1, co.. A penetrating understanding of truths beyond natural intellectual light requires a higher source of illumination. -/
theorem a_supernatural_light_is_needed_beyond_the_range_of_natural_insight
    {A : Type}
    (penetratesBeyondNatural naturalOnly higherLight : A → Prop)
    (a : A)
    (insight : penetratesBeyondNatural a)
    (bound : ∀ x, naturalOnly x → ¬ penetratesBeyondNatural x)
    (alternatives : naturalOnly a ∨ higherLight a) :
    higherLight a := alternatives.elim (fun n => False.elim (bound a n insight)) id

/-- II-II.8.2, co.. An objection can be seen to be compatible with a teaching even though the teaching’s inner manner remains unseen. -/
theorem recognizing_compatibility_can_coexist_with_faith
    {C : Type}
    (seesNoConflict seesHow believes : C → Prop)
    (p : C)
    (insight : seesNoConflict p)
    (faith : believes p)
    (limit : ∀ c, believes c → ¬ seesHow c) :
    seesNoConflict p ∧ ¬ seesHow p := ⟨insight, limit p faith⟩

/-- II-II.8.3, co.. An act governed by an eternal reason can receive practical guidance from the gift by which that reason is apprehended. -/
theorem understanding_has_a_practical_extension_through_eternal_rules
    {A R : Type}
    (governedBy receivesGuidance : A → R → Prop)
    (contemplated : R → Prop)
    (act : A)
    (rule : R)
    (action : governedBy act rule)
    (sight : contemplated rule)
    (application : ∀ a r, governedBy a r → contemplated r → receivesGuidance a r) :
    receivesGuidance act rule := application act rule action sight

/-- II-II.8.4, co.. The will rightly ordered to supernatural good requires knowledge of the good to which it tends. -/
theorem right_supernatural_willing_requires_apprehension_of_its_end
    {A : Type}
    (grace rightWill graspsEnd : A → Prop)
    (a : A)
    (gift : grace a)
    (love : ∀ x, grace x → rightWill x)
    (cognition : ∀ x, rightWill x → graspsEnd x) :
    graspsEnd a := cognition a (love a gift)

/-- II-II.8.5, co.. Steadfast judgment of the ultimate good under the Spirit’s movement depends on adherence supplied by sanctifying grace. -/
theorem the_gift_in_its_full_sense_requires_right_judgment_of_the_last_end
    {A : Type}
    (gift rightEstimate adheres sanctifyingGrace : A → Prop)
    (a : A)
    (understanding : gift a)
    (insight : ∀ x, gift x → rightEstimate x)
    (orientation : ∀ x, rightEstimate x → adheres x)
    (love : ∀ x, adheres x → sanctifyingGrace x) :
    sanctifyingGrace a := love a (orientation a (insight a understanding))

/-- II-II.8.6, co.. Understanding penetrates the meaning while judgment about divine or created matters has a further office. -/
theorem apprehending_and_judging_distinguish_intellectual_gifts
    {G O : Type}
    (office : G → O)
    (understanding wisdom : G)
    (penetration judgmentOffice : O)
    (first : office understanding = penetration)
    (second : office wisdom = judgmentOffice)
    (offices : penetration ≠ judgmentOffice) :
    understanding ≠ wisdom := fun h => offices (first.symm.trans ((congrArg office h).trans second))

/-- II-II.8.7, co.. The gift of understanding purifies the mind of errors that would treat divine realities as bodily images. -/
theorem intellectual_purity_removes_a_false_corporeal_construal
    {A : Type}
    (understandsTranscendence imaginesAsBody intellectuallyPure : A → Prop)
    (a : A)
    (insight : understandsTranscendence a)
    (negation : ∀ x, understandsTranscendence x → ¬ imaginesAsBody x)
    (cleansing : ∀ x, understandsTranscendence x → intellectuallyPure x) :
    intellectuallyPure a ∧ ¬ imaginesAsBody a := ⟨cleansing a insight, negation a insight⟩

/-- II-II.8.8, co.. Certainty belongs to the intellectual gift’s own exercise and joy to the will delighting in its completion. -/
theorem the_gift_has_an_intellectual_and_a_voluntary_fruit
    {A : Type}
    (perfectedInsight delightsInCompletion certain joyful : A → Prop)
    (a : A)
    (work : perfectedInsight a ∧ delightsInCompletion a)
    (intellect : ∀ x, perfectedInsight x → certain x)
    (will : ∀ x, delightsInCompletion x → joyful x) :
    certain a ∧ joyful a := ⟨intellect a work.1, will a work.2⟩

end Aquinas.FaithUnderstanding
