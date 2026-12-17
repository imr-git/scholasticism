import Scholasticism.Aquinas.MoralMalice

namespace Aquinas.PrinciplesOfMoralDisorder

/-- I-II.71 prologue. Augustine's three examples identify the subject of
    judgment; opposition to the eternal rule supplies a further condition. -/
theorem two_voluntary_utterances_need_not_share_the_same_moral_classification {A : Type}
    (a b : A) (said human contrary disordered sin : A → Prop)
    (first : said a) (second : said b) (speech : ∀ x, said x → human x)
    (against : contrary a) (conforms : ¬ contrary b)
    (measure : ∀ x, contrary x → disordered x) (account : ∀ x, human x → disordered x → sin x)
    (form : ∀ x, sin x → contrary x) :
    said a ∧ said b ∧ sin a ∧ ¬ sin b ∧ a ≠ b := by
  have sinful := Aquinas.MoralVice.formal_and_material_conditions_of_sin human contrary disordered sin
    a (speech a first) against measure account
  exact ⟨first, second, sinful, fun h => conforms (form b h), fun e => conforms (e ▸ against)⟩

/-- I-II.76 prologue. Ignorance is a possible explanation on the side
    of reason. A strong passion can nevertheless explain a choice where
    mere ignorance would have made no difference. -/
theorem a_passion_can_move_a_choice_even_when_ignorance_does_not_explain_that_choice {A : Type}
    (a : A) (stillActs knowledgeWouldPrevent ignoranceCauses fixedAttention changedJudgment moved : A → Prop)
    (resolution : stillActs a) (contrast : ∀ x, stillActs x → ¬ knowledgeWouldPrevent x)
    (test : ∀ x, ignoranceCauses x → knowledgeWouldPrevent x) (attention : fixedAttention a)
    (estimate : ∀ x, fixedAttention x → changedJudgment x)
    (practical : ∀ x, changedJudgment x → moved x) :
    ¬ ignoranceCauses a ∧ changedJudgment a ∧ moved a := by
  have independent := Aquinas.MoralIgnorance.concomitant_ignorance_does_not_explain_the_choice
    stillActs knowledgeWouldPrevent ignoranceCauses a resolution contrast test
  have movement := Aquinas.MoralWeakness.passion_can_move_the_will_through_judgment
    fixedAttention changedJudgment moved a attention estimate practical
  exact ⟨independent, estimate a attention, movement⟩

/-- I-II.76 prologue. Deliberate acceptance of a known loss supplies
    an explanation through the will even where ignorance of that loss is excluded. -/
theorem deliberate_choice_of_a_known_loss_supplies_a_will_based_explanation
    {A : Type} (a : A) (accepts knows chooses malice ignorant : A → Prop)
    (preference : accepts a) (awareness : knows a)
    (election : ∀ x, accepts x → knows x → chooses x) (disorder : ∀ x, chooses x → malice x)
    (opposed : ∀ x, knows x → ¬ ignorant x) :
    malice a ∧ ¬ ignorant a ∧ ¬ (∀ x, malice x → ignorant x) := by
  have deliberate := Aquinas.MoralMalice.a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain
    accepts knows chooses malice a preference awareness election disorder
  exact ⟨deliberate, opposed a awareness, fun all => opposed a awareness (all a deliberate)⟩

end Aquinas.PrinciplesOfMoralDisorder
