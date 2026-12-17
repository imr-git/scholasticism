import Scholasticism.Lombard.Incarnation
namespace Lombard

/-- III.11 c.1, pl-l3d11c1-d1e163. Ambrose’s argument depends on the reading of the commission’s range. -/
theorem commissioned_audience_does_not_include_its_divine_sender {Subject : Type}
    (christ : Subject)
    (creatureInScope hearer : Subject → Prop)
    (humanityMade : Prop)
    (commission : ∀ p, creatureInScope p → hearer p)
    (divineSender : ¬ hearer christ)
    (assumption : humanityMade) :
    ¬ creatureInScope christ ∧ humanityMade := by
  exact ⟨fun h => divineSender (commission christ h), assumption⟩

/-- III.12.1–3, pl-l3d12c2-d1e120. Distinguish varying the circumstances from keeping the same personal union. -/
theorem impeccability_is_considered_with_the_union_retained {Circumstance : Type}
    (united divineSubject sins : Circumstance → Prop)
    (person : ∀ w, united w → divineSubject w)
    (impeccable : ∀ w, divineSubject w → ¬ sins w) :
    ¬ (∃ w, united w ∧ sins w) := by
  rintro ⟨w, union, fall⟩
  exact impeccable w (person w union) fall

/-- III.13, pl-l3d13c1-d1e117 and pl-l3d13c1-d1e239. Luke’s growth is distinguished from first acquiring what was already possessed. -/
theorem later_manifestation_need_not_be_new_acquisition {Perfection : Type}
    (wisdom : Perfection)
    (presentAtConception shownLater firstAcquiredLater : Perfection → Prop)
    (fullness : presentAtConception wisdom)
    (appearance : shownLater wisdom)
    (newness : ∀ x, firstAcquiredLater x → ¬ presentAtConception x) :
    shownLater wisdom ∧ ¬ firstAcquiredLater wisdom := by
  exact ⟨appearance, fun h => newness wisdom h fullness⟩

/-- III.14.1–2, pl-l3d14c1-d1e173. The created soul can know the production of a work without producing it. -/
theorem knowledge_of_creation_does_not_transfer_its_power {Work : Type}
    (creation : Work)
    (knowsHow canPerform : Work → Prop)
    (understands : knowsHow creation)
    (creaturelyLimit : ¬ canPerform creation) :
    ¬ (∀ a, knowsHow a → canPerform a) := by
  exact fun transfer => creaturelyLimit (transfer creation understands)

/-- III.15.1–4, pl-l3d15c2-d1e120. Jerome’s distinction is modeled through the condition of dominating the mind. -/
theorem true_sorrow_need_not_overwhelm_reason {Affect : Type}
    (sorrow : Affect)
    (realSorrow passionProper overcomesReason : Affect → Prop)
    (garden : realSorrow sorrow)
    (ordered : ¬ overcomesReason sorrow)
    (domination : ∀ a, passionProper a → overcomesReason a) :
    realSorrow sorrow ∧ ¬ passionProper sorrow := by
  exact ⟨garden, fun h => ordered (domination sorrow h)⟩

/-- III.16.1–2, pl-l3d16c1-d1e127. Distinguish a chosen condition from its necessary consequence. -/
theorem necessary_death_within_an_assumption_does_not_necessitate_assuming {Circumstance : Type}
    (actual : Circumstance)
    (takesOn dies : Circumstance → Prop)
    (choice : takesOn actual)
    (condition : ∀ w, takesOn w → dies w)
    (free : ∃ w, ¬ takesOn w) :
    dies actual ∧ ¬ (∀ w, takesOn w) := by
  obtain ⟨w, omitted⟩ := free
  exact ⟨condition actual choice, fun necessary => omitted (necessary w)⟩

/-- III.17.1–3, pl-l3d17c2-d1e114. The garden prayer can express natural aversion while assent is fulfilled. -/
theorem natural_aversion_and_settled_assent_have_distinct_ends {Event : Type}
    (death : Event)
    (naturallyAverted accepts occurs : Event → Prop)
    (cup : naturallyAverted death)
    (submission : accepts death)
    (passion : occurs death) :
    (∃ e, accepts e ∧ occurs e) ∧ ¬ (∀ e, naturallyAverted e → ¬ accepts e) := by
  exact ⟨⟨death, submission, passion⟩, fun incompatible => incompatible death cup submission⟩

/-- III.18.1–5, pl-l3d18c2-d1e130. Improvement in one respect leaves room for an unchanged fullness of sanctity. -/
theorem increased_immunity_does_not_imply_increased_holiness {State Measure : Type}
    (before after : State)
    (passible : State → Prop)
    (holiness : State → Measure)
    (full : Measure)
    (passion : passible before)
    (impassible : ¬ passible after)
    (first : holiness before = full)
    (second : holiness after = full) :
    before ≠ after ∧ holiness before = holiness after := by
  exact ⟨fun h => impassible (h ▸ passion), first.trans second.symm⟩

/-- III.19.1–4, pl-l3d19c1-d1e126. This is one argument for redemption amid several in the distinction. -/
theorem received_love_of_the_passion_leads_to_release {Human : Type}
    (receivesPledge lovesGod released : Human → Prop)
    (arousal : ∀ p, receivesPledge p → lovesGod p)
    (justification : ∀ p, lovesGod p → released p) :
    ∀ p, receivesPledge p → released p := by
  exact fun p gift => justification p (arousal p gift)

/-- III.19.5–7, pl-l3d19c7-d1e120. The mediator’s human office presupposes the Incarnation of its subject. -/
theorem common_power_and_singular_mediation {Person : Type}
    (father : Person)
    (redeemingPower mediates incarnate : Person → Prop)
    (common : redeemingPower father)
    (personal : ¬ incarnate father)
    (office : ∀ p, mediates p → incarnate p) :
    ∃ p, redeemingPower p ∧ ¬ mediates p := by
  exact ⟨father, common, fun h => personal (office father h)⟩

/-- III.20.1–4, pl-l3d20c3-d1e114. Actual taking does not imply a right to take based on the victim’s debt. -/
theorem seizure_of_the_innocent_has_no_title_by_debt {Person : Type}
    (christ : Person)
    (seized owesDeath entitledByDebt : Person → Prop)
    (death : seized christ)
    (innocent : ¬ owesDeath christ)
    (title : ∀ p, entitledByDebt p → owesDeath p) :
    ∃ p, seized p ∧ ¬ entitledByDebt p := by
  exact ⟨christ, death, fun h => innocent (title christ h)⟩

end Lombard
