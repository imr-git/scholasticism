import Scholasticism.Aquinas.MoralOriginalTransmission
import Scholasticism.Aquinas.MoralWeakness
import Scholasticism.Aquinas.MoralMalice

namespace Aquinas.PassionMaliceAndOrigin

/-- I–II.77 prologue. The verse supplies the three names. The coverage of the psychological classification needs an object division and the readings of the three names. -/
theorem the_three_desires_named_by_john_follow_a_division_of_disordered_sensitive_appetite {Desire : Type}
    (sensitive disordered naturalGood imaginedGood arduousGood flesh eyes pride : Desire → Prop)
    (objects : ∀ x, sensitive x → disordered x → naturalGood x ∨ imaginedGood x ∨ arduousGood x)
    (firstKind : ∀ x, disordered x → naturalGood x → flesh x)
    (secondKind : ∀ x, disordered x → imaginedGood x → eyes x)
    (thirdKind : ∀ x, disordered x → arduousGood x → pride x) :
    ∀ x, sensitive x → disordered x → flesh x ∨ eyes x ∨ pride x := by
  intro x sen dis
  have kinds : (disordered x ∧ naturalGood x) ∨ (disordered x ∧ imaginedGood x) ∨ (disordered x ∧ arduousGood x) := by
    rcases objects x sen dis with n | i | a
    · exact Or.inl ⟨dis, n⟩
    · exact Or.inr (Or.inl ⟨dis, i⟩)
    · exact Or.inr (Or.inr ⟨dis, a⟩)
  exact Aquinas.MoralWeakness.the_threefold_division_follows_the_good_sought
    (fun y => disordered y ∧ naturalGood y) (fun y => disordered y ∧ imaginedGood y)
    (fun y => disordered y ∧ arduousGood y) flesh eyes pride x kinds
    (fun y h => firstKind y h.1 h.2) (fun y h => secondKind y h.1 h.2) (fun y h => thirdKind y h.1 h.2)

/-- I–II.78 prologue. A cause on the side of the will can be exhibited with the deprivation known by the agent. -/
theorem the_loss_in_an_act_of_malice_can_be_known_while_the_temporal_gain_is_preferred {Act : Type}
    (a : Act)
    (acceptsLoss knowsLoss choosesLoss malice unaware : Act → Prop)
    (preference : acceptsLoss a)
    (awareness : knowsLoss a)
    (election : ∀ x, acceptsLoss x → knowsLoss x → choosesLoss x)
    (willRule : ∀ x, choosesLoss x → malice x)
    (opposition : ∀ x, knowsLoss x → ¬ unaware x) :
    malice a ∧ knowsLoss a ∧ ¬ (∀ x, malice x → unaware x) := by
  have h := Aquinas.MoralMalice.a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain acceptsLoss knowsLoss choosesLoss malice a preference awareness election willRule
  exact ⟨h, awareness, fun all => opposition a awareness (all a h)⟩

/-- I–II.81 prologue. The generative relation and the theological premise of a deprived common nature supply a route distinct from external persuasion. -/
theorem a_recipient_can_share_the_inherited_disorder_without_receiving_an_external_suggestion {Nature Person : Type}
    (child : Person)
    (nature : Nature)
    (receives : Person → Nature → Prop)
    (deprived : Nature → Prop)
    (inherits counselled : Person → Prop)
    (generation : receives child nature)
    (fall : deprived nature)
    (propagation : ∀ x n, receives x n → deprived n → inherits x)
    (noCounsel : ¬ counselled child) :
    inherits child ∧ ¬ (∀ p, inherits p → counselled p) := by
  have h := Aquinas.MoralOriginalTransmission.the_disorder_of_shared_nature_reaches_its_recipients receives deprived inherits child nature generation fall propagation
  exact ⟨h, fun all => noCounsel (all child h)⟩

end Aquinas.PassionMaliceAndOrigin
