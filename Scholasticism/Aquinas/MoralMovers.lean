import Scholasticism.Aquinas.MoralObjects

namespace Aquinas.MoralMovers

/-- I-II.9.1. The intellect moves the will by presenting an object, while will moves other powers to exercise. -/
theorem intellect_specifies_will
    {F G : Type}
    (presents : F → G → Prop)
    (specifies exercises : F → F → Prop)
    (underUniversal : F → Prop)
    (intellect will subordinate : F)
    (object : G)
    (representation : presents intellect object)
    (form : ∀ f g, presents f g → specifies f will)
    (particular : underUniversal subordinate)
    (command : ∀ f, underUniversal f → exercises will f) :
    specifies intellect will ∧ exercises will subordinate := ⟨form intellect object representation, command subordinate particular⟩

/-- I-II.9.2. A passion can alter how the same option is presented to the will. -/
theorem passion_changes_apparent_suitability
    {State G : Type}
    (suitable movesAsObject : State → G → Prop)
    (anger calm : State)
    (option : G)
    (disposition : suitable anger option ∧ ¬ suitable calm option)
    (presentation : ∀ s g, movesAsObject s g ↔ suitable s g) :
    movesAsObject anger option ∧ ¬ movesAsObject calm option := ⟨(presentation anger option).mpr disposition.1, fun h => disposition.2 ((presentation calm option).mp h)⟩

/-- I-II.9.3. The will actual with respect to an end can move itself with respect to a means. -/
theorem willed_end_moves_will_to_means
    {G : Type}
    (wills : G → Prop)
    (deliberated selfMovesToward : G → G → Prop)
    (health physician : G)
    (endInAct : wills health)
    (counsel : deliberated health physician)
    (transfer : ∀ e m, wills e → deliberated e m → selfMovesToward e m) :
    ∃ e, wills e ∧ selfMovesToward e physician := ⟨health, endInAct, transfer health physician endInAct counsel⟩

/-- I-II.9.4. Self-motion through counsel requires a prior volition and cannot initiate the first volition in the order. -/
theorem first_volition_needs_an_exterior_mover
    {Act : Type}
    (prior : Act → Act → Prop)
    (selfMoved externallyMoved : Act → Prop)
    (firstAct : Act)
    (beginning : ∀ x, ¬ prior x firstAct)
    (mediation : ∀ x, selfMoved x → ∃ y, prior y x)
    (actualization : selfMoved firstAct ∨ externallyMoved firstAct) :
    externallyMoved firstAct := by
  apply actualization.resolve_left
  intro h
  obtain ⟨y, hy⟩ := mediation firstAct h
  exact beginning y hy

/-- I-II.9.5. Direct bodily causality is bounded by corporeal recipients whereas the rational appetite is immaterial. -/
theorem bodily_causes_cannot_directly_move_will
    {Entity : Type}
    (body immaterial : Entity → Prop)
    (direct : Entity → Entity → Prop)
    (star will : Entity)
    (heaven : body star)
    (rational : immaterial will)
    (bound : ∀ x y, body x → direct x y → body y)
    (disjoint : ∀ x, immaterial x → ¬ body x) :
    ¬ direct star will := fun h => disjoint will rational (bound star will heaven h)

/-- I-II.9.6. To originate an inclination from within a nature one must cause that nature. -/
theorem creator_alone_moves_will_from_within
    {Agent : Type}
    (givesVoluntaryMotion causesWill createsRationalSoul : Agent → Prop)
    (god mover : Agent)
    (intrinsic : ∀ x, givesVoluntaryMotion x → causesWill x)
    (faculty : ∀ x, causesWill x → createsRationalSoul x)
    (creation : ∀ x, createsRationalSoul x → x = god)
    (acts : givesVoluntaryMotion mover) :
    mover = god := creation mover (faculty mover (intrinsic mover acts))

end Aquinas.MoralMovers
