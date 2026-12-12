import Scholasticism.Aquinas.MoralAttainment

namespace Aquinas.MoralConditions

/-- I-II.4.1. Rest in the attained supreme good gives rise to delight. -/
theorem delight_accompanies_happiness
    {P : Type}
    (happy possesses rests delights : P → Prop)
    (p : P)
    (attains : ∀ x, happy x → possesses x)
    (supreme : ∀ x, possesses x → rests x)
    (repose : ∀ x, rests x → delights x)
    (h : happy p) :
    delights p := repose p (supreme p (attains p h))

/-- I-II.4.2. The goodness of the vision explains repose and the explanatory priority is asymmetric. -/
theorem vision_explains_repose
    {G : Type}
    (explains : G → G → Prop)
    (vision delight : G)
    (restFromAct : explains vision delight)
    (asymmetric : ∀ x y, explains x y → ¬ explains y x) :
    ¬ explains delight vision ∧ vision ≠ delight := by
  have prior := asymmetric vision delight restFromAct
  exact ⟨prior, fun eq => prior (eq ▸ restFromAct)⟩

/-- I-II.4.3. Knowledge perfected, hope fulfilled and love at rest yield the three aspects of attainment. -/
theorem vision_comprehension_fruition
    {P : Type}
    (happy perfectKnowledge present loved vision comprehension fruition : P → Prop)
    (p : P)
    (completion : ∀ x, happy x → perfectKnowledge x ∧ present x ∧ loved x)
    (intellect : ∀ x, perfectKnowledge x → vision x)
    (held : ∀ x, present x → comprehension x)
    (repose : ∀ x, present x → loved x → fruition x)
    (h : happy p) :
    vision p ∧ comprehension p ∧ fruition p := by
  obtain ⟨k, attained, love⟩ := completion p h
  exact ⟨intellect p k, held p attained, repose p attained love⟩

/-- I-II.4.4. Vision of goodness by essence orders all the blessed person loves to God. -/
theorem vision_orders_the_will
    {P G : Type}
    (happy seesGoodness upright : P → Prop)
    (loves ordered : P → G → Prop)
    (p : P)
    (vision : ∀ x, happy x → seesGoodness x)
    (objectOfLove : ∀ x g, seesGoodness x → loves x g → ordered x g)
    (rectitude : ∀ x, (∀ g, loves x g → ordered x g) → upright x)
    (h : happy p) :
    upright p := rectitude p (fun g hg => objectOfLove p g (vision p h) hg)

/-- I-II.4.5. Aquinas reads presence with the Lord as excluding walking by faith alone. -/
theorem separated_saints_have_vision
    {P : Type}
    (separatedSaint present faithWithoutSight sees : P → Prop)
    (p : P)
    (paulinePresence : ∀ x, separatedSaint x → present x)
    (pilgrimage : ∀ x, faithWithoutSight x → ¬ present x)
    (modes : ∀ x, faithWithoutSight x ∨ sees x)
    (s : separatedSaint p) :
    sees p := (modes p).resolve_left (fun f => pilgrimage p f (paulinePresence p s))

/-- I-II.4.6. The perfection of the soul cannot exclude its natural union with the body. -/
theorem perfection_does_not_require_disembodiment
    {P G : Type}
    (natural excludes : P → G → Prop)
    (perfected mustFleeBody : P → Prop)
    (p : P)
    (bodilyUnion : G)
    (nature : natural p bodilyUnion)
    (fitting : ∀ x y, perfected x → natural x y → ¬ excludes x y)
    (flight : ∀ x, mustFleeBody x → excludes x bodilyUnion)
    (full : perfected p) :
    ¬ mustFleeBody p := fun flee => fitting p bodilyUnion full nature (flight p flee)

/-- I-II.4.7. The alternatives of separation and spiritual embodiment exclude animal life as a condition of vision. -/
theorem animal_instruments_and_final_vision
    {P G : Type}
    (blessed separated spiritual animalLife : P → Prop)
    (needs : P → G → Prop)
    (external : G → Prop)
    (p : P)
    (g : G)
    (states : ∀ x, blessed x → separated x ∨ spiritual x)
    (disembodied : ∀ x, separated x → ¬ animalLife x)
    (raised : ∀ x, spiritual x → ¬ animalLife x)
    (instruments : ∀ x y, external y → needs x y → animalLife x)
    (h : blessed p)
    (e : external g) :
    ¬ needs p g := by
  intro need
  have life := instruments p g e need
  cases states p h with
  | inl s => exact disembodied p s life
  | inr s => exact raised p s life

/-- I-II.4.8. The sufficiency of divine good excludes a deficiency that friends must supply. -/
theorem fullness_suffices_without_companions
    {P : Type}
    (happy full lacksGood dependsOnFriends : P → Prop)
    (p : P)
    (divineGood : ∀ x, happy x → full x)
    (fullness : ∀ x, full x → ¬ lacksGood x)
    (need : ∀ x, dependsOnFriends x → lacksGood x)
    (h : happy p) :
    ¬ dependsOnFriends p := fun friends => fullness p (divineGood p h) (need p friends)

end Aquinas.MoralConditions
