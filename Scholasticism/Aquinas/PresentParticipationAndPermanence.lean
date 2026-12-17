import Scholasticism.Aquinas.CapacityAndDegreesOfHappiness

namespace Aquinas.PresentParticipationAndPermanence

/-- I-II.5.3 arg. 1 and ad 1. The blameless traveler may be called
    blessed through hope (Rom 8:24) or through a present share. -/
theorem the_psalms_predicate_can_apply_to_the_traveler_in_either_of_two_senses {P : Type}
    (p : P) (walks hopes shares calledBlessed alreadyPerfect : P → Prop) (law : walks p)
    (grounds : ∀ x, walks x → hopes x ∨ shares x) (hope : ∀ x, hopes x → calledBlessed x)
    (participation : ∀ x, shares x → calledBlessed x) (onTheWay : ¬ alreadyPerfect p) :
    calledBlessed p ∧ ¬ (∀ x, calledBlessed x → alreadyPerfect x) := by
  have named := (grounds p law).elim (hope p) (participation p)
  exact ⟨named, fun rule => onTheWay (rule p named)⟩

/-- I-II.5.3 arg. 2 and ad 2. Two people may both be finite participants.
    Only one reaches the divine essence as object of the operation. -/
theorem two_finite_participants_can_differ_in_the_species_of_their_operations {P : Type}
    (wayfarer saint : P) (finite knowsByEssence complete : P → Prop)
    (finiteWay : finite wayfarer) (finiteSaint : finite saint)
    (indirect : ¬ knowsByEssence wayfarer) (direct : knowsByEssence saint)
    (specifies : ∀ x, complete x ↔ knowsByEssence x) :
    finite wayfarer ∧ finite saint ∧ ¬ complete wayfarer ∧ complete saint ∧
      ¬ (∀ x, finite x → ¬ complete x) := by
  have happy := (specifies saint).mpr direct
  exact ⟨finiteWay, finiteSaint, fun h => indirect ((specifies wayfarer).mp h),
    happy, fun denies => denies saint finiteSaint happy⟩

/-- I-II.5.3 arg. 3 and ad 3. A common judgment can correctly recognize
    likeness without correctly identifying the likeness with its exemplar. -/
theorem popular_judgment_can_have_a_true_basis_while_mistaking_likeness_for_the_end
    {G : Type} (present final : G) (resembles : G → G → Prop) (accepted : G → Prop)
    (common : accepted present) (basis : resembles present final) (distinct : present ≠ final) :
    (∃ g, accepted g ∧ resembles g final) ∧ ¬ (∀ g, accepted g → g = final) :=
  ⟨⟨present, common, basis⟩, fun rule => distinct (rule present common)⟩

/-- I-II.5.3 s.c. and co. Job's misery and the natural desire for
    lasting life give independent exclusions of perfect present happiness. -/
theorem present_misery_and_unfulfilled_desire_each_exclude_perfect_happiness {P G E : Type}
    (p : P) (life : G) (present perfect : P → Prop) (wants keeps : P → G → Prop)
    (suffers : P → E → Prop) (here : present p) (job : ∀ x, present x → ∃ e, suffers x e)
    (good : ∀ x e, perfect x → ¬ suffers x e) (mortal : ∀ x, present x → ¬ keeps x life)
    (desire : wants p life) (satiety : ∀ x g, perfect x → wants x g → keeps x g) :
    ((∃ e, suffers p e) ∧ ¬ perfect p) ∧ ((wants p life ∧ ¬ keeps p life) ∧ ¬ perfect p) := by
  obtain ⟨e, affliction⟩ := job p here
  have fromEvil := fun h => good p e h affliction
  have fromDesire := Aquinas.MoralAcquisition.mortality_leaves_desire_unfulfilled
    present perfect wants keeps life p mortal desire satiety here
  exact ⟨⟨⟨e, affliction⟩, fromEvil⟩, ⟨desire, mortal p here⟩, fromDesire⟩

/-- I-II.5.3 co. The mode of ordinary embodied cognition in I.12.11
    excludes abiding beatitude. Its scope leaves extraordinary rapture open. -/
theorem ordinary_embodied_cognition_precludes_the_vision_required_for_complete_happiness
    {P F : Type} (ordinary sees blessed : P → Prop) (uses : P → F → Prop) (material adequate : F → Prop)
    (embodied : ∀ x, ordinary x → sees x → ∃ f, material f ∧ uses x f ∧ adequate f)
    (disparity : ∀ f, material f → ¬ adequate f) (endOfMan : ∀ x, blessed x → sees x) :
    ∀ p, ordinary p → ¬ blessed p := by
  have exclusion := Aquinas.Prima.ordinary_embodied_mode_excludes_vision P F
    ordinary sees uses material adequate embodied disparity
  exact fun p h b => exclusion p h (endOfMan p b)

/-- I-II.5.4 co. Failing knowledge or total distraction can interrupt
    contemplation. Even when external acts are blocked, enduring the
    adversity well can leave a genuine act of virtue. -/
theorem adversity_can_limit_virtuous_activity_without_removing_every_act {S A : Type}
    (s : S) (blocked endures : A) (performs virtuous : S → A → Prop)
    (obstructed bearsWell : S → Prop) (obstacle : obstructed s)
    (impedes : ∀ x, obstructed x → ¬ performs x blocked)
    (response : bearsWell s) (virtue : ∀ x, bearsWell x → performs x endures ∧ virtuous x endures) :
    ¬ performs s blocked ∧ (∃ a, performs s a ∧ virtuous s a) ∧ endures ≠ blocked := by
  obtain ⟨act, good⟩ := virtue s response
  have stopped := impedes s obstacle
  exact ⟨stopped, ⟨endures, act, good⟩, fun h => stopped (h ▸ act)⟩

theorem loss_of_knowledge_or_attention_interrupts_contemplation_while_vice_removes_virtuous_action
    {S : Type} (contemplates knows attends actsVirtuously vicious : S → Prop)
    (operation : ∀ s, contemplates s → knows s ∧ attends s)
    (contrary : ∀ s, vicious s → ¬ actsVirtuously s) :
    (∀ s, ¬ knows s ∨ ¬ attends s → ¬ contemplates s) ∧
      (∀ s, vicious s → ¬ actsVirtuously s) := by
  refine ⟨?_, contrary⟩
  intro s lacks c
  exact lacks.elim (fun h => h (operation s c).1) (fun h => h (operation s c).2)

/-- I-II.5.4 co. Distinguish loss, justified confidence and the fear
    arising from an unsecured future. Excluding error matters for security. -/
theorem perfect_happiness_excludes_both_fear_and_a_falsely_assured_future_loss {P : Type}
    (happy assured loss error afraid : P → Prop) (p : P) (blessed : happy p)
    (peace : ∀ x, happy x → ¬ afraid x) (insecure : ∀ x, happy x → ¬ assured x → afraid x)
    (falsity : ∀ x, assured x → loss x → error x) (truth : ∀ x, happy x → ¬ error x) :
    assured p ∧ ¬ afraid p ∧ ¬ loss p := by
  have secure : ∀ x, happy x → assured x := fun x h =>
    Classical.byContradiction (fun n => peace x h (insecure x h n))
  exact ⟨secure p blessed, peace p blessed,
    Aquinas.MoralAcquisition.security_of_perfect_happiness happy assured loss error p secure falsity truth blessed⟩

/-- I-II.5.4 co. The vision has neither insufficiency nor bitterness.
    A voluntary abandonment therefore has neither of its possible grounds. -/
theorem sufficiency_and_the_absence_of_bitterness_exclude_voluntary_abandonment {P : Type}
    (p : P) (sees lacks bitter abandons : P → Prop) (vision : sees p)
    (psalmWisdom : ∀ x, sees x → ¬ lacks x) (companionship : ∀ x, sees x → ¬ bitter x)
    (grounds : ∀ x, abandons x → lacks x ∨ bitter x) : ¬ abandons p :=
  fun h => (grounds p h).elim (psalmWisdom p vision) (companionship p vision)

/-- I-II.5.4 co. Three possible ways of losing vision are scrutinized:
    withdrawal by the will, a divine penalty, and exclusion by another agent. -/
theorem rectitude_and_the_superiority_of_union_close_the_other_two_routes_to_loss {P G : Type}
    (p : P) (happy sees upright fault penalty selfLoss outsideLoss loss : P → Prop)
    (loves ordered : P → G → Prop) (h : happy p) (vision : ∀ x, happy x → sees x)
    (order : ∀ x g, sees x → loves x g → ordered x g)
    (rectitude : ∀ x, (∀ g, loves x g → ordered x g) → upright x)
    (innocence : ∀ x, upright x → ¬ fault x) (justice : ∀ x, penalty x → fault x)
    (volition : ¬ selfLoss p) (union : ∀ x, sees x → ¬ outsideLoss x)
    (routes : ∀ x, loss x → selfLoss x ∨ penalty x ∨ outsideLoss x) :
    ¬ penalty p ∧ ¬ outsideLoss p ∧ ¬ loss p := by
  have right := Aquinas.MoralConditions.vision_orders_the_will happy sees upright loves ordered
    p vision order rectitude h
  have noPenalty := fun q => innocence p right (justice p q)
  have noAgent := union p (vision p h)
  exact ⟨noPenalty, noAgent, fun l => (routes p l).elim volition (fun e => e.elim noPenalty noAgent)⟩

/-- I-II.5.4 arg. 1 and ad 1. A change in some natural condition
    is compatible with the enduring participation given through elevation. -/
theorem mutability_in_a_natural_respect_does_not_force_the_loss_of_a_divine_gift :
    ∃ (naturalState : Nat → Nat) (participates : Nat → Prop),
      naturalState 0 ≠ naturalState 1 ∧ (∀ t, participates t) ∧ ¬ (∃ t, ¬ participates t) :=
  ⟨id, fun _ => True, by decide, fun _ => trivial, fun ⟨_, h⟩ => h trivial⟩

/-- I-II.5.4 arg. 2 and ad 2. The choice between means supplies no
    corresponding choice concerning the necessary final end. -/
theorem alternative_willing_of_means_can_coexist_with_invariable_willing_of_the_end :
    ∃ (willsMeans willsEnd : Bool → Prop), willsMeans true ∧ ¬ willsMeans false ∧
      (∀ s, willsEnd s) ∧ ¬ (∃ s, ¬ willsEnd s) :=
  ⟨fun s => s = true, fun _ => True, rfl, by decide, fun _ => trivial, fun ⟨_, h⟩ => h trivial⟩

/-- I-II.5.4 arg. 3, s.c. and ad 3. A first instant for a participant
    is compatible with an eternal continuation. Matthew 25 supplies
    the theological promise; the temporal model checks the inference. -/
theorem an_acquired_participation_with_a_first_stage_can_have_no_last_stage :
    ∃ receives : Nat → Prop, ¬ receives 0 ∧ receives 1 ∧
      (∀ t, receives t → receives (t+1)) ∧ ¬ (∃ t, receives t ∧ ¬ receives (t+1)) := by
  let receives := fun t : Nat => 0 < t
  have continuation : ∀ t, receives t → receives (t+1) := fun t _ => Nat.zero_lt_succ t
  exact ⟨receives, by decide, by decide, continuation, fun ⟨t, here, ceases⟩ => ceases (continuation t here)⟩

/-- I-II.5.4 s.c. and conclusion of the answer. Matthew's promise
    rules out a subsequent return to misery for a participant who enters. -/
theorem the_promised_continuance_excludes_an_alternating_return_to_misery {P : Type}
    (p : P) (entered : Nat) (life blessed miserable : P → Nat → Prop)
    (promise : ∀ t, entered ≤ t → life p t) (identification : ∀ x t, life x t → blessed x t)
    (exclusive : ∀ x t, blessed x t → ¬ miserable x t) :
    blessed p entered ∧ ¬ (∃ t, entered ≤ t ∧ miserable p t) :=
  ⟨identification p entered (promise entered (Nat.le_refl _)), fun ⟨t, later, m⟩ =>
    exclusive p t (identification p t (promise t later)) m⟩

end Aquinas.PresentParticipationAndPermanence
