universe u v

namespace Aquinas.Supplement.Contrition

/-- Suppl. 1.1, ad 1. The judgment of the penitent now and the judgment at
    the time of the act can have the same object without being the same willing. -/
theorem the_past_can_be_repudiated {Time : Type u} {Action : Type v}
    (wills : Time → Action → Prop) {thenTime now : Time} {deed : Action}
    (once : wills thenTime deed) (repents : ¬ wills now deed) :
    thenTime ≠ now ∧ ∃ t, ¬ wills t deed := by
  exact ⟨fun equal => repents (equal ▸ once), now, repents⟩

/-- Suppl. 1.1, ad 2. Model of the substance of the act and the form it
    receives. The penitent can take up an act whose form is God's gift alone. -/
theorem divine_gift_and_free_choice_compatible :
    ∃ (contributes : Bool → Bool → Prop),
      contributes false false ∧ contributes true false ∧ contributes false true ∧
      (∀ agent, contributes agent true → agent = false) := by
  -- Agents: false = God, true = penitent. Aspects: false = substance, true = form.
  exact ⟨fun agent aspect => aspect = false ∨ agent = false,
    Or.inl rfl, Or.inl rfl, Or.inr rfl,
    fun _ claim => claim.resolve_left (by decide)⟩

/-- Suppl. 1.1, ad 3. The obligatory purpose of confession and satisfaction
    survives entire remission of the debt of punishment. The text invokes
    the precept independently of uncertainty about one's remission. -/
theorem remission_does_not_cancel_precept
    {Duty : Type u} {confession satisfaction : Duty} (enjoined intended : Duty → Prop)
    (bound : ∀ d, enjoined d → intended d)
    (first : enjoined confession) (second : enjoined satisfaction) :
    intended confession ∧ intended satisfaction :=
  ⟨bound confession first, bound satisfaction second⟩

/-- Suppl. 1.2, sed contra and answer. The answer identifies the specific
    virtue by the object of the act. The sed contra supplies a second route
    to membership in the larger class of acts of virtue. -/
theorem contrition_belongs_to_penance {Act : Type u}
    (contrite repudiatesSin upright actOfPenance meritorious virtuous : Act → Prop)
    (object : ∀ a, contrite a → repudiatesSin a)
    (rectitude : ∀ a, repudiatesSin a → upright a)
    (specific : ∀ a, upright a → repudiatesSin a → actOfPenance a)
    (merit : ∀ a, contrite a → meritorious a)
    (criterion : ∀ a, meritorious a → virtuous a) :
    ∀ a, contrite a → actOfPenance a ∧ virtuous a := by
  intro a ha
  have repentance := object a ha
  exact ⟨specific a (rectitude a repentance) repentance, criterion a (merit a ha)⟩

/-- Suppl. 1.2, ad 1. The passion and the displeasure of the will may both
    qualify as sorrow. The consequence that passions lack meritorious agency
    does not transfer through the shared word. -/
theorem sorrow_in_two_powers :
    ∃ (sorrow passion virtuous : Bool → Prop),
      (∀ x, passion x → sorrow x ∧ ¬ virtuous x) ∧
      sorrow true ∧ virtuous true ∧ passion false ∧ ¬ passion true := by
  refine ⟨fun _ => True, fun x => x = false, fun x => x = true, ?_,
    True.intro, rfl, rfl, by decide⟩
  intro x hx
  subst x
  exact ⟨True.intro, by decide⟩

/-- Suppl. 1.2, ad 2. In the analogy of breaking a solid, attrition still
    leaves some part of the attachment. Contrition reaches every part. -/
theorem partial_and_complete_rejection {Part : Type u} {rejected : Part → Prop}
    (remnant : ∃ p, ¬ rejected p) : ¬ ∀ p, rejected p := by
  obtain ⟨p, remains⟩ := remnant
  exact fun all => remains (all p)

/-- Suppl. 1.3, corpus and ad 2. To receive a form, the numerically same
    subject must subsist when the form arrives. The earlier token act has
    passed. A later formed act therefore has a different identity. -/
theorem an_elapsed_act_cannot_receive_charity {Item : Type u} {Time : Type v}
    (atTime : Item → Time → Prop) (receives : Item → Time → Prop)
    (receptionNeedsSubject : ∀ x t, receives x t → atTime x t)
    {earlier later : Item} {arrival : Time}
    (elapsed : ¬ atTime earlier arrival) (formed : receives later arrival) :
    ¬ receives earlier arrival ∧ earlier ≠ later := by
  have present := receptionNeedsSubject later arrival formed
  exact ⟨fun h => elapsed (receptionNeedsSubject earlier arrival h),
    fun equal => elapsed (equal ▸ present)⟩

/-- Suppl. 1.3, objection 1 and reply. A habit of faith can persist through
    both occasions although the elicited acts differ. The faithful analogy
    requires persistence of the very item in question. -/
theorem a_persistent_habit_and_successive_acts :
    ∃ (persists : Option Bool → Bool → Prop) (formed : Option Bool → Bool → Prop),
      (persists none false ∧ persists none true ∧ ¬ formed none false ∧ formed none true) ∧
      (persists (some false) false ∧ ¬ persists (some false) true) ∧
      (¬ persists (some true) false ∧ persists (some true) true ∧ formed (some true) true) := by
  let present : Option Bool → Bool → Prop := fun x t => x = none ∨ x = some t
  let formed : Option Bool → Bool → Prop := fun x t => present x t ∧ t = true
  refine ⟨present, formed, ?_⟩
  simp [formed, present]

/-- Suppl. 1.3, sed contra. If a single act has a determinate originating
    fear, distinguish servile and filial fear to separate the two acts. -/
theorem different_principles_distinguish_acts {Act : Type u} {Origin : Type v}
    (principle : Act → Origin) {earlier later : Act} {servile filial : Origin}
    (first : principle earlier = servile) (next : principle later = filial)
    (different : servile ≠ filial) : earlier ≠ later :=
  fun same => different (first.symm.trans ((congrArg principle same).trans next))

/-- Suppl. 1.3, corpus. An infused habit of a virtue of the will presupposes
    charity. No such pre-existing unformed habit supplies an alternative
    subject for the proposed transformation. -/
theorem no_unformed_habit_of_penance {Time : Type u} {Habit : Type v}
    (present : Habit → Time → Prop) (infusedWillHabit : Habit → Prop)
    (charity : Time → Prop) (followsCharity : ∀ h t, infusedWillHabit h → present h t → charity t)
    {before : Time} (priorToCharity : ¬ charity before) :
    ¬ ∃ h, infusedWillHabit h ∧ present h before := by
  intro witness
  obtain ⟨h, infused, there⟩ := witness
  exact priorToCharity (followsCharity h before infused there)

/-- Suppl. 1.1, answer. A remaining voluntary attachment to a fault is
    inconsistent with the complete repudiation required for its remission. -/
theorem a_remaining_attachment_excludes_complete_repudiation
    {Fault : Type u} (stillWilled repudiated : Fault → Prop)
    (remission : Prop) (fault : Fault) (attached : stillWilled fault)
    (wholeChange : remission → ∀ f, repudiated f)
    (opposition : ∀ f, repudiated f → ¬ stillWilled f) :
    ¬ remission :=
  fun remitted => opposition fault (wholeChange remitted fault) attached

/-- Suppl. 1.1, ad 3. Actual remission does not by itself establish
    knowledge of its extent, which the proposed excuse would require. -/
theorem uncertainty_blocks_the_proposed_excuse
    (remitted knownToBeRemitted excusedOnThatGround : Prop)
    (possibleRemission : remitted) (uncertainty : ¬ knownToBeRemitted)
    (excuseNeedsKnowledge : excusedOnThatGround → knownToBeRemitted) :
    remitted ∧ ¬ excusedOnThatGround :=
  ⟨possibleRemission, fun excuse => uncertainty (excuseNeedsKnowledge excuse)⟩

end Aquinas.Supplement.Contrition
