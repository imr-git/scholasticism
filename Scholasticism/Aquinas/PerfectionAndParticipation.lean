import Scholasticism.Aquinas.Perfection
import Scholasticism.Aquinas.MatterAndSubsistence

namespace Aquinas.PerfectionAndParticipation

/-- I.4 pr. The description of a thing as good in a respect appeals to
    its perfection in that respect. The same explanation can establish
    goodness through an independently given criterion of completeness. -/
theorem completeness_in_a_respect_supplies_the_ground_of_goodness {E R : Type}
    (due actual : E → R → Prop) (perfect good : E → Prop)
    (account : ∀ x, (∀ r, due x r → actual x r) → perfect x)
    (denomination : ∀ x, perfect x → good x) :
    ∀ x, (∀ r, due x r → actual x r) → good x :=
  fun x complete => denomination x (account x complete)

/-- I.4.1 arg. 1 and ad 1. An etymology drawn from the completion of a
    process does not require a process in every complete bearer. -/
theorem unmade_actuality_can_satisfy_the_extended_sense_of_perfect {E F : Type}
    (g : E) (made : E → Prop) (due actualizable actual : F → Prop)
    (noMaking : ¬ made g) (reception : ∀ f, due f → ¬ actual f → actualizable f)
    (pure : ∀ f, ¬ actualizable f) :
    (∀ f, due f → actual f) ∧ ¬ ((∀ f, due f → actual f) → made g) := by
  have complete := Aquinas.Prima.first_agent_lacks_no_due_actuality F due actualizable actual reception pure
  exact ⟨complete, fun toMade => noMaking (toMade complete)⟩

/-- I.4.1 arg. 2 and ad 2. A seed begins the generation of one plant
    even though the parent plant is already actual and prior to the seed. -/
theorem a_material_beginning_of_one_generation_need_not_be_absolutely_first {E : Type}
    (parent seed offspring : E) (begins prior : E → E → Prop) (actual : E → Prop)
    (localStart : begins seed offspring) (parentActual : actual parent) (parentPrior : prior parent seed) :
    begins seed offspring ∧ (∃ x, actual x ∧ prior x seed) ∧
      ¬ (∀ x y, begins x y → ¬ ∃ z, prior z x) :=
  ⟨localStart, ⟨parent, parentActual, parentPrior⟩,
    fun claim => claim seed offspring localStart ⟨parent, parentPrior⟩⟩

/-- I.4.1 arg. 3 and ad 3. The esse of a person or horse is the received
    act. The objection reverses the direction of reception by treating
    what is common in predication as a common material receiver. -/
theorem universal_scope_of_being_does_not_reverse_reception {E : Type}
    (form esse : E) (receives : E → E → Prop) (actual : E → Prop)
    (receivesBeing : receives form esse) (asymmetry : ∀ x y, receives x y → ¬ receives y x)
    (actuality : ∀ x, receives x esse → actual x) :
    actual form ∧ ¬ receives esse form :=
  ⟨actuality form receivesBeing, asymmetry form esse receivesBeing⟩

/-- I.4.1 s.c. The imperative in Matthew 5 takes the Father's
    perfection as the standard held out to the addressee. Its presence
    in an injunction does not require the addressee already to possess it. -/
theorem the_fathers_perfection_is_presupposed_by_the_matthean_comparison {E : Type}
    (father hearer : E) (proposed : E → E → Prop) (perfect : E → Prop)
    (matthew : proposed hearer father) (standard : ∀ a b, proposed a b → perfect b) :
    perfect father := standard hearer father matthew

/-- I.4.1 co. Distinguish first matter, considered precisely as open to
    determination, from the first agent, considered precisely as actual.
    A comparison of material principles alone cannot classify both. -/
theorem a_material_and_an_efficient_principle_admit_opposite_orders_of_perfection {E F : Type}
    (material efficient : E) (due actual : E → F → Prop)
    (unfulfilled : ∃ f, due material f ∧ ¬ actual material f)
    (fulfilled : ∀ f, due efficient f → actual efficient f) :
    material ≠ efficient ∧ ¬ (∀ f, due material f → actual material f) := by
  obtain ⟨f, h, missing⟩ := unfulfilled
  exact ⟨fun eq => missing (eq ▸ fulfilled f (eq ▸ h)), fun all => missing (all f h)⟩

/-- I.4.2 args. 1–2 and replies. One power can produce opposed qualities
    in different subjects. The model has no recipient in which the
    opposed forms coexist, yet both effects have the same source. -/
theorem one_causal_power_can_account_for_opposed_determinations_in_distinct_effects :
    ∃ (acts : Unit → Bool → Prop) (realizes : Bool → Bool → Prop),
      (∀ quality, ∃ x, acts () x ∧ realizes x quality) ∧
      (∀ x, ¬ (realizes x true ∧ realizes x false)) := by
  refine ⟨fun _ _ => True, Eq, fun q => ⟨q, True.intro, rfl⟩, ?_⟩
  intro x pair
  exact Bool.noConfusion (pair.1.symm.trans pair.2)

/-- I.4.2 s.c. Dionysius attributes the antecedent possession of what
    exists to one source. The inference to universal perfection takes
    this antecedence in the causal sense specified by the answer. -/
theorem dionysian_precontainment_supplies_every_communicated_perfection {E F : Type}
    (g : E) (has precontains eminent : E → F → Prop)
    (dionysius : ∀ x f, has x f → precontains g f) (sense : ∀ f, precontains g f → eminent g f) :
    ∀ f, (∃ x, has x f) → eminent g f :=
  fun f ⟨x, h⟩ => sense f (dionysius x f h)

/-- I.4.2 co., first route. Refine the earlier disjunction of possession
    in the same account and eminent possession. Univocal communication
    presupposes a shared order, which cannot contain the first cause. -/
theorem the_perfections_of_effects_preexist_eminently_in_a_nongeneric_first_cause {E F : Type}
    (g : E) (creature : E → Prop) (causes sharesOrder : E → E → Prop)
    (has sameMode eminent : E → F → Prop)
    (first : ∀ x, creature x → causes g x)
    (communication : ∀ a x f, causes a x → has x f → sameMode a f ∧ sharesOrder a x ∨ eminent a f)
    (transcendent : ∀ x, creature x → ¬ sharesOrder g x) :
    ∀ x f, creature x → has x f → eminent g f := by
  intro x f c h
  rcases communication g x f (first x c) h with univocal | higher
  · exact (transcendent x c univocal.2).elim
  · exact higher

/-- I.4.2 co., second route. Heat is limited in the hot thing according
    to its participation. The corresponding limitation in a subsistent
    act of being would demand a receiving subject distinct from the act. -/
theorem subsistent_being_excludes_the_restriction_of_a_perfection_by_a_receiver {E F : Type}
    (essence being : E) (receptive potential : E → Prop)
    (act : essence ≠ being → receptive essence) (potency : ∀ x, receptive x → potential x)
    (pure : ¬ potential essence) (belongs has : F → Prop)
    (limitation : ∀ f, belongs f → ¬ has f → essence ≠ being) :
    ∀ f, belongs f → has f := by
  have identity := Aquinas.MatterAndSubsistence.pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being
    essence being receptive potential act potency pure
  intro f hf
  exact Classical.byContradiction (fun missing => limitation f hf missing identity)

/-- I.4.2 arg. 3 and ad 3. Wisdom adds life and life adds being in
    the recipient. A bare existent is possible within that inclusion
    order. This does not exclude wisdom or life in the source of the
    whole perfection of being. -/
theorem nested_created_perfections_do_not_exhaust_the_perfection_of_subsistent_being {E F : Type}
    (bare g : E) (life wisdom : F) (existsAs living wise : E → Prop)
    (has : E → F → Prop) (belongs : F → Prop)
    (existence : existsAs bare) (lifeless : ¬ living bare)
    (higher : ∀ x, wise x → living x) (lower : ∀ x, living x → existsAs x)
    (full : ∀ f, belongs f → has g f) (modes : belongs life ∧ belongs wisdom) :
    (∀ x, wise x → existsAs x) ∧ ¬ (∀ x, existsAs x → living x) ∧ has g life ∧ has g wisdom :=
  ⟨fun x h => lower x (higher x h), fun all => lifeless (all bare existence),
    full life modes.1, full wisdom modes.2⟩

/-- I.4.1 ad 2. An unactualized capacity needs an actual agent to bring
    it to act. A parent is the illustrative case, while the principle
    also rules out any first origin that is wholly passive. -/
theorem the_transition_from_capacity_to_act_requires_an_already_actual_principle {E : Type}
    (s : E) (transition actual : E → Prop) (actualizes prior : E → E → Prop)
    (change : transition s) (mover : ∀ x, transition x → ∃ a, actual a ∧ actualizes a x)
    (order : ∀ a x, actualizes a x → prior a x) :
    ∃ a, actual a ∧ prior a s := by
  obtain ⟨a, ha, gives⟩ := mover s change
  exact ⟨a, ha, order a s gives⟩

/-- I.4.2 co. Passive potency can precede a perfected effect without
    possessing the perfected quality. Active power must be sufficient
    to produce the effect. The word pre-exists alone cannot settle which
    causal relation is intended. -/
theorem passive_capacity_and_productive_power_can_precede_the_same_effect_differently {E : Type}
    (m a e : E) (receives produces : E → E → Prop) (capable actual : E → Prop)
    (material : receives m e) (passive : ¬ actual m)
    (agent : produces a e) (agency : ∀ x y, produces x y → capable x ∧ actual x) :
    (∃ x, receives x e ∧ ¬ actual x) ∧ (∃ x, produces x e ∧ capable x ∧ actual x) ∧ m ≠ a := by
  have power := agency a e agent
  exact ⟨⟨m, material, passive⟩, ⟨a, agent, power⟩, fun eq => passive (eq ▸ power.2)⟩

/-- I.4.2 ad 3. Considered as formal accounts, wisdom presupposes life
    and life presupposes being. Comparison of recipients by the extra
    actuality they possess runs in the opposite direction. -/
theorem the_priority_of_formal_accounts_and_the_rank_of_recipients_can_run_in_opposite_directions
    {F E : Type} (being life wisdom : F) (bare living wise : E)
    (presupposes : F → F → Prop) (richer : E → E → Prop)
    (depends : presupposes wisdom life ∧ presupposes life being)
    (gains : richer wise living ∧ richer living bare)
    (formalOrder : ∀ x y z, presupposes x y → presupposes y z → presupposes x z)
    (recipientOrder : ∀ x y z, richer x y → richer y z → richer x z) :
    presupposes wisdom being ∧ richer wise bare :=
  ⟨formalOrder _ _ _ depends.1 depends.2, recipientOrder _ _ _ gains.1 gains.2⟩

end Aquinas.PerfectionAndParticipation
