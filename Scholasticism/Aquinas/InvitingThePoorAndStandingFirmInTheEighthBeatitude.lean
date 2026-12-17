import Scholasticism.Aquinas.TheChildCalledHappyAndTheHearersOnThePlain

namespace Aquinas.InvitingThePoorAndStandingFirmInTheEighthBeatitude

inductive EarlyBlessing where
  | poverty | meekness | mourning | hungerForJustice | mercy
  deriving DecidableEq

def material : EarlyBlessing → MoralGifts.Gift
  | .poverty | .mourning => .fear
  | .meekness => .fortitude
  | .hungerForJustice | .mercy => .piety

def motive : EarlyBlessing → MoralGifts.Gift
  | .poverty => .fear
  | .meekness => .piety
  | .mourning => .knowledge
  | .hungerForJustice => .fortitude
  | .mercy => .counsel

/-- I-II.69.3 co. and ad 1. Inward ordering and justice toward another can prepare a person through purity and peace. A terminal act of sight being named on the side of reward defeats the inference that contemplation is absent from the beatitudes. -/
theorem the_effects_of_active_life_can_be_merits_while_the_contemplation_they_prepare_is_a_reward
    {P : Type} (inward just pure peace prepared : P → Prop) (p : P)
    (active : inward p ∧ just p) (cleans : ∀ x, inward x → pure x)
    (pacifies : ∀ x, just x → peace x) (disposes : ∀ x, pure x → peace x → prepared x)
    {O : Type} (merit reward named : O → Prop) (vision : O)
    (promised : reward vision) (included : ∀ a, reward a → named a) (finalAct : ¬ merit vision) :
    prepared p ∧ (named vision ∧ ¬ merit vision) ∧ ¬ (∀ a, named a → merit a) := by
  have prep := MoralBeatitudes.purity_and_peace_prepare_for_contemplation
    inward just pure peace prepared p active cleans pacifies disposes
  exact ⟨prep, ⟨included _ promised, finalAct⟩, fun all => finalAct (all _ (included _ promised))⟩

/-- I-II.69.3 arg. 2 and ad 2. Deliberating and judging can be ordered to active performance. A list of terminal works can include the work they direct without explicitly listing the deliberation. -/
theorem a_directive_gift_can_be_present_through_the_work_it_directs
    {A : Type} (listed : A → Prop) (orders : A → A → Prop) (counsel mercy : A)
    (guidance : orders counsel mercy) (culmination : listed mercy) (preparatory : ¬ listed counsel) :
    (∃ work, listed work ∧ orders counsel work) ∧ counsel ≠ mercy ∧
      ¬ (∀ a b, orders a b → listed b → listed a) :=
  ⟨⟨mercy, culmination, guidance⟩, fun eq => preparatory (eq.symm ▸ culmination),
    fun rule => preparatory (rule _ _ guidance culmination)⟩

/-- I-II.69.3 arg. 3 and ad 3. Of the first five blessings poverty is assigned to fear under both readings. Meekness, mourning, hunger for justice and mercy each change gift when one passes from execution to the motive emphasized by Augustine. -/
theorem ranking_the_first_five_by_material_execution_and_by_principal_motive_changes_four_attributions
    (b : EarlyBlessing) : material b = motive b ↔ b = .poverty := by
  cases b <;> decide

/-- I-II.69.3 arg. 4 and ad 4. The correction in Job, the refusal in the Psalm, and wisdom in Proverbs can each receive an interpretation. The three results do not without a general classificatory premise account for every possible scriptural saying. -/
theorem three_scriptural_reductions_do_not_by_themselves_establish_an_exhaustive_classification : ∃ (classified : Nat → Prop), classified 0 ∧ classified 1 ∧ classified 2 ∧ ¬ (∀ n, classified n) := by
  refine ⟨fun n => n < 3, by decide, by decide, by decide, ?_⟩
  exact fun all => Nat.lt_irrefl 3 (all 3)

/-- I-II.69.3 s.c. 1 and ad 5. Under the stated principle of stable adherence to the earlier goods, persecution supplies a test. An observed abandonment of one such good refutes complete firmness. -/
theorem the_eighth_beatitude_tests_firmness_in_the_earlier_goods_under_persecution
    {B T : Type} (earlier : B → Prop) (trial : T → Prop) (keeps : B → T → Prop)
    (firm : Prop) (stability : firm → ∀ b t, earlier b → trial t → keeps b t)
    (b : B) (t : T) (good : earlier b) (persecution : trial t) :
    (firm → keeps b t) ∧ (¬ keeps b t → ¬ firm) :=
  ⟨fun h => stability h _ _ good persecution, fun abandons h => abandons (stability h _ _ good persecution)⟩

/-- I-II.69.3 co. When reverence for God supplies the motive of mercy and need supplies the ground of selection, a guest can be eligible without kinship or a prospect of repayment. -/
theorem the_need_of_an_unconnected_guest_can_be_sufficient_for_an_invitation
    {P : Type} (need related repays invite : P → Prop) (guest : P)
    (lack : need guest) (stranger : ¬ related guest) (poor : ¬ repays guest)
    (mercy : ∀ x, need x → invite x) :
    (invite guest ∧ ¬ related guest ∧ ¬ repays guest) ∧
      ¬ (∀ x, invite x → related x ∨ repays x) :=
  ⟨⟨mercy _ lack, stranger, poor⟩, fun rule => (rule guest (mercy _ lack)).elim stranger poor⟩

/-- I-II.69.3 s.c. 2 and ad 6. The four reversals concern wealth, bodily satisfaction, joy and favor. The presence of disciples among the crowd does not prevent testing these assumptions about happiness. -/
theorem lukes_four_blessings_can_displace_four_temporal_tests_even_in_a_mixed_audience
    {P : Type} (present addressed disciple : P → Prop) (learner other : P)
    (direct : addressed learner ∧ disciple learner) (hears : ∀ p, addressed p → present p)
    (also : present other ∧ ¬ disciple other)
    (required : Fin 4 → Prop) (reversals : ∀ i, ¬ required i) :
    (∃ x, present x ∧ disciple x) ∧ (∃ x, present x ∧ ¬ disciple x) ∧
      ¬ (∃ i, required i) := by
  obtain ⟨followers, crowd, _⟩ := TheChildCalledHappyAndTheHearersOnThePlain.luke_can_address_disciples_in_the_presence_of_a_crowd
    present addressed disciple learner other direct hears also
  exact ⟨followers, crowd, fun ⟨i, claim⟩ => reversals i claim⟩

/-- I-II.69.3 co. Aquinas restricts complete renunciation and voluntary mourning by necessity. A case of regulated use where renunciation is unnecessary refutes the unconditional generalization. -/
theorem conditional_renunciation_of_pleasure_does_not_make_every_use_of_pleasure_an_obstacle
    {C : Type} (necessary renounce allowed : C → Prop) (ordinary grave : C)
    (need : necessary grave) (response : ∀ s, necessary s → renounce s)
    (moderated : allowed ordinary ∧ ¬ renounce ordinary) :
    (renounce grave ∧ allowed ordinary) ∧ ordinary ≠ grave ∧ ¬ (∀ s, renounce s) :=
  ⟨⟨response _ need, moderated.1⟩, fun eq => moderated.2 (eq.symm ▸ response _ need), fun all => moderated.2 (all _)⟩

/-- I-II.69.3 co. The text names disdain for wealth or for honors.
On the latter reading humility can ground poverty of spirit in a person who still possesses goods. -/
theorem humility_can_satisfy_the_reading_about_honors_without_an_inference_to_material_destitution
    {P : Type} (humble disdainsHonor poorSpirit ownsGoods : P → Prop) (p : P)
    (humility : humble p) (possessions : ownsGoods p)
    (first : ∀ x, humble x → disdainsHonor x) (reading : ∀ x, disdainsHonor x → poorSpirit x) :
    (poorSpirit p ∧ ownsGoods p) ∧ ¬ (∀ x, poorSpirit x → ¬ ownsGoods x) := by
  have poor := reading p (first p humility)
  exact ⟨⟨poor, possessions⟩, fun rule => rule p poor possessions⟩

end Aquinas.InvitingThePoorAndStandingFirmInTheEighthBeatitude
