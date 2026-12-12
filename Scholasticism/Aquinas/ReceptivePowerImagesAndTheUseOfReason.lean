import Scholasticism.Aquinas.InfusedAndAcquiredKnowledge

namespace Aquinas.ReceptivePowerImagesAndTheUseOfReason

/-- III.11.1, arg. 1. The objection treats the agent intellect as the exhaustive measure of the passive intellect. It then restricts what goes to its perfection to what natural reason can attain. -/
theorem restricting_all_receptive_capacity_to_the_natural_agent_would_exclude_supernatural_infused_objects
    {O : Type}
    (infused receptive natural : O → Prop)
    (perfection : ∀ x, infused x → receptive x)
    (restriction : ∀ x, receptive x → natural x) :
    ∀ x, ¬ natural x → ¬ infused x := fun x n h => n (restriction x (perfection x h))

/-- III.11.1, ad 1. Aquinas confines the objection to the natural activity of the intellect. The other order of reception supplies a counterexample to the unrestricted rule. -/
theorem the_natural_agent_limits_a_natural_order_of_reception_while_leaving_a_revealed_object_open_to_another_agent
    {O F : Type}
    (mystery : O)
    (natural revealed known : O → Prop)
    (impressed : F → Prop)
    (represents : F → O → Prop)
    (gift : revealed mystery)
    (beyond : ¬ natural mystery)
    (forms : ∀ x, natural x ∨ revealed x → ∃ f, impressed f ∧ represents f x)
    (actualizes : ∀ f x, impressed f → represents f x → known x) :
    (known mystery ∧ ¬ natural mystery) ∧ ¬ (∀ x, known x → natural x) := by
  have ranges := Aquinas.InfusedAndAcquiredKnowledge.natural_and_revealed_objects_of_infused_knowledge natural revealed known impressed represents forms actualizes
  have k := ranges.2 mystery gift
  exact ⟨⟨k,beyond⟩,fun all => beyond (all mystery k)⟩

/-- III.11.1, arg. 2. The objection treats an image as indispensable to every object of this intellectual perfection. A separate substance cannot have one in that sense. -/
theorem the_analogy_with_color_excludes_separate_substances_from_infused_knowledge_if_every_object_requires_an_image
    {O : Type}
    (separate : O)
    (imaged known : O → Prop)
    (immaterial : ¬ imaged separate)
    (analogy : ∀ x, known x → imaged x) :
    ¬ known separate := fun h => immaterial (analogy separate h)

/-- III.11.1, ad 2. Christ before the Passion shares bodily conditions of wayfarers and the intellectual condition of the blessed. The reply extends to him the mode by which a blessed soul can know a separate substance. -/
theorem the_wayfaring_and_blessed_conditions_can_coexist_in_christ_without_imposing_every_limit_of_ordinary_wayfarers
    {S O : Type}
    (christ : S)
    (angel : O)
    (wayfarer blessed : S → Prop)
    (separate : O → Prop)
    (knows : S → O → Prop)
    (twoStates : wayfarer christ ∧ blessed christ)
    (immaterial : separate angel)
    (mode : ∀ s x, blessed s → separate x → knows s x) :
    (wayfarer christ ∧ knows christ angel) ∧ ¬ (∀ s, wayfarer s → ¬ knows s angel) := by
  have h := mode christ angel twoStates.2 immaterial
  exact ⟨⟨twoStates.1,h⟩,fun all => all christ twoStates.1 h⟩

/-- III.11.1, arg. 3. The objection drops the distinction between speculative and practical perfection. Its inference depends on the unrestricted exclusion of particulars from perfection. -/
theorem excluding_particulars_from_intellectual_perfection_would_exclude_them_from_a_knowledge_having_only_that_end
    {O : Type}
    (singular perfective infused : O → Prop)
    (exclusion : ∀ x, singular x → ¬ perfective x)
    (endOfGift : ∀ x, infused x → perfective x) :
    ∀ x, singular x → ¬ infused x := fun x s h => exclusion x s (endOfGift x h)

/-- III.11.1, s. c.. The specific contribution of the interpretation is to assign divine things to wisdom, immaterial things to understanding, conclusions to science and practicable matters to counsel. Exhaustiveness is separately required. -/
theorem the_four_gifts_named_from_isaiah_cover_the_contemplative_and_practical_orders_on_their_assigned_ranges
    {O : Type}
    (divine immaterial conclusion practicable known : O → Prop)
    (ranges : ∀ x, divine x ∨ immaterial x ∨ conclusion x ∨ practicable x)
    (wisdom : ∀ x, divine x → known x)
    (understanding : ∀ x, immaterial x → known x)
    (science : ∀ x, conclusion x → known x)
    (counsel : ∀ x, practicable x → known x) :
    ∀ x, known x := by
  intro x
  rcases ranges x with h | h | h | h
  · exact wisdom x h
  · exact understanding x h
  · exact science x h
  · exact counsel x h

/-- III.11.2, arg. 1. The objector moves from every visual act needing color to every act of intellect needing an image. The force of the comparison depends on preservation of necessity across faculties. -/
theorem the_transfer_from_visual_attention_to_color_requires_the_same_necessity_for_intellectual_attention_to_images
    (visualColorRequired imageRequired canKnowWithoutImage : Prop)
    (sight : visualColorRequired)
    (analogy : visualColorRequired → imageRequired)
    (need : imageRequired → ¬ canKnowWithoutImage) :
    ¬ canKnowWithoutImage := need (analogy sight)

/-- III.11.2, ad 1. Aquinas distinguishes the proper end from the means in the present state. A form reaches intellect by one route in wayfaring life and can be differently available to a blessed knower. -/
theorem the_intelligible_form_remains_necessary_across_modes_although_one_mode_can_supply_it_without_a_phantasm
    {A : Type}
    (blessedAct : A)
    (understands hasForm usesImage : A → Prop)
    (act : understands blessedAct)
    (endOfPower : ∀ a, understands a → hasForm a)
    (otherMode : ¬ usesImage blessedAct) :
    (hasForm blessedAct ∧ ¬ usesImage blessedAct) ∧ ¬ (∀ a, understands a → usesImage a) := ⟨⟨endOfPower blessedAct act,otherMode⟩,fun all => otherMode (all blessedAct act)⟩

/-- III.11.2, arg. 2. The objection moves from the likeness of men, read as conspecificity, to the dependence on images experienced by us now. -/
theorem philippians_supports_a_common_human_nature_while_the_objections_inference_requires_a_common_present_condition
    {P N : Type}
    (christ disciple : P)
    (nature : P → N)
    (needsImages : P → Prop)
    (likeness : nature christ = nature disciple)
    (present : needsImages disciple)
    (uniform : ∀ a b, nature a = nature b → needsImages b → needsImages a) :
    needsImages christ := uniform christ disciple likeness present

/-- III.11.2, ad 2. Aquinas contrasts Christ’s actual state with the state that others now possess in hope. Sharing a nature does not equate actual enjoyment at every stage. -/
theorem a_blessed_state_already_present_in_one_human_subject_can_still_be_hoped_for_by_another_of_the_same_nature
    {P N : Type}
    (christ disciple : P)
    (nature : P → N)
    (enjoys hopes : P → Prop)
    (same : nature christ = nature disciple)
    (blessed : enjoys christ)
    (hope : hopes disciple ∧ ¬ enjoys disciple) :
    (nature christ = nature disciple ∧ hopes disciple) ∧ ¬ (∀ p q, nature p = nature q → enjoys p → enjoys q) := ⟨⟨same,hope.1⟩,fun all => hope.2 (all christ disciple same blessed)⟩

/-- III.11.2, arg. 3. The objection gives intellect as the end of the senses. Inferring that independent cognition makes them useless requires an exclusive account of their usefulness. -/
theorem the_claim_that_sensation_would_be_idle_requires_every_use_of_sense_to_be_indispensable_for_intellection
    (withoutImages sensesUseful necessaryToIntellect : Prop)
    (fit : sensesUseful)
    (exclusive : sensesUseful → necessaryToIntellect)
    (incompatible : necessaryToIntellect → ¬ withoutImages) :
    ¬ withoutImages := incompatible (exclusive fit)

/-- III.11.2, s. c.. Aquinas has argued that the blessed soul can know separate substances. An object outside what images can convey furnishes the counterexample. -/
theorem a_known_separate_substance_supplies_a_witness_against_universal_dependence_on_images
    {O : Type}
    (angel : O)
    (known accessibleByImage : O → Prop)
    (cognition : known angel)
    (separate : ¬ accessibleByImage angel) :
    (∃ x, known x ∧ ¬ accessibleByImage x) ∧ ¬ (∀ x, known x → accessibleByImage x) := ⟨⟨angel,cognition,separate⟩,fun all => separate (all angel cognition)⟩

/-- III.11.3, arg. 1. The objector understands Damascene’s denial of counsel and choice to remove comparison itself. The missing premise concerns how far that denial extends. -/
theorem removing_deliberation_and_choice_excludes_all_reasoning_only_if_every_inference_has_that_deliberative_mode
    {A : Type}
    (compares deliberates chooses : A → Prop)
    (denial : ∀ a, ¬ deliberates a ∧ ¬ chooses a)
    (exhaustive : ∀ a, compares a → deliberates a ∨ chooses a) :
    ∀ a, ¬ compares a := fun a h => (exhaustive a h).elim (denial a).1 (denial a).2

/-- III.11.3, ad 1. The reply limits Damascene’s denial to deliberation involving doubt. Deliberate use of an inference with a settled conclusion can remain. -/
theorem the_exclusion_of_doubtful_deliberation_leaves_the_use_of_a_settled_reason
    {A : Type}
    (inference : A)
    (usesReason uncertain deliberatesInDoubt : A → Prop)
    (useOfReason : usesReason inference)
    (settled : ¬ uncertain inference)
    (doubt : ∀ a, deliberatesInDoubt a → uncertain a) :
    (usesReason inference ∧ ¬ deliberatesInDoubt inference) ∧ ¬ (∀ a, usesReason a → deliberatesInDoubt a) := by
  have h := fun d => settled (doubt inference d)
  exact ⟨⟨useOfReason,h⟩,fun all => h (all inference useOfReason)⟩

/-- III.11.3, arg. 2. The objection takes all reasoning to be a search for an unknown object. Infused knowledge removes the need to search for its given contents. -/
theorem all_objects_being_known_excludes_every_discourse_only_if_each_discourse_acquires_previously_unknown_knowledge
    {O A : Type}
    (known : O → Prop)
    (reasons : A → Prop)
    (fullness : ∀ x, known x)
    (search : ∀ a, reasons a → ∃ x, ¬ known x) :
    ∀ a, ¬ reasons a := fun a h => (search a h).elim fun x novel => novel (fullness x)

/-- III.11.3, arg. 3. Matthew supplies resemblance to angels and Dionysius supplies angelic nondiscursive thought. Extending the relevant likeness to a natural intellectual operation is the contested step. -/
theorem conformity_to_angels_transfers_the_absence_of_discourse_only_if_it_extends_to_the_natural_mode_of_thought
    {P : Type}
    (christ angel : P)
    (conforms : P → P → Prop)
    (usesDiscourse : P → Prop)
    (matthew : conforms christ angel)
    (dionysius : ¬ usesDiscourse angel)
    (unrestricted : ∀ p q, conforms p q → usesDiscourse p → usesDiscourse q) :
    ¬ usesDiscourse christ := fun h => dionysius (unrestricted christ angel matthew h)

/-- III.11.3, ad 3. The blessed soul resembles the angel in gifts of grace while retaining its rational nature. The form of reasoning can therefore distinguish their operations. -/
theorem conformity_in_the_gift_of_glory_can_coexist_with_different_natural_modes_of_intellectual_operation
    {P G : Type}
    (soul angel : P)
    (gift : P → G)
    (humanReason angelicIntuition usesDiscourse : P → Prop)
    (glory : gift soul = gift angel)
    (nature : humanReason soul ∧ angelicIntuition angel)
    (useOfReason : ∀ p, humanReason p → usesDiscourse p)
    (intuition : ∀ p, angelicIntuition p → ¬ usesDiscourse p) :
    (gift soul = gift angel ∧ usesDiscourse soul) ∧ ¬ usesDiscourse angel := ⟨⟨glory,useOfReason soul nature.1⟩,intuition angel nature.2⟩

/-- III.11.3, s. c.. The counterauthority rests on a prior claim about the assumed nature. Rationality supplies the capacity for deriving one thing from another in the exercise of knowledge. -/
theorem assuming_an_integral_rational_soul_supplies_a_power_for_its_proper_comparative_operation
    {P A : Type}
    (christ : P)
    (rational : P → Prop)
    (capable : P → A → Prop)
    (compares : A → Prop)
    (soul : rational christ)
    (proper : ∀ p, rational p → ∃ a, capable p a ∧ compares a) :
    ¬ (∀ a, capable christ a → ¬ compares a) := fun denied => (proper christ soul).elim fun a h => denied a h.1 h.2

end Aquinas.ReceptivePowerImagesAndTheUseOfReason
