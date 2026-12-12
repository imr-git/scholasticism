import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.ADeedDescribedAndADeedChosen

/-- I–II.18.8 arg. 2, co., ad 2. The description can denote an object with natural goodness. It supplies neither due conformity nor disorder relative to reason. Alms to the needy and taking another’s goods have a different relation to reason. -/
theorem lifting_a_straw_can_have_natural_goodness_while_its_object_leaves_moral_rank_open {Kind : Type}
    (straw alms taking : Kind)
    (naturalGood includesDue includesDisorder goodKind evilKind : Kind → Prop)
    (physical : naturalGood straw)
    (openDescription : ¬ includesDue straw ∧ ¬ includesDisorder straw)
    (specificGood : ∀ k, goodKind k → includesDue k)
    (specificBad : ∀ k, evilKind k → includesDisorder k)
    (positive : includesDue alms)
    (opposition : includesDisorder taking) :
    (naturalGood straw ∧ ¬ goodKind straw ∧ ¬ evilKind straw) ∧ (straw ≠ alms ∧ straw ≠ taking) := by
  obtain ⟨notGood,notBad⟩ := Aquinas.MoralGoodness.neutral_in_species includesDue includesDisorder goodKind evilKind straw openDescription specificGood specificBad
  exact ⟨⟨physical,notGood,notBad⟩,⟨fun h => openDescription.1 (h.symm ▸ positive),fun h => openDescription.2 (h.symm ▸ opposition)⟩⟩

/-- I–II.18.8 arg. 1 and ad 1. A three-level example exhibits partial deprivation between intact and wholly lost health. It does not supply a third alternative between sight and total blindness in a subject apt for sight. -/
theorem incomplete_health_can_retain_something_where_total_loss_retains_nothing :
    ∃ remaining full : Nat, 0 < remaining ∧ remaining < full ∧
      ¬ (remaining = 0 ∨ remaining = full) :=
  ⟨1,2,by decide⟩

/-- I–II.18.8 s.c., arg. 3 and ad 3. Augustine cautions against condemning an ambiguous act when its intention is hidden. Two instances with one outward description and opposite intentions refute an inference to a shared inward motive. -/
theorem the_visible_kind_of_food_does_not_settle_the_eaters_intention {Act Kind : Type}
    (temperate indulgent : Act)
    (outward : Act → Kind)
    (upright : Act → Prop)
    (same : outward temperate = outward indulgent)
    (temperance : upright temperate)
    (contrary : ¬ upright indulgent) :
    ¬ (∀ x y, outward x = outward y → (upright x ↔ upright y)) := by
  exact fun group => contrary ((group _ _ same).mp temperance)

/-- I–II.18.9 arg. 1, co. and ad 1. The neutral specific description permits instances. Neutrality of the description means that it does not specify the verdict, not that it enforces a neutral verdict on each instance. Intended ends and other circumstances give a particular case its verdict. -/
theorem a_deliberate_instance_of_an_open_kind_acquires_a_determination_in_its_actual_circumstances {Act : Type}
    (a : Act)
    (deliberate openKind dueEnd dueCirc good evil : Act → Prop)
    (chosen : deliberate a)
    (neutral : openKind a)
    (ordered : ∀ x, openKind x → dueCirc x → dueEnd x → good x)
    (defect : ∀ x, deliberate x → ¬ dueCirc x → evil x)
    (misdirection : ∀ x, deliberate x → ¬ dueEnd x → evil x) :
    (good a ∨ evil a) ∧ ¬ (∀ x, openKind x → ¬ good x ∧ ¬ evil x) := by
  have verdict := Aquinas.MoralGoodness.individual_deliberate_act_is_not_neutral deliberate openKind dueEnd dueCirc good evil a chosen neutral ordered defect misdirection
  exact ⟨verdict,fun rule => verdict.elim (rule a neutral).1 (rule a neutral).2⟩

/-- I–II.18.9 co. Aquinas expressly considers the movement of a hand or foot or rubbing the beard from imagination without deliberation. The dichotomy about deliberate acts is compatible with that broader field of human movement. -/
theorem an_unconsidered_movement_can_fall_outside_the_domain_of_deliberate_moral_acts {Movement : Type}
    (movement : Movement)
    (isHumanMotion deliberated moralAct : Movement → Prop)
    (occurred : isHumanMotion movement)
    (unconsidered : ¬ deliberated movement)
    (condition : ∀ x, moralAct x → deliberated x) :
    isHumanMotion movement ∧ ¬ moralAct movement ∧ ¬ (∀ x, isHumanMotion x → moralAct x) := by
  have no : ¬ moralAct movement := fun h => unconsidered (condition _ h)
  exact ⟨occurred,no,fun all => no (all _ occurred)⟩

/-- I–II.18.9 arg. 2 and ad 2. In Aquinas’s reading of Aristotle, the prodigal considered here harms himself and is not called bad in the narrow sense of injuring others. Right reason supplies a broader test for an act. -/
theorem a_fault_can_be_against_reason_while_the_agent_harms_only_himself {Deed : Type}
    (prodigal : Deed)
    (harmsNeighbor harmsSelf contraryToReason morallyBad : Deed → Prop)
    (selfHarm : harmsSelf prodigal)
    (noOther : ¬ harmsNeighbor prodigal)
    (disorder : contraryToReason prodigal)
    (standard : ∀ a, contraryToReason a → morallyBad a) :
    harmsSelf prodigal ∧ morallyBad prodigal ∧ ¬ (∀ a, morallyBad a → harmsNeighbor a) := by
  have fault := standard _ disorder
  exact ⟨selfHarm,fault,fun rule => noOther (rule _ fault)⟩

/-- I–II.18.9 arg. 3 and ad 3. Given the agent’s due ordering of bodily life to virtue, a deliberate act properly ordered to bodily support or rest shares that remoter end. -/
theorem a_deliberate_choice_of_rest_can_be_ordered_to_virtue_through_the_bodys_end {Goal : Type}
    (rest bodilyLife virtue : Goal)
    (orderedToward : Goal → Goal → Prop)
    (restores : orderedToward rest bodilyLife)
    (higher : orderedToward bodilyLife virtue)
    (subordination : ∀ x y z, orderedToward x y → orderedToward y z → orderedToward x z) :
    orderedToward rest virtue := by
  exact subordination _ _ _ restores higher

/-- I–II.18.9 s.c. Gregory’s account of idle speech and Matthew 12 on its accounting distinguish speech with a just or pious use from speech lacking it. The good branch of the argument is a theological premise about speech assessed in the relevant respect. -/
theorem the_argument_from_idle_speech_divides_utterances_by_the_purpose_served {Word : Type}
    (words : Word)
    (justNeed piousUse goodInPurpose idle accountable : Word → Prop)
    (gregory : ∀ w, ¬ (justNeed w ∨ piousUse w) → idle w)
    (matthew : ∀ w, idle w → accountable w)
    (dueUse : ∀ w, justNeed w ∨ piousUse w → goodInPurpose w) :
    goodInPurpose words ∨ (idle words ∧ accountable words) := by
  by_cases h : justNeed words ∨ piousUse words
  · exact Or.inl (dueUse words h)
  · have i := gregory words h
    exact Or.inr ⟨i,matthew words i⟩

/-- I–II.18.9 s.c. and co. A two-element countermodel permits every utterance to have a verdict while a different deliberate act has none. The body supplies an independent general reason from the ordering of an act to its due end. -/
theorem a_rule_for_idle_words_needs_an_additional_premise_to_govern_other_deliberate_actions :
    ∃ (speech deliberate assessed : Bool → Prop), (∀ w, speech w → assessed w) ∧ (∃ w, speech w) ∧ (∃ a, deliberate a ∧ ¬ assessed a) := by
  refine ⟨(· = true), fun _ => True, (· = true), fun _ h => h, ⟨true, rfl⟩, false, trivial, ?_⟩
  decide

end Aquinas.ADeedDescribedAndADeedChosen
