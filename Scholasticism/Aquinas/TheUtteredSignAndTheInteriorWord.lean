import Scholasticism.Aquinas.UnbegottenAndWithoutPersonalOrigin

namespace Aquinas.Prima

/-- ST I. 34.1, arg. 1 The force of a metaphor. -/
theorem the_objection_from_origen_requires_exclusive_metaphor_to_disqualify_a_personal_title
    (Kind : Type)
    (words : Kind → Prop)
    (figurative literal : Kind → Prop)
    (exclusive : ∀ s, words s → figurative s)
    (disjoint : ∀ s, figurative s → ¬ literal s)
    : ¬ (∃ s, words s ∧ literal s) := fun ⟨s,w,l⟩ => disjoint s (exclusive s w) l

/-- ST I. 34.1, arg. 2 Knowledge accompanied by love. -/
theorem an_essential_reading_of_knowledge_transfers_to_word_only_if_the_product_and_the_act_receive_the_same_classification
    (Kind : Type)
    (act product : Kind)
    (essential personal : Kind → Prop)
    (actOfKnowing : essential act)
    (equation : product = act)
    (division : ∀ s, essential s → ¬ personal s)
    : essential product ∧ ¬ personal product := by
  subst product
  exact ⟨actOfKnowing,division _ actOfKnowing⟩

/-- ST I. 34.1, arg. 3 Anselm’s account of speaking. -/
theorem in_anselms_sense_every_person_speaks_but_the_single_essence_determines_one_content
    (Person Kind : Type)
    (understands speaks : Person → Prop)
    (essence content : Person → Kind)
    (nature : Kind)
    (phrase : Kind → Kind)
    (know : ∀ p, understands p)
    (contemplation : ∀ p, understands p → speaks p)
    (unity : ∀ p, essence p = nature)
    (accounting : ∀ p, content p = phrase (essence p))
    : (∀ p, speaks p) ∧ (∀ p q, content p = content q) := by
  refine ⟨fun p => contemplation p (know p), ?_⟩
  intro p q
  rw [accounting p,accounting q,unity p,unity q]

/-- ST I. 34.1, arg. 4 What the storm does. -/
theorem classifying_the_personal_word_as_the_effect_made_by_the_storm_would_conflict_with_his_uncreatedness
    (Kind : Type)
    (effect : Kind)
    (made personal : Kind → Prop)
    (storm : made effect)
    (uncreated : ∀ p, personal p → ¬ made p)
    : ¬ personal effect := fun p => uncreated _ p storm

/-- ST I. 34.1, s. c. The one whose Word he is. -/
theorem the_correlates_in_augustines_account_distinguish_the_word_from_the_one_whose_word_he_is
    (Person : Type)
    (word father : Person)
    (fromSpeaker : Person → Person → Prop)
    (personal : Person → Prop)
    (scripture : fromSpeaker word father)
    (relation : ∀ x y, fromSpeaker x y → personal x)
    (asymmetry : ∀ x, ¬ fromSpeaker x x)
    : personal word ∧ word ≠ father := ⟨relation _ _ scripture,fun eq => asymmetry _ (eq ▸ scripture)⟩

/-- ST I. 34.1, co. Sound, imagined sound and signification. -/
theorem an_outward_sound_counts_as_a_word_through_its_signification_and_presupposes_an_interior_concept
    (Kind : Type)
    (voiced noise concept imagined : Kind)
    (sound spokenWord : Kind → Prop)
    (signifies drawnFrom : Kind → Kind → Prop)
    (sounds : sound voiced ∧ sound noise)
    (voice : signifies voiced concept ∧ drawnFrom voiced imagined)
    (usage : ∀ x, spokenWord x ↔ sound x ∧ (∃ y, signifies x y))
    (meaningless : ∀ y, ¬ signifies noise y)
    : (spokenWord voiced ∧ drawnFrom voiced imagined) ∧ ¬ spokenWord noise ∧ ¬ (∀ x, sound x → spokenWord x) := by
  have n : ¬ spokenWord noise := by
    intro h
    obtain ⟨y,hy⟩ := ((usage noise).mp h).2
    exact meaningless y hy
  exact ⟨⟨(usage _).mpr ⟨sounds.1,concept,voice.1⟩,voice.2⟩,n,fun all => n (all _ sounds.2)⟩

/-- ST I. 34.1, co. Augustine’s word before any sound. -/
theorem the_concept_prior_to_audible_and_imagined_sound_can_mark_an_origin_in_knowledge_without_a_temporal_voice
    (Person Kind : Type)
    (word : Person)
    (mind : Kind)
    (conceptOf : Person → Kind → Prop)
    (marksOrigin personal sounded imagined : Person → Prop)
    (interior : conceptOf word mind)
    (origin : ∀ x m, conceptOf x m → marksOrigin x)
    (classification : ∀ x, marksOrigin x → personal x)
    (prior : ¬ sounded word ∧ ¬ imagined word)
    : (marksOrigin word ∧ personal word) ∧ ¬ (sounded word ∨ imagined word) := by
  have h := the_word_signifies_a_personal_origin Person Kind word conceptOf mind marksOrigin personal interior origin classification
  exact ⟨h,fun s => s.elim prior.1 prior.2⟩

/-- ST I. 34.1, co. A deed called the king’s word. -/
theorem a_royal_command_and_a_true_announcement_can_each_lend_the_name_word_to_a_deed_for_different_reasons
    (Kind : Type)
    (announcement command event work : Kind)
    (signifies orders : Kind → Kind → Prop)
    (transferred : Kind → Prop)
    (report : signifies announcement event ∧ ¬ orders announcement event)
    (royal : orders command work)
    (rule : ∀ a x, signifies a x ∨ orders a x → transferred x)
    : (transferred event ∧ transferred work) ∧ ¬ (∀ a x, signifies a x → orders a x) := ⟨⟨rule _ _ (Or.inl report.1),rule _ _ (Or.inr royal)⟩,fun h => report.2 (h _ _ report.1)⟩

/-- ST I. 34.1, ad 1 Two routes from manifestation. -/
theorem on_either_branch_of_the_manifestation_account_a_transferred_use_presupposes_a_proper_interior_word
    (Kind : Type)
    (term : Kind)
    (manifestedBy outwardSign signifies : Kind → Kind → Prop)
    (proper : Kind → Prop)
    (branches : (∃ w, manifestedBy term w ∧ proper w) ∨ (∃ s, outwardSign term s))
    (expression : ∀ s, outwardSign term s → (∃ w, signifies s w ∧ proper w))
    : ∃ w, proper w := by
  rcases branches with ⟨w,_,p⟩ | ⟨s,h⟩
  · exact ⟨w,p⟩
  · obtain ⟨w,_,p⟩ := expression s h
    exact ⟨w,p⟩

/-- ST I. 34.1, ad 1 Origen’s own question about the title. -/
theorem origens_objection_to_syllables_preserves_the_sons_subsistence_but_does_not_settle_aquinas_account_of_immanence
    (Kind : Type)
    (son : Kind)
    (subsists manifests syllabic : Kind → Prop)
    (witness : subsists son ∧ manifests son)
    (fleeting : ∀ x, syllabic x → ¬ subsists x)
    : (subsists son ∧ manifests son) ∧ ¬ syllabic son ∧ ¬ (∀ x, manifests x → syllabic x) := by
  have n : ¬ syllabic son := fun p => fleeting _ p witness.1
  exact ⟨witness,n,fun all => n (all _ witness.2)⟩

/-- ST I. 34.1, ad 2 Knowledge and knowledge begotten. -/
theorem knowing_as_an_immanent_act_and_the_concept_formed_in_knowing_have_different_relations_to_origin
    (Kind : Type)
    (act habit product : Kind)
    (originates consideredAbsolutely : Kind → Prop)
    (absolute : consideredAbsolutely act ∧ consideredAbsolutely habit)
    (mode : ∀ x, consideredAbsolutely x → ¬ originates x)
    (conception : originates product)
    : product ≠ act ∧ product ≠ habit := ⟨fun e => mode _ absolute.1 (e ▸ conception),fun e => mode _ absolute.2 (e ▸ conception)⟩

/-- ST I. 34.1, ad 2 Contemplation and inquiry. -/
theorem perfect_knowledge_excludes_the_change_from_unformed_to_formed_thought_attributed_to_inquiry
    (Kind : Type)
    (before after : Kind)
    (attained contemplates : Kind → Prop)
    (stable : ∀ t, attained t)
    (vision : ∀ t, attained t → contemplates t)
    : contemplates after ∧ ¬ (¬ attained before ∧ attained after) := ⟨vision _ (stable _), fun h => h.1 (stable _)⟩

/-- ST I. 34.1, ad 3 Who speaks and who is spoken. -/
theorem a_word_may_express_each_divine_person_while_only_one_person_produces_it
    (Person : Type)
    (father son spirit : Person)
    (speaks expressed known : Person → Prop)
    (source : ∀ p, speaks p ↔ p = father)
    (persons : son ≠ father ∧ spirit ≠ father)
    (knowledge : ∀ p, known p)
    (expression : ∀ p, known p → expressed p)
    : (speaks father ∧ expressed father) ∧ (expressed son ∧ ¬ speaks son) ∧ (expressed spirit ∧ ¬ speaks spirit) := ⟨⟨(source _).mpr rfl,expression _ (knowledge _)⟩,⟨expression _ (knowledge _),fun s => persons.1 ((source _).mp s)⟩,expression _ (knowledge _),fun s => persons.2 ((source _).mp s)⟩

/-- ST I. 34.1, ad 4 Execution of a command. -/
theorem the_wind_can_execute_a_command_without_producing_the_personal_word
    (Kind : Type)
    (wind effect word : Kind)
    (makes : Kind → Kind → Prop)
    (ordained : Kind → Prop)
    (execution : makes wind effect ∧ ordained effect)
    (uncreated : ∀ a, ¬ makes a word)
    : (ordained effect ∧ effect ≠ word) ∧ ¬ makes wind word := ⟨⟨execution.2,fun e => uncreated _ (e ▸ execution.1)⟩,uncreated _⟩

/-- ST I. 34.1, ad 2 The compound expression wisdom begotten. -/
theorem begotten_wisdom_and_word_can_have_one_personal_referent_while_wisdom_is_common_to_father_and_son
    (Person Kind : Type)
    (father son : Person)
    (bornWisdom word : Kind)
    (refers : Kind → Person)
    (nature : Person → Kind)
    (wise : Kind → Prop)
    (begotten : Person → Prop)
    (first : refers bornWisdom = son)
    (second : refers word = son)
    (birth : begotten son)
    (common : nature son = nature father)
    (wisdom : wise (nature son))
    (ungenerated : ¬ begotten father)
    : refers bornWisdom = refers word ∧ begotten (refers bornWisdom) ∧ wise (nature father) ∧ ¬ (∀ x, wise (nature x) → begotten x) := Lombard.born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential father son bornWisdom word refers nature wise begotten first second birth common wisdom ungenerated

end Aquinas.Prima
