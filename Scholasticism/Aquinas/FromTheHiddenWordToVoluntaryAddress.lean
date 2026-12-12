import Scholasticism.Aquinas.WhatAHeavenlyTeacherSharesAndWhatItsPupilReceives

namespace Aquinas.Prima

/-- ST I. 107.1, arg. 1 The glass of the heavenly city. -/
theorem the_visibility_of_the_resurrected_persons_glory_leaves_a_separate_condition_for_recognizing_a_freely_concealed_thought
    (Person Kind : Type)
    (first second : Person)
    (glory secret : Person → Kind)
    (same : glory first = glory second)
    (choice : secret first ≠ secret second)
    : first ≠ second ∧ ¬ (∃ decode : Kind → Kind, decode (glory first) = secret first ∧ decode (glory second) = secret second) := by
  have distinction : first ≠ second := fun e => choice (congrArg secret e)
  exact ⟨distinction,removal_of_bodily_opacity_can_disclose_glory_while_a_voluntarily_hidden_thought_remains_unmanifested Person Kind first second glory secret same choice⟩

/-- ST I. 107.1, arg. 2 Who is addressed, and by what means?. -/
theorem an_address_to_another_need_not_use_a_bodily_member_if_the_division_by_recipient_and_the_division_by_medium_are_independent
    (Act : Type)
    (reflection disclosure : Act)
    (toOther bodily : Act → Prop)
    (privateWord : ¬ toOther reflection)
    (addressed : toOther disclosure)
    (intellectual : ¬ bodily disclosure)
    : reflection ≠ disclosure ∧ (∃ a, toOther a ∧ ¬ bodily a) ∧ ¬ (∀ a, toOther a → bodily a) := by
  exact ⟨fun e => privateWord (e ▸ addressed),⟨disclosure,addressed,intellectual⟩,fun all => intellectual (all _ addressed)⟩

/-- ST I. 107.1, arg. 3 Does attention require a bodily cue?. -/
theorem the_need_to_engage_attention_excludes_angelic_speech_only_if_every_effective_prompt_is_sensible
    (Cue : Type)
    (sensed effective intellectual : Cue → Prop)
    (only : ∀ c, effective c → sensed c)
    (separateness : ∀ c, intellectual c → ¬ sensed c)
    : (∀ c, intellectual c → ¬ effective c) ∧ ¬ (∃ c, intellectual c ∧ effective c) := by
  have h := fun c i e => separateness c i (only c e)
  exact ⟨h,fun w => w.elim (fun c x => h c x.1 x.2)⟩

/-- ST I. 107.1, s. c. The antecedent of 1 Corinthians 13:1. -/
theorem pauls_conditional_about_angelic_tongues_does_not_assign_that_gift_to_the_speaker_or_make_it_sufficient_for_charity
    (Speaker : Type)
    (paul gifted : Speaker)
    (charity sounding : Speaker → Prop)
    (distinct : paul ≠ gifted)
    (paulsCase : charity paul)
    (want : ¬ charity gifted)
    (consequence : sounding gifted)
    : (∃ tongues : Speaker → Prop, tongues paul ∧ tongues gifted ∧ (∀ p, tongues p → ¬ charity p → sounding p)) ∧ (∃ tongues : Speaker → Prop, ¬ tongues paul ∧ tongues gifted ∧ (∀ p, tongues p → ¬ charity p → sounding p)) := by
  constructor
  · refine ⟨fun p => p = paul ∨ p = gifted,Or.inl rfl,Or.inr rfl,?_⟩
    intro p hp absent
    rcases hp with rfl | rfl
    · exact (absent paulsCase).elim
    · exact consequence
  · refine ⟨fun p => p = gifted,distinct,rfl,?_⟩
    intro p hp _
    exact hp ▸ consequence

/-- ST I. 107.1, co. Habit, consideration and address. -/
theorem a_habitually_known_truth_can_be_considered_without_yet_being_addressed_to_another_and_then_become_speech_by_a_further_act
    (Angel Concept Time : Type)
    (speaker hearer : Angel)
    (word : Concept)
    (privateTime publicTime : Time)
    (retains considers : Time → Prop)
    (directs reveals utters : Time → Angel → Angel → Concept → Prop)
    (continuity : retains privateTime ∧ considers privateTime ∧ retains publicTime ∧ considers publicTime)
    (earlier : ¬ directs privateTime speaker hearer word)
    (later : directs publicTime speaker hearer word)
    (disclosure : ∀ x y w, directs publicTime x y w → reveals publicTime x y w)
    (speech : ∀ x y w, reveals publicTime x y w → utters publicTime x y w)
    : privateTime ≠ publicTime ∧ utters publicTime speaker hearer word ∧ ¬ (∀ t, retains t ∧ considers t → directs t speaker hearer word) := by
  exact ⟨fun e => earlier (e ▸ later),willing_to_manifest_an_inner_word_constitutes_angelic_speech Angel Concept speaker hearer word (directs publicTime) (reveals publicTime) (utters publicTime) later disclosure speech,fun all => earlier (all _ ⟨continuity.1,continuity.2.1⟩)⟩

/-- ST I. 107.1, co. The intellectual sign in the Sentences commentary. -/
theorem an_intellectual_sign_can_express_a_concept_in_the_earlier_commentary_without_becoming_a_bodily_signal_in_the_summa
    (Sign : Type)
    (intelligible audible manifests : Sign → Prop)
    (token : Sign)
    (signified : intelligible token ∧ manifests token)
    (incorporeal : ¬ audible token)
    : (∃ s, intelligible s ∧ manifests s ∧ ¬ audible s) ∧ ¬ (∀ s, manifests s → audible s) := by
  exact ⟨⟨token,signified.1,signified.2,incorporeal⟩,fun all => incorporeal (all _ signified.2)⟩

/-- ST I. 107.1, ad 1 Two ways for a thought to be hidden. -/
theorem removing_the_wall_of_flesh_does_not_remove_voluntary_secrecy_and_intending_human_disclosure_does_not_replace_a_sensible_sign
    (Case : Type)
    (human willingAngel silentAngel : Case)
    (intends obstructed heard : Case → Prop)
    (humanCase : intends human ∧ obstructed human)
    (angelCase : intends willingAngel ∧ ¬ obstructed willingAngel)
    (silence : ¬ intends silentAngel ∧ ¬ obstructed silentAngel)
    (rule : ∀ c, heard c ↔ intends c ∧ ¬ obstructed c)
    : (¬ heard human ∧ heard willingAngel ∧ ¬ heard silentAngel) ∧ ¬ (∀ c, ¬ obstructed c → heard c) := by
  have no : ¬ heard silentAngel := fun h => silence.1 ((rule _).mp h).1
  exact ⟨⟨fun h => ((rule _).mp h).2 humanCase.2,(rule _).mpr angelCase,no⟩,fun all => no (all _ silence.2)⟩

/-- ST I. 107.1, ad 2 The metaphor of the tongue. -/
theorem calling_the_power_of_disclosure_a_tongue_requires_no_angels_possession_of_a_bodily_tongue
    (Agent : Type)
    (embodied angel : Agent)
    (hasOrgan expresses canAddress : Agent → Prop)
    (human : hasOrgan embodied ∧ expresses embodied)
    (spirit : expresses angel ∧ ¬ hasOrgan angel)
    (designation : ∀ x, expresses x → canAddress x)
    : (canAddress embodied ∧ canAddress angel) ∧ ¬ (∀ x, canAddress x → hasOrgan x) := by
  exact ⟨⟨designation _ human.2,designation _ spirit.1⟩,fun all => spirit.2 (all _ (designation _ spirit.1))⟩

/-- ST I. 107.1, ad 3 An explanation that also covers the unblessed. -/
theorem an_intelligible_prompt_to_attention_can_explain_speech_in_states_where_the_word_is_not_seen
    (State : Type)
    (blessed fallen : State)
    (seesWord receivesCue attentive : State → Prop)
    (vision : seesWord blessed)
    (unblessed : ¬ seesWord fallen)
    (signal : receivesCue fallen)
    (prompts : ∀ s, receivesCue s → attentive s)
    : blessed ≠ fallen ∧ attentive fallen ∧ ¬ (∀ s, attentive s → seesWord s) := by
  have h := prompts _ signal
  exact ⟨fun e => unblessed (e ▸ vision),h,fun all => unblessed (all _ h)⟩

/-- ST I. 107.1, ad 3 Cajetan on what awakens attention. -/
theorem a_direction_of_attention_can_belong_to_the_addressed_concept_itself_without_a_second_special_signal
    (Signal : Type)
    (address : Signal)
    (directed prompts : Signal → Prop)
    (forHearer : directed address)
    (intellectual : ∀ s, directed s → prompts s)
    (unique : ∀ s, prompts s → s = address)
    : prompts address ∧ ¬ (∃ s, prompts s ∧ s ≠ address) ∧ (∀ s, directed s → s = address) := by
  exact ⟨intellectual _ forHearer,fun x => x.elim (fun s h => h.2 (unique _ h.1)),fun s d => unique _ (intellectual _ d)⟩

end Aquinas.Prima
