import Scholasticism.Aquinas.MoralSorrowEffects
import Scholasticism.Aquinas.MoralDelightEffects
import Scholasticism.Aquinas.TheWoundOfTheHeart

namespace Aquinas.TheToothacheAndTheStudyOfScripture

/-- The faculty remains. When pain occupies the attention needed by
a new inquiry, the person cannot perform that act at that time.
Aquinas allows a greater intensity to interrupt recollection too. -/
theorem a_toothache_can_interrupt_new_learning_before_it_prevents_all_recollection
    {T : Type} (toothache worse : T) (occupied attends learns recalls : T → Prop)
    (reported : occupied toothache ∧ recalls toothache) (severe : occupied worse)
    (diversion : ∀ t, occupied t → ¬ attends t) (study : ∀ t, learns t → attends t)
    (overwhelmsRecall : ¬ recalls worse) :
    (recalls toothache ∧ ¬ learns toothache) ∧ (¬ learns worse ∧ ¬ recalls worse) := by
  have first := MoralSorrowEffects.pain_can_prevent_learning_through_attention
    occupied attends learns toothache reported.1 diversion study
  have later := MoralSorrowEffects.pain_can_prevent_learning_through_attention
    occupied attends learns worse severe diversion study
  exact ⟨⟨reported.2,first⟩,⟨later,overwhelmsRecall⟩⟩

/-- A finite allocation is a model for the common subject of attention.
Even individually possible tasks can require more together than the
undivided subject has available. No measurement of attention is assumed. -/
theorem individually_possible_demands_can_exceed_the_attention_available_together :
    ∃ available pain inquiry recall : Nat,
      pain ≤ available ∧ inquiry ≤ available ∧ pain + recall ≤ available ∧ available < pain + inquiry := by
  exact ⟨10,7,5,2,by decide⟩

/-- The gloss on Isaiah reads tribulation as capable of checking a
wandering mind, especially when the instruction promises relief.
The helpful route involves a distraction removed and a particular good
hoped for. Its occurrence under moderate affliction has no universal converse. -/
theorem instruction_about_a_hoped_for_remedy_can_be_received_in_moderate_affliction
    {T : Type} (moderate crushing : T) (afflicted wanders hopes receptive : T → Prop)
    (chastened : afflicted moderate ∧ ¬ wanders moderate) (remedy : hopes moderate)
    (docile : ∀ t, ¬ wanders t → hopes t → receptive t)
    (failure : afflicted crushing ∧ ¬ receptive crushing) :
    (afflicted moderate ∧ receptive moderate) ∧ ¬ (∀ t, afflicted t → receptive t) := by
  exact ⟨⟨chastened.1,docile moderate chastened.2 remedy⟩,fun all => failure.2 (all crushing failure.1)⟩

/-- Weaning from a distracting pleasure may release attention. Pain
can also claim that attention itself. Removing the competitor alone
does not guarantee attention to the lesson. -/
theorem ending_a_competing_pleasure_can_assist_study_only_if_attention_is_available
    {T : Type} (calmer acute : T) (stopsExcess diverted attends : T → Prop)
    (relieved : stopsExcess calmer ∧ ¬ diverted calmer) (overwhelmed : stopsExcess acute ∧ diverted acute)
    (opening : ∀ t, stopsExcess t → ¬ diverted t → attends t)
    (absorbed : ∀ t, diverted t → ¬ attends t) :
    (attends calmer ∧ ¬ attends acute) ∧ ¬ (∀ t, stopsExcess t → attends t) := by
  have unavailable := absorbed acute overwhelmed.2
  exact ⟨⟨opening calmer relieved.1 relieved.2,unavailable⟩,fun all => unavailable (all acute overwhelmed.1)⟩

/-- Retaining attention through love of knowing changes the outcome
allowed by a given painful occasion. The conclusion is the help supplied
by retained attention, short of guaranteeing that a new truth is learnt. -/
theorem love_of_study_can_keep_attention_from_being_wholly_absorbed_by_pain
    {T : Type} (lesson : T) (painful enjoys attends helped whollyAbsorbed : T → Prop)
    (present : painful lesson) (love : enjoys lesson) (retains : ∀ t, enjoys t → attends t)
    (helps : ∀ t, attends t → helped t) (exclusive : ∀ t, whollyAbsorbed t → ¬ attends t) :
    (painful lesson ∧ helped lesson) ∧ ¬ whollyAbsorbed lesson := by
  have aid := MoralDelightEffects.proper_pleasure_supports_reason_by_attention enjoys attends helped lesson love retains helps
  exact ⟨⟨present,aid⟩,fun all => exclusive lesson all (retains lesson love)⟩

/-- The formal severity of inward grief and the bodily disturbance
relevant to the quiet of contemplation supply two distinct orderings.
The comparative premise about contemplation concerns the second. -/
theorem the_ranking_of_pains_in_the_soul_does_not_determine_which_disturbs_contemplation_more
    {F : Type} (organic proper : F → Prop) (will sense : F) (mind : ¬ organic will)
    (touch : organic sense) (required : ∀ f, proper f → organic f)
    (injures : Prop) (contact : injures) (bodyInner bodyOuter inwardOuter inwardInner : Nat)
    (effect : injures → organic sense → bodyInner < bodyOuter) (depth : inwardOuter < inwardInner)
    (disturbInner disturbOuter : Nat) (quiet : bodyInner < bodyOuter → disturbInner < disturbOuter) :
    (inwardOuter < inwardInner ∧ disturbInner < disturbOuter) ∧
      ¬ (inwardOuter < inwardInner → disturbOuter < disturbInner) := by
  have bodily := TheWoundOfTheHeart.the_bodily_effect_of_contact_does_not_measure_the_inward_gravity_of_every_pain
    organic proper will sense mind touch required injures contact bodyInner bodyOuter inwardOuter inwardInner effect depth
  have ranking := quiet bodily.1.2
  exact ⟨⟨depth,ranking⟩,fun all => Nat.lt_asymm ranking (all depth)⟩

/-- Gregory reports being able to lament and give thanks while unable
to sustain exposition. Intense inward grief can therefore interrupt
one act of understanding without suspending every act of the mind. -/
theorem gregory_can_give_thanks_while_grief_interrupts_his_exposition_of_ezekiel
    {T : Type} (siege : T) (grieves calm expounds givesThanks : T → Prop)
    (report : grieves siege ∧ givesThanks siege) (weariness : ¬ calm siege)
    (mysteries : ∀ t, expounds t → calm t) :
    (grieves siege ∧ ¬ expounds siege ∧ givesThanks siege) ∧
      ¬ (∀ t, grieves t → ¬ givesThanks t) := by
  exact ⟨⟨report.1,fun h => weariness (mysteries siege h),report.2⟩,fun all => all siege report.1 report.2⟩

end Aquinas.TheToothacheAndTheStudyOfScripture
