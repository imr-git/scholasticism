import Scholasticism.Lombard.MissionsAndGuardiansArguments
import Scholasticism.Aquinas.TheTeachersDemonstrationAndTheLearnersOwnAct

namespace Aquinas.Prima

/-- ST I. 117.2, arg. 1 What becomes known through the church?. -/
theorem the_argument_from_ephesians_to_humans_illuminating_angels_requires_identifying_the_church_and_the_mode_of_disclosure
    (Agent Event : Type)
    (preacher angel : Agent)
    (conversion : Event)
    (helps sees : Agent → Event → Prop)
    (illuminates : Agent → Agent → Prop)
    (preaching : helps preacher conversion)
    (disclosure : sees angel conversion)
    (rank : ¬ illuminates preacher angel)
    : (∃ e, helps preacher e ∧ sees angel e) ∧ ¬ (∀ x y e, helps x e → sees y e → illuminates x y) := by
  exact ⟨⟨conversion,preaching,disclosure⟩,fun all => rank (all _ _ _ preaching disclosure)⟩

/-- ST I. 117.2, arg. 2 The apostolic claim in Hebrews. -/
theorem hearing_the_son_immediately_through_his_human_voice_is_distinct_from_being_illuminated_as_a_higher_angel
    (Mode : Type)
    (speech intellectual : Mode)
    (receives authorizes : Mode → Prop)
    (word : receives speech)
    (distinction : ¬ authorizes speech)
    (angel : authorizes intellectual)
    : (receives speech ∧ speech ≠ intellectual) ∧ ¬ (∀ m, receives m → authorizes m) := by
  exact ⟨⟨word,fun eq => distinction (eq ▸ angel)⟩,fun all => distinction (all _ word)⟩

/-- ST I. 117.2, arg. 3 The promised ranks. -/
theorem a_future_place_among_higher_orders_and_a_present_capacity_to_teach_in_that_order_are_independent
    (Agent : Type)
    (human angel : Agent)
    (present promised : Agent → Nat)
    (path : present human < present angel)
    (glory : promised angel < promised human)
    : (present human < present angel ∧ promised angel < promised human) ∧ ¬ (∀ x y, promised y < promised x → present y < present x) := by
  exact ⟨⟨path,glory⟩,fun all => (Nat.not_lt_of_ge (Nat.le_of_lt path)) (all _ _ glory)⟩

/-- ST I. 117.2, s. c. The Dionysian communication of light. -/
theorem the_dionysian_order_of_illumination_excludes_its_reverse_when_it_implies_a_strict_order_of_teachers
    (Agent : Type)
    (angel human : Agent)
    (above illum : Agent → Agent → Prop)
    (down : above angel human)
    (order : ∀ x y, above x y → ¬ above y x)
    (instruction : ∀ x y, illum x y → above x y)
    : ¬ illum human angel ∧ ¬ (∀ x y, above x y → illum y x) := by
  have n : ¬ illum human angel := fun h => order _ _ down (instruction _ _ h)
  exact ⟨n,fun rev => n (rev _ _ down)⟩

/-- ST I. 117.2, co. John the Baptist, human speech and angelic instruction. -/
theorem disclosing_a_hidden_human_thought_to_an_angel_need_not_confer_the_light_by_which_an_angel_knows_divine_things
    (Agent : Type)
    (human angel : Agent)
    (speaks illum higher : Agent → Agent → Prop)
    (privateThought revealed : Agent → Prop)
    (voluntary : speaks human angel)
    (below : ¬ higher human angel)
    (order : ∀ x y, illum x y → higher x y)
    (thought : privateThought human)
    (opens : ∀ x y, privateThought x → speaks x y → revealed x)
    : (speaks human angel ∧ ¬ illum human angel ∧ revealed human) ∧ ¬ (∀ x y, speaks x y → illum x y) := by
  have h := a_human_can_disclose_a_concept_to_an_angel_without_illuminating_it Agent human angel speaks illum higher voluntary below order
  exact ⟨⟨h.1,h.2,opens _ _ thought h.1⟩,fun all => h.2 (all _ _ h.1)⟩

/-- ST I. 117.2, ad 1 The church in heaven and the mystery taking effect. -/
theorem the_heavenly_churchs_prior_knowledge_and_the_manifestation_of_the_gentiles_conversion_supply_distinct_readings_of_ephesians
    (Time Object : Type)
    (earlier later : Time)
    (plan event : Object)
    (known : Time → Object → Prop)
    (prior : known earlier plan)
    (hidden : ¬ known earlier event)
    (fulfilment : known later event)
    : (known earlier plan ∧ known later event ∧ plan ≠ event ∧ earlier ≠ later) ∧ ¬ (∀ x, known later x → known earlier x) := by
  exact ⟨⟨prior,fulfilment,fun eq => hidden (eq ▸ prior),fun eq => hidden (eq ▸ fulfilment)⟩,fun all => hidden (all _ fulfilment)⟩

/-- ST I. 117.2, ad 1 Jerome, Augustine and Lombard on advance disclosure. -/
theorem seeing_the_fulfilment_in_common_does_not_make_every_angel_equally_uninformed_before_the_apostolic_proclamation
    (Angel : Type)
    (herald lower : Angel)
    (informed completeBefore completeAfter : Angel → Prop)
    (heard : informed herald)
    (incomplete : ¬ completeBefore herald)
    (laterLearner : ¬ informed lower)
    (requiresNotice : ∀ a, completeBefore a → informed a)
    (manifest : ∀ a, completeAfter a)
    : (∃ a, informed a ∧ ¬ completeBefore a ∧ completeAfter a) ∧ (∃ a, ¬ informed a ∧ ¬ completeBefore a ∧ completeAfter a) ∧ ¬ (∀ a, completeAfter a → ¬ informed a) := by
  have h := Lombard.the_heralds_partial_advance_disclosure_and_the_other_angels_later_discovery_can_both_end_in_full_knowledge_of_the_event herald lower informed completeBefore completeAfter heard incomplete laterLearner requiresNotice manifest
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- ST I. 117.2, ad 2 In what sense the Word spoke immediately. -/
theorem one_speaker_can_instruct_by_an_audible_human_act_without_that_act_being_an_unmediated_divine_illumination
    (Speaker Act : Type)
    (word : Speaker)
    (address : Act)
    (byWhom : Act → Speaker)
    (audible immediateAsDivine : Act → Prop)
    (person : byWhom address = word)
    (utterance : audible address ∧ ¬ immediateAsDivine address)
    : (byWhom address = word ∧ audible address) ∧ ¬ (∀ a, byWhom a = word → immediateAsDivine a) := by
  exact ⟨⟨person,utterance.1⟩,fun all => utterance.2 (all _ person)⟩

/-- ST I. 117.2, ad 3 The comparison with a seed. -/
theorem a_seed_can_exceed_a_small_tree_in_the_height_it_can_reach_while_being_shorter_now
    (Living : Type)
    (seed smallTree : Living)
    (now attainable : Living → Nat)
    (present : now seed < now smallTree)
    (capacity : attainable smallTree < attainable seed)
    : seed ≠ smallTree ∧ ¬ (∀ x y, attainable y < attainable x → now y < now x) := by
  exact ⟨fun eq => (Nat.ne_of_lt present) (congrArg now eq),fun all => (Nat.not_lt_of_ge (Nat.le_of_lt present)) (all _ _ capacity)⟩

end Aquinas.Prima
