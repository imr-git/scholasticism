import Scholasticism.Aquinas.MoralSorrow
import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.MoralPassivity
import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Lombard.PassibilityAndFourStatesArguments

namespace Aquinas.WhatTheInjuredPersonPerceives

/-- I-II.35.1 arg. 2, co., ad 2. An unnoticed injury distinguishes
present harm from felt pain. Merely noticing an indifferent occurrence
distinguishes apprehension as such from the appetitive response. -/
theorem an_unnoticed_harm_and_a_noticed_indifferent_event_supply_two_distinct_failures_of_sufficiency
    {P E : Type} (who : P) (injury neutral : E) (pain senses harmful : P → E → Prop)
    (conditions : ∀ p e, pain p e → senses p e ∧ harmful p e)
    (unfelt : harmful who injury ∧ ¬ senses who injury)
    (noticed : senses who neutral ∧ ¬ harmful who neutral) :
    (harmful who injury ∧ ¬ pain who injury) ∧ (senses who neutral ∧ ¬ pain who neutral) := by
  have first := MoralSorrow.pain_requires_apprehended_injury pain senses harmful who injury conditions unfelt.2
  exact ⟨⟨unfelt.1,first⟩,noticed.1,fun h => noticed.2 (conditions who neutral h).2⟩

/-- I-II.35.1 arg. 1, ad 1. Augustine on Psalm 87 and Lombard III.15
locate the occasion of bodily pain without making all distress a bodily wound. -/
theorem the_bodily_cause_of_one_pain_is_compatible_with_distress_before_the_wound
    {T : Type} (before after : T) (bodily distress : T → Prop)
    (anticipation : distress before ∧ ¬ bodily before) (wound : bodily after)
    (bearer : ∀ t, bodily t → distress t) :
    before ≠ after ∧ distress after ∧ ¬ (∀ t, distress t → bodily t) := by
  have result := Lombard.sorrow_before_a_bodily_wound_explains_the_one_way_dependence_of_bodily_pain_on_the_soul
    before after bodily distress anticipation wound bearer
  exact ⟨result.1.2.2,result.1.1,result.2.2⟩

/-- I-II.35.1 arg. 3, ad 3. If the loss of a naturally desired good is
perceived, it can be grieved. An unperceived loss remains possible. The argument does not identify natural inclination with felt pain. -/
theorem felt_loss_in_a_surviving_nature_can_concern_a_good_distinct_from_what_still_remains
    {G : Type} (before after perceived grieved : G → Prop) (harm : Prop)
    (wound : harm) (harmless : (∀ g, before g → after g) → ¬ harm) (survival : ∃ g, after g)
    (resistance : ∀ g, before g → ¬ after g → perceived g → grieved g) :
    ∃ lost remains, (perceived lost → grieved lost) ∧ ¬ after lost ∧ after remains ∧ lost ≠ remains := by
  obtain ⟨lost,remains,had,gone,kept,distinct⟩ :=
    Lombard.corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good
      before after harm wound harmless survival
  exact ⟨lost,remains,resistance lost had gone,gone,kept,distinct⟩

/-- I-II.35.1 co. What presupposes the sufferer's own apprehension is
sensitive or intellectual appetite, not merely natural inclination.
The proper sense of passion applies to the sensitive movement. -/
theorem grasp_of_the_loss_by_the_sufferer_and_the_organic_condition_delimit_the_proper_passion
    {F : Type} (feeling will felt : F) (requiresOwnApprehension intellect sensitive natural organ passion : F → Prop)
    (noticed : requiresOwnApprehension felt) (faculty : ∀ f, requiresOwnApprehension f → intellect f ∨ sensitive f)
    (naturalOrder : ∀ f, natural f → ¬ requiresOwnApprehension f) (sense : sensitive feeling)
    (movement : ∀ f, sensitive f → passion f) (immaterial : ¬ organ will)
    (bodily : organ feeling) (proper : ∀ f, passion f → organ f) :
    ((intellect felt ∨ sensitive felt) ∧ ¬ natural felt) ∧ passion feeling ∧ ¬ passion will := by
  have distinction := MoralPassivity.proper_passion_requires_an_organic_change organ passion will feeling
    immaterial bodily proper
  exact ⟨⟨faculty felt noticed,fun h => naturalOrder felt h noticed⟩,movement feeling sense,distinction.2⟩

/-- I-II.35.1 s.c. The lemma codes fear, desire, grief and joy as
0,1,2,3. Virgil and Augustine have grief before joy, Aquinas prints
joy before grief. Membership in the fourfold enumeration is preserved. -/
theorem reversing_grief_and_joy_in_the_verse_preserves_the_inventory_of_the_four_affections :
    ([0,1,2,3] : List (Fin 4)) ≠ [0,1,3,2] ∧
    (∀ x : Fin 4, x ∈ [0,1,2,3] ↔ x ∈ [0,1,3,2]) ∧
    ((2 : Fin 4) ∈ [0,1,3,2]) := by decide

/-- I-II.35.2 arg. 1, s.c., co., ad 1. Paul's heartfelt sorrow
can fall under both names without collapsing the genus into its species. -/
theorem pauls_distress_can_receive_both_names_while_an_exterior_pain_is_outside_the_species
    {A : Type} (paul touch : A) (pain interior sorrow : A → Prop)
    (testimony : sorrow paul) (kind : ∀ a, sorrow a → pain a ∧ interior a)
    (contact : pain touch) (externalOnly : ¬ interior touch) :
    (sorrow paul ∧ pain paul) ∧ (∀ a, sorrow a → pain a) ∧ ¬ (∀ a, pain a → sorrow a) := by
  have difference := MoralSorrow.sorrow_is_a_species_of_pain pain interior sorrow touch kind contact externalOnly
  exact ⟨⟨testimony,difference.1 paul testimony⟩,difference⟩

/-- I-II.35.2 arg. 2, ad 2. An event can be present to memory or
anticipation today while its occurrence is past or future. -/
theorem repentance_and_anxiety_can_have_different_times_as_objects_of_a_present_sorrow
    {E : Type} (yesterday tomorrow : E) (occurs : E → Nat) (now : Nat)
    (reflects grieves external : E → Prop) (past : occurs yesterday < now) (future : now < occurs tomorrow)
    (remembered : reflects yesterday) (foreseen : reflects tomorrow)
    (distress : ∀ e, reflects e → grieves e) (present : ∀ e, external e → occurs e = now) :
    (grieves yesterday ∧ ¬ external yesterday) ∧ (grieves tomorrow ∧ ¬ external tomorrow) := by
  constructor
  · exact ⟨distress yesterday remembered,fun h => (Nat.ne_of_lt past) (present yesterday h)⟩
  · exact ⟨distress tomorrow foreseen,fun h => (Nat.ne_of_lt future) (present tomorrow h).symm⟩

/-- I-II.35.2 arg. 3, ad 3. The scope of objects of a faculty and
the kind of act it produces are separate comparisons. The printed
text and the variant can each be tested with explicit witnesses. -/
theorem sensitive_pleasure_and_interior_sorrow_can_each_extend_beyond_the_objects_of_tactile_pain
    {E : Type} (melody report : E) (pleases grieves tactilePain harmsBody : E → Prop)
    (music : pleases melody ∧ ¬ harmsBody melody) (news : grieves report ∧ ¬ harmsBody report)
    (contact : ∀ e, tactilePain e → harmsBody e) :
    (∃ e, pleases e ∧ ¬ tactilePain e) ∧ (∃ e, grieves e ∧ ¬ tactilePain e) := by
  exact ⟨⟨melody,music.1,fun h => music.2 (contact melody h)⟩,
    ⟨report,news.1,fun h => news.2 (contact report h)⟩⟩

/-- I-II.35.2 co. The parallel with I-II.31.3 concerns two failed
converses. Joy requires rational appraisal there. Here the relevant
interior apprehension of pain may also be due to imagination. -/
theorem the_analogy_between_joy_and_sorrow_preserves_two_distinct_restrictions_on_apprehension
    {A : Type} (sense touch : A) (pleasant rational joy pain interior sorrow : A → Prop)
    (pleasure : pleasant sense) (solelySensitive : ¬ rational sense)
    (appraisal : ∀ a, joy a → rational a) (kind : ∀ a, sorrow a → pain a ∧ interior a)
    (contact : pain touch) (immediate : ¬ interior touch) :
    ¬ (∀ a, pleasant a → joy a) ∧ ¬ (∀ a, pain a → sorrow a) := by
  have joyful := MoralDelight.pleasure_is_wider_than_joy pleasant rational joy sense pleasure solelySensitive appraisal
  have sorrowful := MoralSorrow.sorrow_is_a_species_of_pain pain interior sorrow touch kind contact immediate
  exact ⟨joyful,sorrowful.2⟩

/-- I-II.35.2 co. Objects now sensed can also be represented
interiorly, while objects no longer present distinguish the two ranges. -/
theorem an_absent_object_can_distinguish_the_ranges_of_interior_and_exterior_apprehension
    {E : Type} (remembered : E) (present external interior : E → Prop)
    (representation : ∀ e, external e → interior e) (sensation : ∀ e, external e → present e)
    (recollection : interior remembered) (absent : ¬ present remembered) :
    (∀ e, external e → interior e) ∧ (∃ e, interior e ∧ ¬ external e) ∧ ¬ (∀ e, interior e → external e) := by
  have beyond := fun (h : external remembered) => absent (sensation remembered h)
  exact ⟨representation,⟨remembered,recollection,beyond⟩,fun all => beyond (all remembered recollection)⟩

end Aquinas.WhatTheInjuredPersonPerceives
