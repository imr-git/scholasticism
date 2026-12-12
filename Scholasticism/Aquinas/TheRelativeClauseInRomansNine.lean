import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.TheRelativeClauseInRomansNine

/-- III.16.2 s.c. Aquinas construes the relative clause in Rom 9:5
as referring back to Christ according to the flesh. Under a separate
doxology the two predicates would require an additional link. -/
theorem the_relative_clause_in_romans_supplies_the_subject_of_the_divine_predicate
    {P : Type} (christ referent : P) (ofIsraelAccordingToFlesh human godOverAll divine : P → Prop)
    (descent : ofIsraelAccordingToFlesh christ) (clause : godOverAll referent)
    (relative : referent = christ) (byFlesh : ∀ p, ofIsraelAccordingToFlesh p → human p)
    (byTitle : ∀ p, godOverAll p → divine p) :
    human christ ∧ divine christ ∧ ∃ p, human p ∧ godOverAll p := by
  have h := byFlesh christ descent
  have title := relative ▸ clause
  exact ⟨h, byTitle christ title, christ, h, title⟩

/-- A syntactically independent blessing does not on its own entail
coreference. The finite case concerns the inference from two clauses. -/
theorem two_independent_clauses_do_not_by_themselves_supply_one_common_subject :
    ∃ human divine : Bool → Prop, (∃ x, human x) ∧ (∃ y, divine y) ∧ ¬ ∃ x, human x ∧ divine x := by
  obtain ⟨divine, human, _, deity, man, _, distinct⟩ :=
    Aquinas.ConcretePredication.a_relation_between_bearers_does_not_give_coreference
  exact ⟨human, divine, ⟨true, man⟩, ⟨false, deity⟩,
    fun ⟨x, h, g⟩ => distinct ⟨x, g, h⟩⟩

/-- III.16.2 arg. 1 and ad 1. Distinguish applying a title because
of the nature of the named thing from applying it to the eternal
subject who also bears humanity. Wood can receive a name by imposition. -/
theorem imposing_the_divine_title_on_wood_and_predicating_it_of_the_incarnate_subject_have_distinct_grounds
    {P : Type} (wood word : P) (named naturallyDivine human : P → Prop)
    (imposition : named wood) (inanimate : ¬ naturallyDivine wood)
    (deity : naturallyDivine word) (incarnate : human word)
    (naturalName : ∀ p, naturallyDivine p → named p) :
    (named wood ∧ named word ∧ wood ≠ word) ∧
    (human word ∧ naturallyDivine word) ∧ ¬ (∀ p, named p → naturallyDivine p) := by
  exact ⟨⟨imposition, naturalName word deity, fun h => inanimate (h ▸ deity)⟩,
    ⟨incarnate, deity⟩, fun all => inanimate (all wood imposition)⟩

/-- III.16.2 arg. 2 and ad 2. The divine name applies to Father and
Son. Changing its supposition in the middle of an inference destroys
the inference that the man here indicated is the Father. -/
theorem holding_the_personal_supposition_fixed_blocks_the_inference_to_the_father
    {P : Type} (word father man : P) (human divine : P → Prop)
    (same : word = man) (incarnate : human word) (deity : divine word)
    (alsoDivine : divine father) (distinct : father ≠ word) :
    (human man ∧ divine man ∧ divine father) ∧
    ¬ (∀ p q, divine p → divine q → p = q) ∧ man ≠ father := by
  have subject' := Aquinas.ConcretePredication.converting_the_predication_preserves_its_subject
    word father man human divine same incarnate deity distinct
  exact ⟨⟨subject'.1, subject'.2.1, alsoDivine⟩,
    fun all => subject'.2.2 (all man father subject'.2.1 alsoDivine), subject'.2.2⟩

/-- III.16.2 arg. 3 and ad 3. The temporal humanity is truly present.
A new god would require a new divine subject. Fixing the eternal
supposit excludes the premise about the subject while keeping the
new predicate of humanity. -/
theorem the_beginning_of_humanity_leaves_the_subject_of_the_divine_name_eternal
    (human existsAt divine : Bool → Prop) (eternal : ∀ t, existsAt t)
    (eternallyDivine : ∀ t, divine t) (before : ¬ human false) (now : human true) :
    Aquinas.ConcretePredication.Begins human ∧ ¬ Aquinas.ConcretePredication.Begins existsAt ∧
    ¬ Aquinas.ConcretePredication.Begins divine ∧ (human true ∧ divine true) := by
  have subject' := Aquinas.ConcretePredication.becoming_human_presupposes_no_beginning_of_the_subject
    existsAt human eternal before now
  exact ⟨subject'.1, subject'.2, fun began => began.1 (eternallyDivine false), now, eternallyDivine true⟩

end Aquinas.TheRelativeClauseInRomansNine
