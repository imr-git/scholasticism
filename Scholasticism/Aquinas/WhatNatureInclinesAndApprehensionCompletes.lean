import Scholasticism.Aquinas.MoralFear
import Scholasticism.Aquinas.PassionsInChrist

namespace Aquinas.WhatNatureInclinesAndApprehensionCompletes

/-- An animal can be naturally inclined to preserve itself before the
particular danger comes to its attention. Nature's inclination alone
does not make the passion actual, even in an animal capable of fear. -/
theorem an_unperceived_threat_to_life_can_be_contrary_to_nature_without_yet_being_feared
    {G : Type} (hidden visible : G) (corruptive contrary feared apprehended : G → Prop)
    (harm : corruptive hidden) (life : ∀ g, corruptive g → contrary g)
    (perception : ∀ g, feared g → apprehended g) (unknown : ¬ apprehended hidden)
    (manifest : feared visible) :
    (contrary hidden ∧ ¬ feared hidden) ∧ apprehended visible ∧ hidden ≠ visible := by
  have unperceived := MoralFear.natural_fear_still_requires_apprehension corruptive contrary feared apprehended
    hidden harm life perception unknown
  exact ⟨unperceived,perception visible manifest,fun eq => unperceived.2 (eq ▸ manifest)⟩

/-- Natural origin and completion without cognition are distinct
criteria. Fire and growth illustrate the latter; the fearful animal
illustrates natural origin with completion through apprehension. -/
theorem the_two_senses_of_natural_movement_overlap_without_coinciding :
    ∃ inclined apprehensionNeeded : Bool → Prop, (∀ x, inclined x) ∧
      (∃ x, inclined x ∧ ¬ apprehensionNeeded x) ∧ (∃ x, inclined x ∧ apprehensionNeeded x) ∧
      ¬ (∀ x, inclined x → ¬ apprehensionNeeded x) := by
  refine ⟨fun _ => True,fun x => x = true,fun _ => trivial,⟨false,trivial,by decide⟩,
    ⟨true,trivial,rfl⟩,?_⟩
  intro all
  exact all true trivial rfl

/-- Both dangers can be feared. Only the first threatens the continuing
existence sought by nature; the other frustrates a particular desire. -/
theorem actually_fearing_an_evil_leaves_open_what_kind_of_good_it_threatens
    {G : Type} (death setback : G) (feared threatensBeing frustrates : G → Prop)
    (life : feared death ∧ threatensBeing death) (desire : feared setback ∧ frustrates setback)
    (limited : ¬ threatensBeing setback) :
    death ≠ setback ∧ (feared setback ∧ ¬ threatensBeing setback) ∧
    ¬ (∀ g, feared g → threatensBeing g) := by
  exact ⟨fun eq => limited (eq ▸ life.2),⟨desire.1,limited⟩,fun all => limited (all setback desire.1)⟩

/-- The Christological source distinguishes natural recoil before death
from uncertainty. The truth of the recoil needs no lack of foreknowledge. -/
theorem the_natural_recoil_in_damascenes_example_need_not_be_fear_born_of_ignorance
    {G : Type} (death : G) (harm recoil uncertainFear foreknown : G → Prop)
    (future : harm death) (knowledge : foreknown death) (nature : ∀ g, harm g → recoil g)
    (doubt : ∀ g, uncertainFear g → ¬ foreknown g) :
    (recoil death ∧ foreknown death) ∧ ¬ uncertainFear death ∧ ¬ (∀ g, recoil g → uncertainFear g) := by
  have natural := PassionsInChrist.foreknowledge_allows_recoil_without_fear_from_uncertainty
    death harm recoil uncertainFear foreknown future knowledge nature doubt
  exact ⟨⟨natural.1,knowledge⟩,natural.2,fun all => natural.2 (all death natural.1)⟩

/-- In Aquinas's reading of Romans the very same promised good can be
expected under the divine promise while it appears unattainable on
natural grounds. Neither the text nor the logic requires two goods. -/
theorem abrahams_single_promised_good_can_have_opposite_prospects_under_two_grounds
    {B G : Type} (nature promise : B) (offspring : G) (groundsExpectation : B → G → Prop)
    (beyond : ¬ groundsExpectation nature offspring) (word : groundsExpectation promise offspring) :
    nature ≠ promise ∧ (∃ g, ¬ groundsExpectation nature g ∧ groundsExpectation promise g) ∧
    ¬ (∀ b c g, groundsExpectation b g → groundsExpectation c g) := by
  exact ⟨fun eq => beyond (eq ▸ word),⟨offspring,beyond,word⟩,
    fun all => beyond (all promise nature offspring word)⟩

/-- The mere inclination can be called love or hope by extension.
An insensible body's tendency toward its good does not give it the
cognition needed for fear or delight. Resistance to a contrary and
shrinking from the encounter are different movements. -/
theorem a_natural_tendency_to_resist_harm_does_not_suffice_for_fear_or_delight
    {B : Type} (body : B) (inclined resists apprehends fears delights : B → Prop)
    (tendency : inclined body) (defense : ∀ b, inclined b → resists b)
    (noSense : ¬ apprehends body) (fear : ∀ b, fears b → apprehends b)
    (joy : ∀ b, delights b → apprehends b) :
    (inclined body ∧ resists body) ∧ (¬ fears body ∧ ¬ delights body) ∧
    ¬ (∀ b, inclined b → fears b) := by
  have absent := fun h : fears body => noSense (fear body h)
  exact ⟨⟨tendency,defense body tendency⟩,⟨absent,fun h => noSense (joy body h)⟩,
    fun all => absent (all body tendency)⟩

end Aquinas.WhatNatureInclinesAndApprehensionCompletes
