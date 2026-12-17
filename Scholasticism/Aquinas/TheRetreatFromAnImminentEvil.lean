import Scholasticism.Aquinas.MoralFearEffects
import Scholasticism.Aquinas.WhatNatureInclinesAndApprehensionCompletes

namespace Aquinas.TheRetreatFromAnImminentEvil

/-- In the city comparison, retreat leaves some activities within reach.
A proper inclusion also requires an activity that is relinquished. -/
theorem retreat_to_the_interior_can_narrow_activity_while_leaving_a_real_range_of_action
    {A : Type} (inside outside : A) (before after : A → Prop)
    (retained : after inside) (withdrawal : ∀ x, after x → before x)
    (abandoned : before outside ∧ ¬ after outside) :
    (∀ x, after x → before x) ∧ (∃ x, after x ∧ before x) ∧
    (∃ x, before x ∧ ¬ after x) ∧ inside ≠ outside :=
  ⟨withdrawal, ⟨inside,retained,withdrawal inside retained⟩,
    ⟨outside,abandoned⟩, fun eq => abandoned.2 (eq ▸ retained)⟩

/-- The formal movement first explained in this article and its material
expression have different subjects of predication. The further bodily
premise is needed for a case in which natural life is at stake. -/
theorem the_bodily_consequence_in_mortal_fear_adds_a_premise_to_the_contraction_of_appetite
    {P : Type} (p : P) (fears weak narrowed shrinks mortal bodily : P → Prop)
    (fright : fears p) (danger : mortal p) (appraisal : ∀ x, fears x → weak x)
    (limited : ∀ x, weak x → narrowed x) (recoil : ∀ x, narrowed x → shrinks x)
    (correspondence : ∀ x, mortal x → shrinks x → bodily x) :
    shrinks p ∧ bodily p := by
  have first := MoralFearEffects.fear_contracts_through_perceived_weakness
    fears weak narrowed shrinks p fright appraisal limited recoil
  exact ⟨first,correspondence p danger first⟩

/-- Damascene III.23 gives the shrinking a positive object, continued
being. His account of Christ supplies the distinction from ignorance. -/
theorem the_preservative_end_of_damascenes_recoil_can_accompany_foreknowledge
    {G : Type} (death : G) (harm recoil uncertain known clings : G → Prop)
    (prospect : harm death) (knowledge : known death) (nature : ∀ g, harm g → recoil g)
    (doubt : ∀ g, uncertain g → ¬ known g) (end_ : ∀ g, recoil g → clings g) :
    (clings death ∧ known death ∧ ¬ uncertain death) ∧ ¬ (∀ g, clings g → uncertain g) := by
  have earlier := WhatNatureInclinesAndApprehensionCompletes.the_natural_recoil_in_damascenes_example_need_not_be_fear_born_of_ignorance
    death harm recoil uncertain known prospect knowledge nature doubt
  have preserves := end_ death earlier.1.1
  exact ⟨⟨preserves,knowledge,earlier.2.1⟩,fun all => earlier.2.1 (all death preserves)⟩

/-- The objection about anger identifies the two movements by one
coordinate. Aquinas's reply distinguishes their destinations within
the body. These are premises of the historical account. -/
theorem inward_movement_alone_does_not_determine_readiness_to_attack
    {P : Type} (angry afraid : P) (inward upward downward ready : P → Prop)
    (shared : inward angry ∧ inward afraid) (destinations : upward angry ∧ downward afraid)
    (quick : ∀ x, upward x → ready x) (retreat : ∀ x, downward x → ¬ ready x) :
    (inward angry ∧ ready angry) ∧ (inward afraid ∧ ¬ ready afraid) ∧
    ¬ (∀ x, inward x → ready x) := by
  have quiet := retreat afraid destinations.2
  exact ⟨⟨shared.1,quick angry destinations.1⟩,⟨shared.2,quiet⟩,fun all => quiet (all afraid shared.2)⟩

/-- A strong tendency to cry out in pain allows someone to hold back.
The case of fear supplies a further defeater for the inference from
movement inward to vocal release in every case. -/
theorem the_disposition_to_cry_out_in_pain_can_be_distinguished_from_its_exercise :
    ∃ inward tends cries : Bool × Bool → Prop,
      (∀ p, cries p → tends p) ∧ (∃ p, inward p ∧ tends p ∧ cries p) ∧
      (∃ p, inward p ∧ tends p ∧ ¬ cries p) ∧ (∃ p, inward p ∧ ¬ tends p ∧ ¬ cries p) := by
  refine ⟨fun _ => True, fun p => p.1 = true, fun p => p.1 = true ∧ p.2 = true,
    fun _ h => h.1, ⟨(true,true),trivial,rfl,rfl,rfl⟩,
    ⟨(true,false),trivial,rfl,fun h => Bool.noConfusion h.2⟩,
    ⟨(false,false),trivial,by decide,fun h => Bool.noConfusion h.1⟩⟩

/-- Aquinas distinguishes mortal peril and shame by their objects.
Cajetan's further interpretation gives a common first movement and
different subsequent effects, including the blush. -/
theorem the_common_appetitive_recoil_leaves_room_for_opposite_visible_responses
    {P : Type} (terror shame : P) (shrinks chills pale blushes : P → Prop)
    (recoil : shrinks terror ∧ shrinks shame) (different : chills terror ∧ ¬ chills shame)
    (mortal : ∀ x, shrinks x → chills x → pale x) (outward : blushes shame)
    (exclusive : ∀ x, blushes x → ¬ pale x) :
    (shrinks terror ∧ pale terror) ∧ (shrinks shame ∧ blushes shame ∧ ¬ pale shame) ∧
    ¬ (∀ x, shrinks x → chills x) ∧ ¬ (∀ x, shrinks x → pale x) := by
  have color := exclusive shame outward
  exact ⟨⟨recoil.1,mortal terror recoil.1 different.1⟩,⟨recoil.2,outward,color⟩,
    fun all => different.2 (all shame recoil.2),fun all => color (all shame recoil.2)⟩

end Aquinas.TheRetreatFromAnImminentEvil
