import Scholasticism.Aquinas.MoralFear
import Scholasticism.Aquinas.MoralPassions

namespace Aquinas.AvoidingAnEvilAndFearingIt

/-- The difficult future good and evil give different formal objects. A
single material circumstance can still be viewed under different aspects. -/
theorem different_appraisals_can_form_distinct_objects_in_one_and_the_same_circumstance
    {A G C : Type} (object : A → G) (occasion : G → C) (fear hope : A) (good evil : G → Prop)
    (bad : evil (object fear)) (wanted : good (object hope))
    (opposed : ∀ g, good g → ¬ evil g) (same : occasion (object fear) = occasion (object hope)) :
    (object fear ≠ object hope ∧ occasion (object fear) = occasion (object hope)) ∧
    ¬ (∀ g k, occasion g = occasion k → g = k) := by
  have apart := MoralFear.fear_and_hope_distinguished_by_object object good evil fear hope bad wanted opposed
  exact ⟨⟨apart,same⟩,fun all => apart (all _ _ same)⟩

/-- Flight is an orientation shared with ordinary aversion. A manageable
evil supplies a witness outside the narrower object specified for fear. -/
theorem a_person_can_avoid_an_evil_without_taking_it_for_a_threat_beyond_resistance
    {G : Type} (manageable threat : G) (avoids future difficult resists fears : G → Prop)
    (easy : avoids manageable ∧ resists manageable) (afraid : fears threat)
    (form : ∀ g, fears g → avoids g ∧ future g ∧ difficult g ∧ ¬ resists g) :
    (avoids manageable ∧ ¬ fears manageable) ∧ (avoids threat ∧ difficult threat) ∧
    ¬ (∀ g, avoids g → fears g) := by
  have strict := fun h : fears manageable => (form manageable h).2.2.2 easy.2
  exact ⟨⟨easy.1,strict⟩,⟨(form threat afraid).1,(form threat afraid).2.2.1⟩,
    fun all => strict (all manageable easy.1)⟩

/-- The answer gives a connection through love. Such a connection does
not put craving or vain joy under fear as species of a common genus;
one source by itself would not even imply simultaneous absence. -/
theorem a_shared_origin_alone_does_not_imply_that_the_cessation_of_fear_removes_every_affection :
    ∃ love fear craving : Bool → Prop, (∀ t, fear t → love t) ∧ (∀ t, craving t → love t) ∧
    (∃ t, fear t) ∧ (∃ t, love t ∧ ¬ fear t ∧ craving t) := by
  exact ⟨fun _ => True,fun t => t = true,fun t => t = false,fun _ _ => trivial,fun _ _ => trivial,
    ⟨true,rfl⟩,⟨false,trivial,by decide,rfl⟩⟩

/-- In Augustine's case absence of domination by fear goes together
with freedom from the other disordered motions of the same attachment.
The joint absence is explained by the root under a further premise. -/
theorem the_absence_of_disturbed_fear_can_track_the_quieting_of_a_common_attachment
    {P : Type} (p : P) (attachment fear craving grief emptyJoy : P → Prop)
    (fearful : ∀ s, attachment s → fear s) (quiet : ¬ fear p)
    (craves : ∀ s, craving s → attachment s) (grieves : ∀ s, grief s → attachment s)
    (revels : ∀ s, emptyJoy s → attachment s) :
    ¬ attachment p ∧ ¬ craving p ∧ ¬ grief p ∧ ¬ emptyJoy p := by
  have root := fun h : attachment p => quiet (fearful p h)
  exact ⟨root,fun h => root (craves p h),fun h => root (grieves p h),fun h => root (revels p h)⟩

/-- What would grieve if present can move a person now by its image.
The saying in the Rhetoric does not put the present act in the faculty
whose act would arise on arrival. -/
theorem a_future_harm_can_ground_a_fear_before_it_causes_the_corresponding_sorrow
    {T : Type} (now later : T) (imagined present afraid sorrowful : T → Prop)
    (image : imagined now) (absent : ¬ present now) (arrives : present later)
    (appetite : ∀ t, imagined t → afraid t) (grief : ∀ t, present t → sorrowful t)
    (aboutThisHarm : ∀ t, sorrowful t → present t) :
    (afraid now ∧ ¬ sorrowful now) ∧ sorrowful later ∧ ¬ (∀ t, afraid t → sorrowful t) := by
  have fears := appetite now image
  have lacks := fun h : sorrowful now => absent (aboutThisHarm now h)
  exact ⟨⟨fears,lacks⟩,grief later arrives,fun all => lacks (all now fears)⟩

/-- Inability to master a danger is compatible with the availability
of a way to avoid it. The answer and reply speak of resisting the evil. -/
theorem inability_to_master_an_evil_does_not_entail_that_every_way_of_avoiding_it_is_closed :
    ∃ withinPower : Bool → Prop, ¬ withinPower false ∧ withinPower true ∧
      ¬ (¬ withinPower false → ∀ action, ¬ withinPower action) := by
  exact ⟨fun action => action = true,by decide,rfl,
    fun all => (all (by decide) true) rfl⟩

/-- The underlying desire for a good and the avoidance of its loss are
grounds of the later movement. A causal ancestry does not locate both
movements in the same faculty. -/
theorem one_desire_can_explain_flight_which_is_taken_up_by_a_distinct_appetitive_power
    {E F : Type} (desire flight fear : E) (faculty : E → F) (general arduous : F)
    (moves : E → E → Prop) (first : moves desire flight) (second : moves flight fear)
    (origin : faculty desire = general) (seat : faculty fear = arduous) (apart : general ≠ arduous) :
    (∃ x, moves desire x ∧ moves x fear) ∧ faculty desire ≠ faculty fear ∧
      ¬ (∀ x y z, moves x y → moves y z → faculty x = faculty z) := by
  have diff := fun eq : faculty desire = faculty fear => apart (origin.symm.trans (eq.trans seat))
  exact ⟨⟨flight,first,second⟩,diff,fun all => diff (all desire flight fear first second)⟩

end Aquinas.AvoidingAnEvilAndFearingIt
