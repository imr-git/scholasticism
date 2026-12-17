import Scholasticism.Aquinas.MoralHabitSubjects
import Scholasticism.Aquinas.AngelicEnd
import Scholasticism.Aquinas.AngelicKnowledge

namespace Aquinas.WhatAnAngelKnowsThroughItsOwnForm

/-- The scholion excludes material inherence. Extending the exclusion to
every reception requires a further premise, which Aquinas expressly rejects
for a created intellect in potency to a good beyond its nature. -/
theorem the_exclusion_of_material_inherence_leaves_a_created_intellect_capable_of_reception
    {P : Type} (immaterial pureAct beyondNature canReceive materialInherence : P → Prop)
    (angel god : P) (spirit : immaterial angel) (unique : ∀ x, pureAct x → x = god)
    (creature : angel ≠ god) (elevated : beyondNature angel)
    (reception : ∀ x, ¬ pureAct x → beyondNature x → canReceive x)
    (excluded : ∀ x, immaterial x → ¬ materialInherence x) :
    ¬ materialInherence angel ∧ canReceive angel ∧ ¬ (∀ x, canReceive x → materialInherence x) := by
  have result := MoralHabitSubjects.angelic_immateriality_does_not_imply_pure_act
    immaterial pureAct beyondNature canReceive angel god spirit unique creature elevated reception
  have noMaterial := excluded angel result.1
  exact ⟨noMaterial,result.2,fun h => noMaterial (h angel result.2)⟩

/-- Self-knowledge has an intrinsic ground. This positive instance can stand
beside a perfection received through another form. The mere availability of
an intrinsic ground for one act cannot make it sufficient for every act. -/
theorem knowing_itself_by_its_own_form_does_not_make_that_form_the_sufficient_medium_for_every_object
    {E F O : Type} (angel : E) (own : E → F) (actual present through : F → E → Prop)
    (intelligible : actual (own angel) angel) (subsists : present (own angel) angel)
    (knowledge : ∀ f x, actual f x → present f x → through f x)
    (other : F) (item : O) (represents : F → O → Prop) (given : represents other item)
    (onlyByImpression : ∀ f, represents f item → f = other) (different : other ≠ own angel) :
    through (own angel) angel ∧ represents other item ∧ ¬ (∀ o, represents (own angel) o) := by
  have self := Prima.an_immaterial_subsistent_form_knows_itself E F angel own actual present through
    intelligible subsists knowledge
  exact ⟨self,given,fun h => different (onlyByImpression (own angel) (h item)).symm⟩

/-- A superior angel's more universal species can represent objects which a
narrower mode distinguishes through several forms. The inference of I.55.3
does not make one created form adequate for every possible object. -/
theorem two_things_can_be_known_in_one_wider_form_without_the_form_being_unlimited
    {E F : Type} (a b further : E) (broad left right : F)
    (rep : F → E → Prop) (narrower : F → F → Prop)
    (covers : narrower left broad ∧ narrower right broad) (known : rep left a ∧ rep right b)
    (includeRep : ∀ n u x, narrower n u → rep n x → rep u x) (limit : ¬ rep broad further) :
    rep broad a ∧ rep broad b ∧ ¬ (∀ x, rep broad x) := by
  have both := Prima.a_more_universal_species_can_cover_multiple_objects E F a b broad left right rep narrower covers known includeRep
  exact ⟨both.1,both.2,fun h => limit (h further)⟩

/-- The least intellectual power, a determinate created intellect, and pure
act cannot be identified merely because all three are considered in relation
to intelligible objects. A bounded model distinguishes no contents in act,
some in act, and all in act under the chosen respect. -/
theorem an_intermediate_intellectual_actuality_is_neither_pure_potency_nor_full_actuality :
    ∃ human angel divine : Bool → Prop,
      (∀ o, ¬ human o) ∧ angel true ∧ ¬ angel false ∧ (∀ o, divine o) ∧
        ¬ (∀ o, human o ↔ angel o) ∧ ¬ (∀ o, angel o ↔ divine o) := by
  exact ⟨fun _ => False,fun o => o = true,fun _ => True,fun _ => id,rfl,Bool.noConfusion,
    fun _ => True.intro,fun h => (h true).mpr rfl,fun h => Bool.noConfusion ((h false).mpr True.intro)⟩

/-- Excellence relative to every other created order does not close the gap
between creature and God. With the theological premise concerning the
supernatural end, actual conversion to that end requires grace. -/
theorem a_superior_created_rank_does_not_dispense_with_grace_for_attaining_the_supernatural_end
    {E : Type} (angel : E) (highest turns natural grace : E → Prop) (rank : highest angel)
    (turn : turns angel) (sources : ∀ x, turns x → natural x ∨ grace x) (excess : ¬ natural angel) :
    highest angel ∧ grace angel ∧ ¬ (∀ x, highest x → natural x) := by
  have help := Prima.conversion_to_glory_requires_grace E angel turns natural grace sources excess turn
  exact ⟨rank,help,fun h => excess (h angel rank)⟩

/-- The third objection requires every plurality to divide a substance.
Several objects of knowing or willing are consistent with an essence that
has no proper constituent parts. -/
theorem an_undivided_essence_can_have_intellectual_and_voluntary_relations_to_distinct_objects :
    ∃ part : Unit → Unit → Prop, ∃ knows wills : Unit → Bool → Prop,
      (∀ x, ¬ part x ()) ∧ knows () true ∧ knows () false ∧ wills () true ∧ wills () false ∧
      ¬ ((∃ a b, knows () a ∧ knows () b ∧ a ≠ b) → ∃ x, part x ()) := by
  exact ⟨fun _ _ => False,fun _ _ => True,fun _ _ => True,fun _ => id,True.intro,True.intro,
    True.intro,True.intro,fun h => (h ⟨true,false,True.intro,True.intro,Bool.noConfusion⟩).elim (fun _ => id)⟩

/-- A perfection can be called godlike by participation. Such naming does
not identify the created recipient with its source. Chapter VII of the
Celestial Hierarchy describes the cherubim as receiving and imparting wisdom. -/
theorem receiving_and_imparting_wisdom_distinguishes_participation_from_identity_with_its_source
    {E : Type} (receives : E → E → Prop) (likeness : E → Prop) (god cherub lower : E)
    (fromGod : receives cherub god) (shared : receives lower cherub) (irreflexive : ∀ x, ¬ receives x x)
    (deiform : ∀ x, receives x god → likeness x) :
    likeness cherub ∧ cherub ≠ god ∧ lower ≠ cherub ∧ ¬ (∀ x, likeness x → x = god) := by
  have distinct : cherub ≠ god := fun e => irreflexive god (e ▸ fromGod)
  have participates := deiform cherub fromGod
  exact ⟨participates,distinct,fun e => irreflexive cherub (e ▸ shared),fun h => distinct (h cherub participates)⟩

/-- Natural existence and operations are distinct ends of a disposition in
I–II.49–50. Absence of matter excludes a disposition to the former in a
separate substance; an operative perfection can still be received. -/
theorem excluding_a_disposition_to_natural_bodily_being_does_not_exclude_a_disposition_to_operation
    {H : Type} (received bodilyBeing operative : H → Prop) (illumination : H)
    (spiritual : ∀ h, bodilyBeing h → ¬ received h) (gift : received illumination)
    (use : operative illumination) :
    (¬ ∃ h, received h ∧ bodilyBeing h) ∧ (∃ h, received h ∧ operative h ∧ ¬ bodilyBeing h) := by
  exact ⟨fun ⟨h,r,b⟩ => spiritual h b r,
    ⟨illumination,gift,use,fun b => spiritual illumination b gift⟩⟩

end Aquinas.WhatAnAngelKnowsThroughItsOwnForm
