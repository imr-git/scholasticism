import Scholasticism.Aquinas.MoralHatred

namespace Aquinas.WhatTheSheepPerceives

/-- I-II.29.6 arg. 1, co., ad 1, ad 3. The sheep can recoil from every
wolf it encounters, while its sense has no apprehension of the abstract
kind. The predicates for perception and aversion distinguish encounters. -/
theorem aversion_at_each_encounter_with_a_wolf_needs_no_sensory_apprehension_of_the_abstract_kind
    {A K : Type} (sheep : A) (wolfKind : K)
    (wolf meets : A → Prop) (threat avoids : A → A → Prop)
    (senses : Sum A K → Prop) (perception : ∀ w, meets w → senses (.inl w))
    (estimation : ∀ w, wolf w → meets w → threat sheep w)
    (response : ∀ x w, threat x w → avoids x w)
    (organic : ∀ k, ¬ senses (.inr k)) :
    (∀ w, wolf w → meets w → senses (.inl w) ∧ avoids sheep w) ∧ ¬ senses (.inr wolfKind) := by
  have range := Aquinas.MoralHatred.aversion_to_a_kind_without_concept_of_universality
    (fun a => wolf a ∧ meets a) threat avoids sheep (fun w h => estimation w h.1 h.2) response
  exact ⟨fun w h encounters => ⟨perception w encounters, range w ⟨h, encounters⟩⟩, organic wolfKind⟩

/-- I-II.29.6 arg. 2, ad 2. A trait common to multiple members of a
kind can be inimical to a second animal. A trait belonging to everything
could not distinguish the threatening animals from that animal. -/
theorem a_trait_shared_by_two_wolves_can_mark_a_contrast_with_a_sheep
    {A : Type} (one two sheep : A) (wolf repugnant : A → Prop)
    (first : wolf one) (second : wolf two) (distinct : one ≠ two)
    (outside : ¬ wolf sheep) (ground : ∀ a, wolf a → repugnant a) :
    (∃ a b, a ≠ b ∧ repugnant a ∧ repugnant b ∧ wolf a ∧ wolf b) ∧
      ¬ (∀ a, wolf a) := by
  exact ⟨⟨one, two, distinct, ground one first, ground two second, first, second⟩,
    fun all => outside (all sheep)⟩

/-- I-II.29.6 s.c., co. An injury individuates the addressee of anger
arising from that deed. Membership in the same kind is insufficient to
transfer that anger to a second individual. -/
theorem anger_at_the_agent_of_a_deed_need_not_extend_to_another_member_of_the_same_kind
    {A E : Type} (doer : E → A) (deed : E) (other : A)
    (member : A → Prop) (angryFor : A → E → Prop)
    (aroused : angryFor (doer deed) deed)
    (personal : ∀ x e, angryFor x e → doer e = x)
    (sameKind : member (doer deed) ∧ member other) (different : doer deed ≠ other) :
    (∃ x, member x ∧ angryFor x deed) ∧ (∃ y, member y ∧ ¬ angryFor y deed) := by
  exact ⟨⟨doer deed, sameKind.1, aroused⟩, other, sameKind.2,
    fun h => different (personal other deed h)⟩

/-- I-II.29.6 co., ad 3. Intellectual consideration can take up both the
trait as exemplified and the abstract universal. The organic power is limited
to instances. The claim is about possible objects, without inferring
actual hatred from intellectual apprehension alone. -/
theorem the_two_possible_intellectual_objects_do_not_have_the_same_sensory_range
    {A K : Type} (individual : A) (kind : K) (sensible intelligible : Sum A K → Prop)
    (perceived : sensible (.inl individual))
    (abstracted : ∀ k, ¬ sensible (.inr k))
    (takesUp : ∀ x, sensible x → intelligible x) (reflects : intelligible (.inr kind)) :
    intelligible (.inl individual) ∧ intelligible (.inr kind) ∧
      ¬ (∀ x, intelligible x → sensible x) := by
  exact ⟨takesUp _ perceived, reflects, fun all => abstracted kind (all _ reflects)⟩

end Aquinas.WhatTheSheepPerceives
