import Scholasticism.Aquinas.PerfectionAndParticipation
import Scholasticism.Aquinas.GenusAndAccident

namespace Aquinas.AnalogicalLikeness

/-- I.4.3 arg. 1 and ad 1. If even the highest creatures that receive
    the name gods lack common species with their source, that exclusion
    can extend downwards. It leaves imitation by an effect intact. -/
theorem denying_peer_likeness_to_the_highest_creatures_leaves_causal_imitation_open {E : Type}
    (g high : E) (creature : E → Prop) (peer imitates : E → E → Prop)
    (psalm : ¬ peer high g) (ranking : ∀ x, creature x → peer x g → peer high g)
    (effect : ∀ x, creature x → imitates x g) :
    ∀ x, creature x → ¬ peer x g ∧ imitates x g :=
  fun x hx => ⟨fun claim => psalm (ranking x hx claim), effect x hx⟩

/-- I.4.3 arg. 2 and ad 2. Sweetness and whiteness can be classified
    separately. The transcendent principle cannot be classified even
    in a second genus; it can nevertheless be a cause of the creature. -/
theorem the_source_outside_every_genus_is_not_a_member_of_a_different_genus {E G : Type}
    (c : Aquinas.Prima.Composition E G) (x : E) (belongs : E → G → Prop) (causes : E → Prop)
    (genusPotency : ∀ t, c.species t → c.potential) (pure : ¬ c.potential)
    (restricted : ∀ t, c.principleByReduction t → ¬ c.extendsBeyond t)
    (universal : ∀ t, c.extendsBeyond t) (origin : causes x) :
    causes x ∧ ¬ ∃ a b, belongs x a ∧ c.species b ∧ a ≠ b := by
  have outside := Aquinas.Prima.outside_every_genus c genusPotency pure restricted universal
  exact ⟨origin, fun ⟨_, b, _, hb, _⟩ => (outside b).1 hb⟩

/-- I.4.3 arg. 3 and ad 3. Effect and cause can be called beings when
    the former receives its act of being and the latter is being through
    essence. Predication alone cannot identify their modes of being. -/
theorem participating_and_subsisting_can_ground_a_common_predication_without_univocity {E : Type}
    (g effect : E) (isBeing received essential : E → Prop)
    (source : essential g) (participation : received effect)
    (exclusive : ∀ x, essential x → ¬ received x)
    (one : ∀ x, essential x → isBeing x) (other : ∀ x, received x → isBeing x) :
    isBeing g ∧ isBeing effect ∧ ¬ essential effect ∧ ¬ received g :=
  ⟨one g source, other effect participation, fun h => exclusive effect h participation, exclusive g source⟩

/-- I.4.3 arg. 4 and ad 4. Comparison by sharing a quality among peers
    is symmetric. The derived likeness of an image to its original has
    a direction given by exemplarity. -/
theorem the_image_models_its_original_without_reversing_the_exemplary_order {E Q : Type}
    (image original : E) (quality : E → Q) (copiedFrom : E → E → Prop)
    (copy : copiedFrom image original) (asymmetric : ∀ a b, copiedFrom a b → ¬ copiedFrom b a) :
    (∀ a b, quality a = quality b → quality b = quality a) ∧
    copiedFrom image original ∧ ¬ copiedFrom original image :=
  ⟨fun _ _ eq => eq.symm, copy, asymmetric image original copy⟩

/-- I.4.3 s.c. Genesis speaks of the human image at creation and
    1 John of a promised future likeness. The testimony warrants two
    claims indexed to different conditions. It does not collapse them. -/
theorem created_image_and_promised_likeness_have_distinct_conditions {E : Type}
    (g human : E) (image futureLike : E → E → Prop) (appears : Prop)
    (genesis : image human g) (john : appears → futureLike human g) :
    (∃ x, image x g) ∧ (appears → ∃ x, futureLike x g) :=
  ⟨⟨human, genesis⟩, fun h => ⟨human, john h⟩⟩

/-- I.4.3 co. Two whites agree under one formal account. Unequal degrees
    give an imperfect likeness under exactly that same account. Neither
    case gives the account of the likeness of a creature to God. -/
theorem unequal_intensity_is_compatible_with_one_univocal_quality {E Q : Type}
    (a b c : E) (quality : E → Q) (degree : E → Nat)
    (whiteAB : quality a = quality b) (whiteAC : quality a = quality c)
    (equalAB : degree a = degree b) (paler : degree c < degree a) :
    (quality a = quality b ∧ degree a = degree b) ∧
      (quality a = quality c ∧ degree a ≠ degree c) :=
  ⟨⟨whiteAB, equalAB⟩, ⟨whiteAC, (Nat.ne_of_lt paler).symm⟩⟩

/-- I.4.3 co. Univocal production (as human generation) can preserve
    species. A cause and an effect sharing only a genus have a weaker
    likeness. With no shared genus the analogy of being still has a
    causal foundation. The bridges are metaphysical premises. -/
theorem an_effect_of_a_transcendent_cause_resembles_it_beyond_specific_and_generic_likeness
    {E : Type} (g : E) (creature : E → Prop) (causes resembles species genus : E → E → Prop)
    (first : ∀ x, creature x → causes g x) (formalCausation : ∀ a x, causes a x → resembles x a)
    (outside : ∀ x, creature x → ¬ genus x g) (genericOfSpecific : ∀ x y, species x y → genus x y) :
    ∀ x, creature x → resembles x g ∧ ¬ species x g ∧ ¬ genus x g := by
  have analogy := Aquinas.Prima.creature_resembles_by_analogy E g creature causes resembles genus
    first formalCausation outside
  intro x hx
  obtain ⟨like, nongeneric⟩ := analogy x hx
  exact ⟨like, fun common => nongeneric (genericOfSpecific x g common), nongeneric⟩

end Aquinas.AnalogicalLikeness
