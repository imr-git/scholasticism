import Scholasticism.Lombard.SimplicityArguments
import Scholasticism.Aquinas.TheSpeciesAndTheIndividualInASeparateSubstance

namespace Aquinas.Prima

/-- ST I. 50.5, arg. 1 Damascene on immortality by grace. -/
theorem immortality_received_as_a_gift_excludes_natural_incorruptibility_only_with_an_exclusive_sense_of_gift
    (Kind : Type)
    (angel : Kind)
    (gift intrinsicallyCorruptible naturallyIncorruptible : Kind → Prop)
    (damascene : gift angel)
    (exclusivity : ∀ x, gift x → intrinsicallyCorruptible x)
    (contrast : ∀ x, intrinsicallyCorruptible x → ¬ naturallyIncorruptible x)
    : intrinsicallyCorruptible angel ∧ ¬ naturallyIncorruptible angel := by
  have c := exclusivity _ damascene
  exact ⟨c,contrast _ c⟩

/-- ST I. 50.5, arg. 2 Who is addressed in the Timaeus. -/
theorem the_demiurges_speech_supports_natural_dissolubility_of_an_angel_only_if_the_angel_belongs_to_its_addressees
    (Kind : Type)
    (angel : Kind)
    (addressed dissoluble preserved : Kind → Prop)
    (identification : addressed angel)
    (speech : ∀ x, addressed x → dissoluble x ∧ preserved x)
    : (dissoluble angel ∧ preserved angel) ∧ ¬ (∀ x, preserved x → ¬ dissoluble x) := by
  have h := speech _ identification
  exact ⟨h,fun all => all _ h.2 h.1⟩

/-- ST I. 50.5, arg. 3 Gregory on the sustaining hand. -/
theorem ceasing_without_conservation_implies_intrinsic_corruptibility_only_under_a_further_rule
    (Kind : Type)
    (angel : Kind)
    (created wouldLapse corruptible : Kind → Prop)
    (creation : created angel)
    (dependence : ∀ x, created x → wouldLapse x)
    (inference : ∀ x, wouldLapse x → corruptible x)
    : wouldLapse angel ∧ corruptible angel := by
  have h := dependence _ creation
  exact ⟨h,inference _ h⟩

/-- ST I. 50.5, s. c. What the contrary authority predicates. -/
theorem the_indefectible_life_of_the_first_minds_in_dionysius_is_received_from_the_good
    (Kind : Type)
    (angel : Kind)
    (intellectual receivesLife diesNaturally : Kind → Prop)
    (order : intellectual angel)
    (source : ∀ x, intellectual x → receivesLife x ∧ ¬ diesNaturally x)
    : (receivesLife angel ∧ ¬ diesNaturally angel) ∧ ¬ (∀ x, receivesLife x → diesNaturally x) := by
  have h := source _ order
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 50.5, co. Roundness and the bronze ring. -/
theorem the_circle_keeps_roundness_as_a_circle_while_the_bronze_can_survive_the_loss_of_its_round_shape
    (Kind : Type)
    (earlier later : Kind)
    (bronze circle round : Kind → Prop)
    (original : bronze earlier ∧ circle earlier)
    (survives : bronze later ∧ ¬ round later)
    (account : ∀ t, circle t → round t)
    : ((bronze earlier ∧ round earlier) ∧ (bronze later ∧ ¬ circle later)) ∧ earlier ≠ later := by
  have r := account _ original.2
  exact ⟨⟨⟨original.1,r⟩,survives.1,fun c => survives.2 (account _ c)⟩,fun e => survives.2 (e ▸ r)⟩

/-- ST I. 50.5, co. The proposed natural route to corruption. -/
theorem a_subsistent_angelic_form_has_no_material_subject_from_which_its_form_could_be_separated
    (Kind : Type)
    (spirit : Kind)
    (angel corruptible losesForm material dependent : Kind → Prop)
    (subject : angel spirit)
    (origin : dependent spirit)
    (corruption : ∀ x, corruptible x → losesForm x)
    (separation : ∀ x, losesForm x → material x)
    (subsists : ∀ x, angel x → ¬ material x)
    : (dependent spirit ∧ ¬ corruptible spirit) ∧ ¬ (∀ x, dependent x → corruptible x) := by
  have no := a_subsisting_form_is_naturally_incorruptible Kind angel corruptible losesForm material corruption separation subsists spirit subject
  exact ⟨⟨origin,no⟩,fun rule => no (rule _ origin)⟩

/-- ST I. 50.5, co. The further sign from intellectual activity. -/
theorem the_timelessness_of_an_intelligible_object_supports_the_sign_from_operation_only_with_a_bridge_to_the_agents_mode_of_being
    (Person Kind : Type)
    (mind : Person)
    (truth : Kind)
    (timeless : Kind → Prop)
    (apprehends aboveTimeInAct : Person → Kind → Prop)
    (intrinsicDecay : Person → Prop)
    (objective : timeless truth)
    (exercise : apprehends mind truth)
    (specification : ∀ x q, timeless q → apprehends x q → aboveTimeInAct x q)
    (substantial : ∀ x q, aboveTimeInAct x q → ¬ intrinsicDecay x)
    : aboveTimeInAct mind truth ∧ ¬ intrinsicDecay mind := by
  have sign := specification _ _ objective exercise
  exact ⟨sign,substantial _ _ sign⟩

/-- ST I. 50.5, ad 1 Augustine’s example of a change called death. -/
theorem preservation_of_life_during_a_change_of_moral_state_distinguishes_enduring_life_from_perfect_immutability
    (Kind : Type)
    (soul : Kind)
    (livesOn changesAffection perfectlyImmutable : Kind → Prop)
    (life : livesOn soul)
    (change : changesAffection soul)
    (immutability : ∀ x, perfectlyImmutable x → ¬ changesAffection x)
    : (∃ x, livesOn x ∧ ¬ perfectlyImmutable x) ∧ ¬ (∀ x, livesOn x → perfectlyImmutable x) := by
  have witness := Lombard.an_immortal_soul_in_one_sense_can_still_change_in_affection soul livesOn changesAffection perfectlyImmutable life change immutability
  obtain ⟨x,alive,no⟩ := witness
  exact ⟨⟨x,alive,no⟩,fun all => no (all _ alive)⟩

/-- ST I. 50.5, ad 2 Plato’s generated gods and Aquinas’s selected case. -/
theorem a_heavenly_body_preserved_by_the_creators_will_does_not_establish_intrinsic_dissolubility_of_an_angel
    (Kind : Type)
    (star other angel : Kind)
    (addressed revolving christsAngel : Kind → Prop)
    (visible : addressed star ∧ revolving star)
    (traditional : addressed other ∧ ¬ revolving other)
    (angelic : christsAngel angel ∧ ¬ revolving angel)
    (classification : ¬ christsAngel star)
    : (star ≠ other ∧ star ≠ angel) ∧ (¬ (∀ x, addressed x → revolving x) ∧ ¬ (∀ x, addressed x → christsAngel x)) := by
  exact ⟨⟨fun e => traditional.2 (e ▸ visible.2),fun e => classification (e ▸ angelic.1)⟩,fun all => traditional.2 (all _ traditional.1),fun all => classification (all _ visible.1)⟩

/-- ST I. 50.5, ad 3 What would happen if a first cause withdrew its support. -/
theorem dependence_on_continued_causation_and_the_absence_of_an_internal_principle_of_dissolution_are_compatible
    (Person Kind : Type)
    (angel : Person)
    (sustained existsAt : Person → Kind → Prop)
    (contrary materialPotency intrinsicallyCorruptible : Person → Prop)
    (conservation : ∀ t, existsAt angel t → sustained angel t)
    (matter : ¬ contrary angel ∧ ¬ materialPotency angel)
    (analysis : ∀ x, intrinsicallyCorruptible x → contrary x ∨ materialPotency x)
    : (∀ t, ¬ sustained angel t → ¬ existsAt angel t) ∧ ¬ intrinsicallyCorruptible angel := by
  refine ⟨fun t no h => no (conservation _ h),?_⟩
  intro c
  exact (analysis _ c).elim matter.1 matter.2

end Aquinas.Prima
