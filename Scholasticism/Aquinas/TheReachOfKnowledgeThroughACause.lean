import Scholasticism.Aquinas.KnowingATriangleAndComprehendingGod

namespace Aquinas.Prima

/-- ST I. 12.8, arg. 1 Gregory and the knowledge of the saints. -/
theorem knowing_the_omniscient_one_does_not_transfer_each_known_truth_without_a_disclosure_rule
    (Person Kind : Type)
    (god blessed : Person)
    (knows : Person → Kind → Prop)
    (sees : Person → Person → Prop)
    (sight : sees blessed god)
    (omniscience : ∀ k, knows god k)
    (transfer : ∀ p q k, sees p q → knows q k → knows p k)
    : ∀ k, knows blessed k := fun k => transfer _ _ _ sight (omniscience k)

/-- ST I. 12.8, arg. 2 A mirror containing possible things. -/
theorem the_mirror_objection_needs_every_content_of_a_seen_mirror_to_be_disclosed_to_this_seer
    (Kind : Type)
    (mirror : Kind)
    (possible : Kind → Prop)
    (containedIn : Kind → Kind → Prop)
    (sees : Kind → Prop)
    (objectSeen : sees mirror)
    (reflectsAll : ∀ k, possible k → containedIn k mirror)
    (transfer : ∀ k m, sees m → containedIn k m → sees k)
    : ∀ k, possible k → sees k := fun k p => transfer _ _ objectSeen (reflectsAll _ p)

/-- ST I. 12.8, arg. 3 Greater and lesser intelligibles. -/
theorem the_aristotelian_lesser_object_argument_concludes_a_capacity_for_each_effect
    (Kind : Type)
    (god : Kind)
    (effect understands canUnderstand : Kind → Prop)
    (lesser : Kind → Kind → Prop)
    (vision : understands god)
    (order : ∀ k, effect k → lesser k god)
    (maxim : ∀ k m, understands m → lesser k m → canUnderstand k)
    : ∀ k, effect k → canUnderstand k := fun k e => maxim _ _ vision (order _ e)

/-- ST I. 12.8, arg. 4 Does beatitude require knowing everything?. -/
theorem the_desire_argument_needs_every_possible_item_to_belong_to_what_must_be_known_for_rest
    (Kind : Type)
    (relevant trueItem known : Kind → Prop)
    (happy : Prop)
    (blessed : happy)
    (rest : ∀ k, happy → relevant k → known k)
    (unrestricted : ∀ k, trueItem k → relevant k)
    : ∀ k, trueItem k → known k := fun k t => rest _ blessed (unrestricted _ t)

/-- ST I. 12.8, s. c. A lower angel can learn. -/
theorem the_lower_angels_prior_ignorance_is_a_counterexample_to_universal_omniscience_in_vision
    (Person Kind : Type)
    (lower : Person)
    (lesson : Kind)
    (seesGod : Person → Prop)
    (knows : Person → Kind → Prop)
    (vision : seesGod lower)
    (ignorance : ¬ knows lower lesson)
    : ¬ (∀ p, seesGod p → (∀ k, knows p k)) := fun all => ignorance (all lower vision lesson)

/-- ST I. 12.8, co. The reach of knowledge in a cause. -/
theorem finite_light_and_the_exhaustion_of_a_causal_power_together_leave_a_possible_effect_unseen
    (Person Kind : Type)
    (created comprehends unlimited : Person → Prop)
    (possible : Kind → Prop)
    (sees : Person → Kind → Prop)
    (finite : ∀ p, created p → ¬ unlimited p)
    (adequate : ∀ p, comprehends p → unlimited p)
    (allEffects : ∀ p, (∀ k, possible k → sees p k) → comprehends p)
    : ∀ p, created p → (∃ k, possible k ∧ ¬ sees p k) := all_possible_effects_would_comprehend_power Person Kind created comprehends possible sees allEffects (vision_falls_short_of_comprehension Person created comprehends unlimited finite adequate)

/-- ST I. 12.8, ad 1 What Gregory’s question establishes on Aquinas’s reading. -/
theorem the_completeness_of_the_object_and_the_limits_of_the_seer_have_different_quantifiers
    (Kind : Type)
    (hidden : Kind)
    (present knowableThrough seen : Kind → Prop)
    (object : ∀ k, present k → knowableThrough k)
    (caseWitness : present hidden ∧ ¬ seen hidden)
    : (∃ k, knowableThrough k ∧ ¬ seen k) ∧ ¬ (∀ k, present k → seen k) := ⟨⟨hidden,object _ caseWitness.1,caseWitness.2⟩,fun all => caseWitness.2 (all _ caseWitness.1)⟩

/-- ST I. 12.8, ad 2 How much of a mirror is seen. -/
theorem seeing_a_mirror_incompletely_allows_an_unseen_content_when_exhaustiveness_requires_comprehension
    (Kind : Type)
    (appears seen : Kind → Prop)
    (seesMirror comprehendsMirror : Prop)
    (incompleteView : seesMirror ∧ ¬ comprehendsMirror)
    (coverage : (∀ k, appears k → seen k) → comprehendsMirror)
    : seesMirror ∧ ¬ (∀ k, appears k → seen k) := ⟨incompleteView.1,fun all => incompleteView.2 (coverage all)⟩

/-- ST I. 12.8, ad 3 A comparison between two acts of seeing. -/
theorem different_sets_of_effects_can_be_seen_despite_identity_of_the_greater_object
    (Person Kind : Type)
    (first second : Person)
    (further : Kind)
    (seesGod : Person → Prop)
    (seesEffect : Person → Kind → Prop)
    (common : seesGod first ∧ seesGod second)
    (inclusion : ∀ k, seesEffect first k → seesEffect second k)
    (additional : seesEffect second further ∧ ¬ seesEffect first further)
    : (∀ k, seesEffect first k → seesEffect second k) ∧ ¬ (∀ k, seesEffect second k → seesEffect first k) ∧ seesGod first ∧ seesGod second := ⟨inclusion,fun all => additional.2 (all _ additional.1),common⟩

/-- ST I. 12.8, ad 4 What the blessed need to know. -/
theorem knowing_each_truth_required_for_beatitude_is_compatible_with_ignorance_of_a_further_contingency
    (Person Kind : Type)
    (god hidden : Kind)
    (p : Person)
    (elect : Person → Prop)
    (required : Kind → Prop)
    (knows : Person → Kind → Prop)
    (containedIn : Kind → Kind → Prop)
    (vision : ∀ x, elect x → knows x god)
    (order : ∀ k, required k → containedIn k god)
    (disclosure : ∀ x k, elect x → knows x god → containedIn k god → knows x k)
    (blessed : elect p)
    (ignorance : ¬ knows p hidden)
    : (∀ k, required k → knows p k) ∧ ¬ required hidden := by have h := Lombard.knowing_the_trinity_covers_each_beatific_truth_on_the_reported_schools_assumption_about_their_order god elect required knows containedIn vision order disclosure; exact ⟨fun k => h _ k blessed,fun r => ignorance (h _ _ blessed r)⟩

end Aquinas.Prima
