import Scholasticism.Aquinas.MoralDesire
import Scholasticism.Aquinas.RationalChoice

namespace Aquinas.TheFoodDesiredAndTheReasonForDesiringIt

/-- I-II.30.3 arg. 1, ad 1. The object can stay fixed while the mode of
inclination differs. Food sought on sight also supplies a natural need. -/
theorem a_naturally_needed_food_can_be_desired_through_a_distinct_perceptual_act
    {G Act : Type} (food : G) (natural sensory : Act) (target : Act → G)
    (dependsOnPerception : Act → Prop) (required : G → Prop)
    (need : required food) (first : target natural = food) (second : target sensory = food)
    (unperceived : ¬ dependsOnPerception natural) (perceived : dependsOnPerception sensory) :
    natural ≠ sensory ∧ target natural = target sensory ∧ required (target sensory) := by
  exact ⟨fun same => unperceived (same.symm ▸ perceived), first.trans second.symm, second ▸ need⟩

/-- I-II.30.3 s.c., co. Two people can share the natural need for food
and differ about a further good imagined as fitting. Learning that one
wants it does not allow it to be entered among the needs of all. -/
theorem a_common_need_can_be_shared_while_a_deliberated_preference_is_personal
    {P G : Type} (one other : P) (food extra : G) (required envisages desires : P → G → Prop)
    (common : ∀ p, required p food) (appeal : envisages one extra) (addition : ¬ required one extra)
    (moved : ∀ p g, envisages p g → desires p g) (indifferent : ¬ desires other extra) :
    (∃ g, desires one g ∧ ¬ required one g) ∧ food ≠ extra ∧ one ≠ other ∧ required other food := by
  have beyond := Aquinas.MoralDesire.appetite_can_exceed_natural_requirements
    envisages desires required one extra appeal addition moved
  exact ⟨beyond, fun eq => addition (eq ▸ common one),
    fun eq => indifferent (eq ▸ moved one extra appeal), common other⟩

/-- I-II.30.3 arg. 2, ad 2. Two encounters with one dish can differ
as simple recognition of a fitting food and deliberative appraisal.
This distinction in what moves the appetite cannot be recovered from
the material dish alone. -/
theorem the_object_alone_does_not_determine_whether_an_appraisal_was_deliberative
    {Act G : Type} (hunger preference : Act) (target : Act → G) (deliberates : Act → Prop)
    (sameDish : target hunger = target preference) (immediate : ¬ deliberates hunger)
    (considered : deliberates preference) :
    hunger ≠ preference ∧ ¬ ∃ rule : G → Prop, ∀ a, deliberates a ↔ rule (target a) := by
  refine ⟨fun eq => immediate (eq.symm ▸ considered), ?_⟩
  rintro ⟨rule, classifies⟩
  exact immediate ((classifies hunger).mpr (sameDish.symm ▸ (classifies preference).mp considered))

/-- I-II.30.3 arg. 3, ad 3. A universal judgment can move sensitive
appetite via a particular presentation. I.81.3 allows the resulting
urge to be felt even where consent to act is withheld. -/
theorem deliberation_can_move_a_sensitive_urge_without_transferring_the_urge_to_the_will
    {U I A : Type} (judgment : U) (image : I) (urge : A) (accepted : U → Prop)
    (applied : U → I → Prop) (presented : I → Prop) (stirs : I → A → Prop)
    (felt consented enacted : A → Prop) (principle : accepted judgment)
    (caseOf : applied judgment image) (particular : ∀ u i, accepted u → applied u i → presented i)
    (moves : stirs image urge) (affection : ∀ i a, presented i → stirs i a → felt a)
    (refusal : ¬ consented urge) (voluntary : ∀ a, enacted a → consented a) :
    presented image ∧ felt urge ∧ ¬ enacted urge := by
  have rep := particular judgment image principle caseOf
  exact ⟨rep, Aquinas.Prima.sensitive_urge_alone_does_not_command_human_action
    A urge felt enacted consented (affection image urge rep moves) refusal voluntary⟩

/-- I-II.30.3 ad 3. Particular reason compares intentions attached to
individuals. If one of two particular goods is absent, the pursuit of
that one requires the interior representation distinguished in I.78.4. -/
theorem comparing_two_particular_goods_can_direct_appetite_to_one_that_is_currently_absent
    {P G : Type} (p : P) (absent nearby : G) (compares : P → G → G → Prop)
    (pursues present represented retains : P → G → Prop)
    (actual : compares p absent nearby) (favors : ∀ x a b, compares x a b → pursues x a)
    (distant : ¬ present p absent) (guide : ∀ x g, pursues x g → represented x g)
    (absentImage : ∀ x g, represented x g → ¬ present x g → retains x g)
    (close : present p nearby) :
    pursues p absent ∧ retains p absent ∧ absent ≠ nearby := by
  have search := favors p absent nearby actual
  have memory := Aquinas.Prima.pursuing_an_absent_object_requires_more_than_current_sensation
    P G p absent pursues present represented retains search distant guide absentImage
  exact ⟨search, memory, fun eq => distant (eq.symm ▸ close)⟩

end Aquinas.TheFoodDesiredAndTheReasonForDesiringIt
