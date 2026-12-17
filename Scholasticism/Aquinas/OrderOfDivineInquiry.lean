import Scholasticism.Aquinas.PersonalNames
import Scholasticism.Aquinas.Prologues

namespace Aquinas.OrderOfDivineInquiry

/-- I.7 pr. and I.8.1. The subject is an unlimited act of being which
    conserves existing things. Incircumscription and presence follow by
    different steps, without treating God as a spatial magnitude. -/
theorem the_unreceived_act_that_conserves_every_existing_thing_is_unbounded_and_present {E T : Type}
    (g : E) (receives : E → E → Prop) (limited : E → Prop) (being : E → T → Prop)
    (sustains present : E → E → T → Prop)
    (limitation : ∀ x, limited x → ∃ r, receives r x) (subsists : ∀ r, ¬ receives r g)
    (conservation : ∀ x t, being x t → sustains g x t)
    (contact : ∀ a x t, sustains a x t → present a x t) :
    ¬ limited g ∧ ∀ x t, being x t → present g x t := by
  have noLimit := Aquinas.Prima.subsisting_act_is_unbounded E g receives limited limitation subsists
  have presence := Aquinas.Prima.immediate_conservation_entails_presence E T g being sustains present conservation contact
  exact ⟨noLimit, fun x t h => (presence x t h).2⟩

/-- I.8 pr. A counterexample to reading the suggested connection as a
    rule about unbounded quantitative extension alone. The positive
    ray extends past every natural bound but omits zero. -/
theorem extension_past_each_bound_can_still_omit_a_place :
    ∃ occupied : Nat → Prop, (∀ n, ∃ p, n < p ∧ occupied p) ∧ ¬ (∀ p, occupied p) := by
  refine ⟨fun p => 0 < p, fun n => ⟨n+1, Nat.lt_succ_self n, Nat.zero_lt_succ n⟩, ?_⟩
  exact fun all => Nat.lt_irrefl 0 (all 0)

/-- I.9 pr. What begins or ends changes, and so does a life whose
    duration has successive phases. Apply the immutability argument to
    a life, retaining the enduring subject needed for eternity. -/
theorem enduring_pure_actuality_has_neither_boundary_nor_successive_phases {E F : Type}
    (g : E) (change unrealized : F → Prop) (lives immutable begins ends successive : E → Prop)
    (transition : ∀ f, change f → unrealized f) (pure : ∀ f, ¬ unrealized f)
    (fixed : (¬ ∃ f, change f) → immutable g) (life : lives g)
    (beginChange : ∀ x, begins x → ¬ immutable x) (endChange : ∀ x, ends x → ¬ immutable x)
    (sequence : ∀ x, lives x → successive x → ¬ immutable x) :
    lives g ∧ (¬ begins g ∧ ¬ ends g) ∧ ¬ successive g := by
  have stable := fixed (Aquinas.Prima.pure_act_excludes_every_change F change unrealized transition pure)
  have eternity := Aquinas.Prima.eternity_without_boundary_or_succession E lives immutable begins ends successive
    beginChange endChange sequence
  exact ⟨life, eternity g life stable⟩

/-- I.13 pr. A concept derived from an effect can mediate a true name.
    Failure to comprehend the cause through such a concept restricts
    the manner of naming while preserving reference. -/
theorem knowledge_from_an_effect_can_ground_a_name_reaching_beyond_comprehension {E C N : Type}
    (g x : E) (n : N) (sign : N → C) (ourName : N → Prop) (knownEffect : E → Prop)
    (conceptFrom : C → E → Prop) (refers comprehends : C → E → Prop)
    (ours : ourName n) (known : knownEffect x) (formation : conceptFrom (sign n) x)
    (ascent : ∀ c e, knownEffect e → conceptFrom c e → refers c g)
    (limited : ∀ m, ourName m → ¬ comprehends (sign m) g) :
    ∃ m, ourName m ∧ refers (sign m) g ∧ ¬ comprehends (sign m) g :=
  Aquinas.Prima.a_name_reaches_its_object_through_a_concept E C N g sign refers comprehends ourName
    ⟨n, ours, ascent _ _ known formation⟩ limited

/-- I.14 pr. Understanding and willing remain in their subject. The
    production of an external effect involves a known form and a
    determination of will. Identifying them with the production would
    obscure which object can be known without being made. -/
theorem an_unexecuted_intelligible_account_can_be_known_without_an_external_effect {E T : Type}
    (x : E) (madeAt : E → T → Prop) (intelligible account exemplar : E → Prop)
    (production : ∀ y, exemplar y → ∃ t, madeAt y t) (design : ∀ y t, madeAt y t → exemplar y)
    (knowledge : ∀ y, intelligible y → account y) (possible : intelligible x) (unmade : ∀ t, ¬ madeAt x t) :
    account x ∧ ¬ exemplar x ∧ ¬ ∃ t, madeAt x t := by
  have casesOfIdeas := Aquinas.Prima.cognitive_idea_extends_beyond_production E T madeAt intelligible account
    exemplar production design knowledge
  exact ⟨(casesOfIdeas.2 x possible unmade).1, (casesOfIdeas.2 x possible unmade).2,
    fun ⟨t, made⟩ => unmade t made⟩

/-- I.14 pr. Power to produce is considered under its reference to
    an external effect. For an actual effect the known ratio, volition
    and the realized work have distinguishable roles in the inference. -/
theorem a_productive_operation_uses_a_known_and_willed_account {E F : Type}
    (x : E) (effect : E → Prop) (plan : E → F) (produces chosen : F → E → Prop) (known : F → Prop)
    (art : ∀ y, effect y → known (plan y)) (decision : ∀ y, effect y → chosen (plan y) y)
    (execution : ∀ f y, known f → chosen f y → produces f y) (realized : effect x) :
    ∃ f, known f ∧ chosen f x ∧ produces f x :=
  Aquinas.Prima.productive_knowledge_requires_determination_by_will E F effect plan produces chosen known
    art decision execution x realized

/-- I.14 and I.16 prologues. The object of knowledge as affirmed must
    be true. A false proposition may itself be known to be false, a
    different object for the knower's assent. -/
theorem knowing_that_an_assertion_is_false_does_not_require_knowing_its_content_as_true {P : Type}
    (p : P) (denial : P → P) (trueOf known : P → Prop)
    (factive : ∀ q, known q → trueOf q) (negation : ∀ q, trueOf (denial q) ↔ ¬ trueOf q)
    (discerned : known (denial p)) : trueOf (denial p) ∧ ¬ known p ∧ denial p ≠ p := by
  have t := factive _ discerned
  have f := (negation p).mp t
  exact ⟨t, fun h => f (factive p h), fun eq => f (eq ▸ t)⟩

/-- I.14 and I.18 prologues. An act of understanding is a witness to
    an operation immanent in the one understanding. This supplies the
    middle term for the attribution of life. -/
theorem the_subject_of_an_immanent_act_of_understanding_is_living {E F : Type}
    (g : E) (intellection : F) (understands operation intrinsic : F → E → Prop) (alive : E → Prop)
    (act : understands intellection g) (immanence : ∀ a x, understands a x → operation a x ∧ intrinsic a x)
    (criterion : ∀ x, alive x ↔ ∃ a, operation a x ∧ intrinsic a x) :
    alive g ∧ ∃ a, understands a g ∧ intrinsic a g := by
  have witness := immanence _ _ act
  have life := Aquinas.Prima.life_and_an_intrinsic_source_of_operation E F g operation intrinsic alive
    ⟨intellection, witness⟩ criterion
  exact ⟨life.1, intellection, act, witness.2⟩

/-- I.20 pr. Human appetite supplies the comparison for the inquiry.
    Extending the account of love as directed to good need not extend
    the passive reception proper to our passions to each willing subject. -/
theorem sharing_the_object_of_love_does_not_transmit_the_passive_mode_of_human_appetite :
    ∃ (loves : Bool → Unit → Prop) (passive : Bool → Prop),
      (∀ s, loves s ()) ∧ passive false ∧ ¬ passive true := by
  exact ⟨fun _ _ => True, fun s => s = false, fun _ => True.intro, rfl, by decide⟩

/-- I.22 pr. A willed order to an end falls under intellect and will.
    The account is in intellect through intentional causation; will is
    directed to the end for the sake of which the order is intended. -/
theorem providential_order_connects_a_known_plan_to_a_willed_end {E F G : Type}
    (order : E) (plan : E → F) (endOf : E → G) (good created : E → Prop)
    (known : F → Prop) (willed : G → Prop) (goodOrder : good order)
    (causality : ∀ x, good x → created x) (design : ∀ x, created x → known (plan x))
    (intention : ∀ x, created x → willed (endOf x)) :
    known (plan order) ∧ willed (endOf order) := by
  have pair := Aquinas.Prima.order_to_an_end_preexists_in_the_divine_intellect E F order plan good created
    known goodOrder causality design
  exact ⟨pair.2, intention order pair.1⟩

/-- I.22 pr. Universal providence and the treatment of human salvation
    have unequal scopes. An irrational creature suffices to disprove
    the converse inclusion for the topics as here specified. -/
theorem providence_can_include_subjects_outside_the_special_inquiry_about_human_salvation {E : Type}
    (x : E) (creature human providedFor salvationTopic : E → Prop) (created : creature x)
    (nonhuman : ¬ human x) (universal : ∀ y, creature y → providedFor y)
    (restricted : ∀ y, salvationTopic y → human y) :
    providedFor x ∧ ¬ salvationTopic x :=
  ⟨universal x created, fun h => nonhuman (restricted x h)⟩

/-- I.27 pr. The revealed generation bears oppositely directed relations
    of origin. Derive the distinction through them in the shared essence,
    as an example of the textual order procession, relation, persons. -/
theorem personal_distinction_by_an_opposition_of_origin_preserves_one_essence {E F : Type}
    (father son : E) (essence : E → F) (generates opposite : E → E → Prop)
    (generation : generates father son) (direction : ∀ a b, generates a b → opposite a b)
    (irreflexive : ∀ a, ¬ opposite a a) (unity : essence father = essence son) :
    opposite father son ∧ father ≠ son ∧ essence father = essence son := by
  have opposition := direction _ _ generation
  exact ⟨opposition, Aquinas.Prima.opposed_relations_distinguish_without_dividing_essence E F
    father son essence opposite opposition irreflexive unity⟩

/-- I.34 pr. Father and Son name opposed termini of this same
    generation. The converse relation supplies the filial account
    already present in discussing the Father. It does not supply every
    predicate about the Word or Image. -/
theorem the_filial_correlative_is_already_given_with_a_paternal_origin {E : Type}
    (father son : E) (begets begottenBy : E → E → Prop) (principle : E → Prop)
    (generation : begets father son) (relative : ∀ a b, begottenBy a b ↔ begets b a)
    (meaning : ∀ a, principle a ↔ ∃ b, begets a b) :
    principle father ∧ ∃ s, begottenBy s father :=
  ⟨Aquinas.Prima.the_father_is_a_principle_of_personal_origin E father son (fun s f => begets f s) principle generation meaning,
    son, (relative _ _).mpr generation⟩

/-- I.14 pr. The terminus of understanding and willing remains in the
    one acting. Power can be considered with respect to a work whose
    terminus is external. Nothing here counts real constituents in God. -/
theorem an_operation_terminating_externally_has_a_different_description_from_an_immanent_act {A E : Type}
    (intellection volition work : A) (agent recipient : E) (terminus : A → E)
    (understanding : terminus intellection = agent) (willing : terminus volition = agent)
    (producing : terminus work = recipient) (external : recipient ≠ agent) :
    terminus intellection = terminus volition ∧ work ≠ intellection ∧ work ≠ volition := by
  have away : terminus work ≠ agent := fun same => external (producing.symm.trans same)
  exact ⟨understanding.trans willing.symm, fun eq => away (eq ▸ understanding), fun eq => away (eq ▸ willing)⟩

/-- I.20 pr. and I.20.1. Joy in a present good and desire for an absent
    good supply a prior object of love in the human comparison. This
    explains why love is treated before particular acts of appetite. -/
theorem desire_or_joy_witnesses_the_love_presupposed_in_the_human_comparison {G : Type}
    (desired enjoyed loved : G → Prop) (exercise : ∃ g, desired g ∨ enjoyed g)
    (absentGood : ∀ g, desired g → loved g) (presentGood : ∀ g, enjoyed g → loved g) :
    ¬ (∀ g, ¬ loved g) := by
  obtain ⟨g, love⟩ := Aquinas.Prima.desire_and_joy_presuppose_love G desired enjoyed loved exercise absentGood presentGood
  exact fun none => none g love

/-- I.27 pr. Apply the general prologue's account of a beginner twice.
    Proceeding, relational opposition and personal distinction are in
    an order of explanation. No duration of a divine person occurs in
    the ordering. -/
theorem dependencies_of_a_beginner_place_procession_before_the_distinction_of_persons {T R : Type}
    (origin relation persons : T) (reader : R) (stage : T → Nat) (novice instructed : R → Prop)
    (needs : R → T → T → Prop) (beginning : novice reader) (office : ∀ r, novice r → instructed r)
    (originFirst : needs reader origin relation) (relationFirst : needs reader relation persons)
    (adequacy : ∀ r a b, instructed r → needs r a b → stage a < stage b) :
    stage origin < stage relation ∧ stage relation < stage persons ∧ stage origin < stage persons := by
  have teaching := Aquinas.Prologues.instruction_for_beginners_requires_an_order_they_can_follow (T := T) (R := R)
  have first := (teaching origin relation reader stage novice instructed needs beginning office originFirst adequacy).2.1
  have second := (teaching relation persons reader stage novice instructed needs beginning office relationFirst adequacy).2.1
  exact ⟨first, second, Nat.lt_trans first second⟩

end Aquinas.OrderOfDivineInquiry
