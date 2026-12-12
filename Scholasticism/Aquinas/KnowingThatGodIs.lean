import Scholasticism.Aquinas.Existence
import Scholasticism.Aquinas.SacredDoctrine

namespace Aquinas.KnowingThatGodIs

/-- I.2.1 ad 1. Two descriptions can have the same referent while the
    learner recognizes it only under the first description. Aquinas's
    example is the approaching person who is in fact Peter. -/
theorem recognizing_the_approaching_person_can_leave_peters_identity_unknown :
    ∃ (referent : Bool → Unit) (recognizes : Bool → Prop),
      referent true = referent false ∧ recognizes true ∧ ¬ recognizes false :=
  ⟨fun _ => (), fun d => d = true, rfl, rfl, Bool.noConfusion⟩

/-- I.2.1 arg. 2 and ad 2. Even if everyone understands the expression,
    existence in an understanding does not entail actual instantiation.
    The model is a logical objection to this step, not a claim about God. -/
theorem grasping_a_description_does_not_itself_supply_an_instance :
    ∃ (grasped instantiated : Bool → Prop),
      (∀ d, grasped d) ∧ (∃ d, grasped d ∧ ¬ instantiated d) ∧ (∃ d, instantiated d) :=
  ⟨fun _ => True, fun d => d = true, fun _ => True.intro, ⟨false, True.intro, Bool.noConfusion⟩, ⟨true, rfl⟩⟩

/-- I.2.1 arg. 3 and ad 3. A denial that anything is true cannot itself
    be true on that denial. Nothing in this argument identifies an instance
    of truth with the first truth as such. -/
theorem the_denial_of_all_truth_leaves_a_further_question_about_first_truth {P : Type}
    (denial : P) (trueOf : P → Prop) (denialTrue : (¬ ∃ p, trueOf p) → trueOf denial) :
    (∃ p, trueOf p) ∧ ¬ (trueOf denial ∧ ¬ ∃ p, trueOf p) := by
  have someTruth : ∃ p, trueOf p := Classical.byContradiction (fun none => none ⟨denial, denialTrue none⟩)
  exact ⟨someTruth, fun ⟨_, missing⟩ => missing someTruth⟩

/-- I.2.1 s.c. The Psalm supplies a hearer able to entertain the denial.
    Aquinas's criterion excludes such a case for a principle immediately
    evident to every hearer. -/
theorem the_psalmists_example_rules_out_universal_evidence_to_hearers {H P : Type}
    (fool : H) (p : P) (evident denies : H → P → Prop) (psalm : denies fool p)
    (firstPrinciple : ∀ h x, evident h x → ¬ denies h x) :
    ¬ ∀ h, evident h p := fun all => firstPrinciple fool p (all fool) psalm

/-- I.2.2 arg. 1 and ad 1. A preamble demonstrable to one person may be
    received on faith by another who cannot grasp its demonstration. -/
theorem demonstration_and_faith_can_give_two_learners_access_to_one_preamble {H P : Type}
    (scholar learner : H) (p : P) (demonstrates receives knowsByProof : H → P → Prop)
    (proof : demonstrates scholar p) (science : ∀ h x, demonstrates h x → knowsByProof h x)
    (unable : ¬ knowsByProof learner p) (believes : receives learner p) :
    (∃ h, knowsByProof h p) ∧ (∃ h, receives h p ∧ ¬ knowsByProof h p) ∧ scholar ≠ learner :=
  ⟨⟨scholar, science scholar p proof⟩, ⟨learner, believes, unable⟩, fun eq => unable (eq ▸ science scholar p proof)⟩

/-- I.2.2 s.c. Romans 1 speaks of invisible things understood through the
    things made. The premise that such knowledge presupposes grasping that
    its subject exists is the bridge Aquinas explicitly supplies. -/
theorem understanding_a_divine_attribute_through_effects_requires_an_existential_judgment {E A : Type}
    (made : E → Prop) (understood : E → A → Prop) (learnsExistence : E → Prop)
    (paul : ∃ e a, made e ∧ understood e a) (prior : ∀ e a, understood e a → learnsExistence e) :
    ∃ e, made e ∧ learnsExistence e := by
  obtain ⟨e, a, hm, ha⟩ := paul
  exact ⟨e, hm, prior e a ha⟩

/-- I.2.2 ad 2 and 3. The effect identifies the cause under a description
    sufficient for an existential judgment. Disproportion can block a
    perfect knowledge of the cause while leaving that judgment intact. -/
theorem a_disproportionate_effect_can_identify_an_existing_cause_without_comprehension {E : Type}
    (effect : E) (existsNow proper comprehended : E → Prop) (causes : E → E → Prop)
    (observed : existsNow effect) (depends : existsNow effect → ∃ c, causes c effect)
    (priority : ∀ c, causes c effect → existsNow c) (meaning : ∀ c, causes c effect → proper c)
    (disproportion : ∀ c, proper c → ¬ comprehended c) :
    ∃ c, existsNow c ∧ proper c ∧ ¬ comprehended c := by
  obtain ⟨c, existsC, named⟩ := Aquinas.Prima.proper_cause_from_effect existsNow causes proper effect
    observed depends priority meaning
  exact ⟨c, existsC, named, disproportion c named⟩

/-- I.2.3 s.c. Taking the speaker's declaration in Exodus as true gives
    an existential affirmation about the speaker identified in the text. -/
theorem the_speakers_self_attribution_in_exodus_supplies_a_revealed_premise {S : Type}
    (speaker god : S) (claimsToBe existsInReality : S → Prop) (identity : speaker = god)
    (declaration : claimsToBe speaker) (authority : ∀ s, s = god → claimsToBe s → existsInReality s) :
    ∃ s, s = god ∧ existsInReality s := ⟨speaker, identity, authority _ identity declaration⟩

/-- I.2.3 arg. 1 and ad 1. Augustine's condition on permitting an evil
    requires the power to draw good from it. In a case satisfying the
    condition, the presence of the evil does not violate the condition. -/
theorem permission_of_an_evil_can_satisfy_the_condition_of_good_providence {E G : Type}
    (evil : E → Prop) (good : G → Prop) (permitted : E → Prop) (canDraw : E → G → Prop)
    (caseOfEvil : ∃ e, evil e ∧ permitted e)
    (providence : ∀ e, permitted e → evil e → ∃ g, good g ∧ canDraw e g) :
    (∃ e g, evil e ∧ permitted e ∧ good g ∧ canDraw e g) ∧
      ¬ ∃ e, evil e ∧ permitted e ∧ ¬ ∃ g, good g ∧ canDraw e g := by
  obtain ⟨e, he, hp⟩ := caseOfEvil
  obtain ⟨g, hg, hd⟩ := providence e hp he
  exact ⟨⟨e, g, he, hp, hg, hd⟩, fun ⟨x, hx, px, missing⟩ => missing (providence x px hx)⟩

/-- I.2.3 arg. 2 and ad 2. A proximate explanation in nature or choice
    can remain in force when the proximate agent in turn depends upon a
    higher cause. Each dependency in this conclusion is explicit. -/
theorem a_natural_or_voluntary_cause_can_itself_depend_on_a_first_principle {A E : Type}
    (nature choice first : A) (event act : E) (explains : A → E → Prop) (depends : A → A → Prop)
    (natural : explains nature event) (voluntary : explains choice act)
    (direction : depends nature first) (mutableWill : depends choice first)
    (order : ∀ x y, depends x y → x ≠ y) :
    (∃ a, explains a event ∧ depends a first ∧ a ≠ first) ∧
      (∃ a, explains a act ∧ depends a first ∧ a ≠ first) :=
  ⟨⟨nature, natural, direction, order _ _ direction⟩, ⟨choice, voluntary, mutableWill, order _ _ mutableWill⟩⟩

/-- I.2.3, third way. Each of two beings is absent at a time. Alternating
    which being exists leaves no time empty and separates the two quantifier orders. -/
theorem individual_lapses_leave_open_the_absence_of_a_common_empty_time :
    ∃ existsAt : Bool → Bool → Prop, (∀ x, ∃ t, ¬ existsAt x t) ∧
      (∀ t, ∃ x, existsAt x t) := by
  refine ⟨fun x t => x = t, ?_, fun t => ⟨t, rfl⟩⟩
  intro x
  cases x
  · exact ⟨true, Bool.noConfusion⟩
  · exact ⟨false, Bool.noConfusion⟩

/-- I.2.3, fourth way. Strict degrees exist in a scale with no greatest
    member. A metaphysical premise about participation must carry the step
    from a real comparison to an attained supreme exemplar. -/
theorem degrees_alone_do_not_supply_a_maximum :
    (∃ a b : Nat, a < b) ∧ ¬ ∃ m : Nat, ∀ x, x ≤ m :=
  ⟨⟨0, 1, by decide⟩, fun ⟨m, upper⟩ => Nat.not_succ_le_self m (upper (m+1))⟩

/-- I.2.3, fifth way. If each process has its own director, direction of
    every process separately holds while no director of the whole exists. -/
theorem a_director_for_each_process_does_not_entail_one_director_of_all :
    ∃ directs : Bool → Bool → Prop, (∀ p, ∃ d, directs d p) ∧ ¬ ∃ d, ∀ p, directs d p := by
  refine ⟨fun d p => d = p, fun p => ⟨p, rfl⟩, ?_⟩
  rintro ⟨d, all⟩
  exact Bool.noConfusion ((all false).symm.trans (all true))

/-- I.2.1 ad 3. Even evident truth in general leaves open the learner's
    recognition of a particular proposition about the first truth. -/
theorem evident_truth_in_general_need_not_make_first_truth_evident :
    ∃ (carriesTruth evident : Bool → Prop), (∃ p, carriesTruth p ∧ evident p) ∧
      carriesTruth true ∧ ¬ evident true :=
  ⟨fun _ => True, fun p => p = false, ⟨false, True.intro, rfl⟩, True.intro, Bool.noConfusion⟩

/-- I.2.3 arg. 1. The inference from evil is formally valid on its disputed
    exclusion premise. Distinguish the validity of the objection from the
    theological warrant that the reply contests. -/
theorem observed_evil_excludes_infinite_good_given_the_objectors_opposition {E : Type}
    (evil : E → Prop) (infiniteGood : Prop) (observed : ∃ e, evil e)
    (excludes : infiniteGood → ∀ e, ¬ evil e) : ¬ infiniteGood := by
  obtain ⟨e, he⟩ := observed
  exact fun h => excludes h e he

/-- I.2.3 ad 2. Apply the first-dependency argument to a natural and to a
    voluntary occurrence. The identification of their termini uses an
    explicit uniqueness premise. -/
theorem identifying_the_first_principles_of_two_causal_series_requires_unity {E : Type}
    (higher : E → E → Prop) (nature choice event act : E)
    (natural : higher nature event) (voluntary : higher choice act) (order : WellFounded higher)
    (oneFirst : ∀ a b, (¬ ∃ p, higher p a) → (¬ ∃ p, higher p b) → a = b) :
    ∃ first, Aquinas.Prima.InSeries higher first event ∧ Aquinas.Prima.InSeries higher first act ∧
      ¬ ∃ p, higher p first := by
  obtain ⟨a, _, atEvent, rootA⟩ := Aquinas.Prima.first_way higher event ⟨nature, natural⟩ order
  obtain ⟨b, _, atAct, rootB⟩ := Aquinas.Prima.first_way higher act ⟨choice, voluntary⟩ order
  exact ⟨a, atEvent, (oneFirst a b rootA rootB).symm ▸ atAct, rootA⟩

/-- I.2 prologue. The subject theorem of I.1.7 is compatible with distinct
    treatments of the rational creature's course and of Christ as its way.
    Their inclusion uses Aquinas's revealed and teleological premises. -/
theorem treating_god_as_subject_includes_the_course_and_its_way {T : Type}
    (god course christ : T) (studied related subject : T → Prop) (aspect : T → T → Prop)
    (scope : ∀ t, studied t → t = god ∨ related t) (selfAspect : aspect god god)
    (reference : ∀ t, related t → aspect t god)
    (criterion : ∀ a, (∀ t, studied t → aspect t a) → subject a)
    (orderedToGod : related course) (wayToGod : related christ)
    (plan : ∀ t, related t → studied t) :
    subject god ∧ studied course ∧ studied christ :=
  ⟨Aquinas.SacredDoctrine.god_is_subject god studied related aspect subject scope selfAspect reference criterion,
   plan course orderedToGod, plan christ wayToGod⟩

end Aquinas.KnowingThatGodIs
