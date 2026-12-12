import Scholasticism.Aquinas.MoralGoodWill

namespace Aquinas.ReasonAndTheMeasureOfWilling

/-- I–II.19.3 arg. 1, co. and ad 1. What is appetible belongs to the will as appetite. Rational apprehension is prior to the willing of an object so presented. An object of universal consideration outside the range of sensible representation distinguishes the ranges. -/
theorem a_sensible_good_can_attract_without_exhausting_the_rationally_proposed_good {Act Good : Type}
    (volition : Act)
    (universalGood : Good)
    (proposed actualObject : Act → Good)
    (fit sensible : Good → Prop)
    (right : Act → Prop)
    (presented : proposed volition = universalGood)
    (beyondSense : ¬ sensible universalGood)
    (rational : ∀ a, actualObject a = proposed a)
    (criterion : ∀ a, right a ↔ fit (actualObject a)) :
    (right volition ↔ fit universalGood) ∧ ¬ (∀ a, sensible (proposed a)) := by
  have verdict := Aquinas.MoralGoodWill.reason_presents_object_to_will proposed actualObject fit right volition rational criterion
  exact ⟨presented ▸ verdict,fun limits => beyondSense (presented ▸ limits volition)⟩

/-- I–II.19.3 arg. 2 and ad 2. Aristotle’s agreement of practical thought with right appetite concerns deliberation about means. Here the desire for the end presupposes right apprehension of the end. The intermediate desire links two dependencies. Irreflexivity distinguishes the neighboring stages. -/
theorem prudence_about_means_can_follow_right_desire_which_itself_presupposes_apprehension_of_the_end {Stage : Type}
    (apprehension appetite deliberation : Stage)
    (requires : Stage → Stage → Prop)
    (endKnown : requires appetite apprehension)
    (means : requires deliberation appetite)
    (irreflexive : ∀ s, ¬ requires s s) :
    appetite ≠ apprehension ∧ deliberation ≠ appetite ∧ (∃ s, requires deliberation s ∧ requires s apprehension) := by
  exact ⟨fun h => irreflexive _ (h ▸ endKnown),fun h => irreflexive _ (h ▸ means),⟨appetite,means,endKnown⟩⟩

/-- I–II.19.3 arg. 3 and ad 3 with I–II.9.1. Will applies intellect to exercise. Intellect moves will by the object it presents. The second relation gives a reason for evaluation by the rational object although will exercises the power of thought. -/
theorem reciprocal_motion_by_will_and_reason_has_two_distinct_explanations {Faculty Good : Type}
    (intellect will : Faculty)
    (candidate : Good)
    (presents : Faculty → Good → Prop)
    (specifies exercises : Faculty → Faculty → Prop)
    (applicable : Faculty → Prop)
    (presentation : presents intellect candidate)
    (byObject : ∀ f g, presents f g → specifies f will)
    (inRange : applicable intellect)
    (byExercise : ∀ f, applicable f → exercises will f)
    (distinct : intellect ≠ will) :
    (specifies intellect will ∧ exercises will intellect) ∧ ¬ (∀ f g, specifies f g → exercises g f → f = g) := by
  have pair := Aquinas.MoralMovers.intellect_specifies_will presents specifies exercises applicable intellect will intellect candidate presentation byObject inRange byExercise
  exact ⟨pair,fun rule => distinct (rule _ _ pair.1 pair.2)⟩

/-- I–II.19.3 s.c. A partisan persistence ungoverned by reason falls under Hilary’s rebuke. His statement restricted to obstinacy does not alone establish the same universal condition for a will never described as obstinate. The response supplies the general premise from the rational object. -/
theorem hilarys_case_of_obstinacy_requires_a_further_premise_to_cover_every_good_will {Volition : Type}
    (partisan other : Volition)
    (obstinate submits immoderate good : Volition → Prop)
    (fixed : obstinate partisan)
    (insubordinate : ¬ submits partisan)
    (hilary : ∀ a, obstinate a → ¬ submits a → immoderate a)
    (standard : ∀ a, good a → ¬ immoderate a)
    (otherCase : ¬ obstinate other) :
    ¬ good partisan ∧ ¬ (∀ a, obstinate a) := by
  have excess := hilary _ fixed insubordinate
  exact ⟨fun h => standard _ h excess,fun all => otherCase (all _)⟩

/-- I–II.19.3 s.c. Even with some actual obstinacy, the maxim applied to that case and the exclusion of excess from goodness do not entail the unrestricted conclusion that every good will submits. -/
theorem a_verdict_about_obstinacy_alone_does_not_govern_every_volition :
    ∃ (obstinate submits immoderate good : Bool → Prop),
      (∃ a, obstinate a) ∧ (∀ a, obstinate a → ¬ submits a → immoderate a) ∧
      (∀ a, good a → ¬ immoderate a) ∧ ¬ (∀ a, good a → submits a) := by
  refine ⟨(· = true), fun _ => False, (· = true), (· = false), ⟨true,rfl⟩, fun _ h _ => h, ?_, ?_⟩
  · intro a h
    subst a
    decide
  · exact fun all => all false rfl

/-- I–II.19.4 arg. 1, co. and ad 1. Under Aquinas’s subordination premise the good will depends on both measures. Uniqueness of the immediate measure actually excludes calling the eternal law a second immediate measure once it has been distinguished from human reason. -/
theorem a_will_can_have_one_immediate_measure_and_a_further_measure_from_which_the_first_derives {Term : Type}
    (will reason eternal : Term)
    (depends proximate : Term → Term → Prop)
    (immediate : proximate will reason)
    (direct : depends will reason)
    (derivation : depends reason eternal)
    (ordered : ∀ x y z, depends x y → depends y z → depends x z)
    (unique : ∀ x y, proximate will x → proximate will y → x = y)
    (distinct : reason ≠ eternal) :
    depends will eternal ∧ ¬ proximate will eternal := by
  have remote := Aquinas.MoralGoodWill.eternal_law_as_remote_measure depends will reason eternal direct derivation ordered
  exact ⟨remote,fun h => distinct (unique _ _ immediate h)⟩

/-- I–II.19.4 arg. 2 and ad 2. Aristotle’s homogeneity condition applies to the proximate measure. A remote measure of another kind is consistent with the immediate measure having the kind of what is measured. -/
theorem a_condition_on_immediate_measures_need_not_hold_of_the_source_of_the_measure {Kind Term : Type}
    (will reason eternal : Term)
    (kind : Term → Kind)
    (immediate remote : Term → Term → Prop)
    (direct : immediate reason will)
    (sameKind : ∀ x y, immediate x y → kind x = kind y)
    (mediated : remote eternal will)
    (different : kind eternal ≠ kind will) :
    kind reason = kind will ∧ ¬ (∀ x y, remote x y → kind x = kind y) := by
  exact ⟨sameKind _ _ direct,fun rule => different (rule _ _ mediated)⟩

/-- I–II.19.4 arg. 3 and ad 3. The derived light of natural reason and superadded revelation are distinct ways the rule can be manifested. Knowing a judgment in either mode can coexist with lack of knowledge of the rule as it is in the divine mind. -/
theorem a_divine_rule_can_be_known_in_its_effect_without_comprehension_of_it_in_god {Judgment : Type}
    (propositionKnown : Judgment)
    (natural revealed accessible comprehended : Judgment → Prop)
    (manifestation : natural propositionKnown ∨ revealed propositionKnown)
    (byNature : ∀ q, natural q → accessible q)
    (byRevelation : ∀ q, revealed q → accessible q)
    (hidden : ¬ comprehended propositionKnown) :
    accessible propositionKnown ∧ ¬ (∀ q, accessible q → comprehended q) := by
  have known := manifestation.elim (byNature _) (byRevelation _)
  exact ⟨known,fun rule => hidden (rule _ known)⟩

/-- I–II.19.4 s.c. Augustine’s extension to deed, speech and desire lets a disordered inward act be measured by the eternal law even where no exterior deed has been done. The exposition distinguishes this premise from the response’s further account of the light of reason. -/
theorem an_unexecuted_desire_can_fall_under_augustines_definition_of_sin {Choice : Type}
    (wish : Choice)
    (desire opposedToLaw sinful externallyDone : Choice → Prop)
    (interior : desire wish)
    (violation : opposedToLaw wish)
    (augustine : ∀ a, desire a → opposedToLaw a → sinful a)
    (unexecuted : ¬ externallyDone wish) :
    sinful wish ∧ ¬ (∀ a, sinful a → externallyDone a) := by
  have fault := augustine _ interior violation
  exact ⟨fault,fun rule => unexecuted (rule _ fault)⟩

end Aquinas.ReasonAndTheMeasureOfWilling
