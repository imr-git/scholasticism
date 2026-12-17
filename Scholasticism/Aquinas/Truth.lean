import Scholasticism.Aquinas.Knowledge

namespace Aquinas.Prima

/-- ST I.15.1. An idea as an exemplar. -/
theorem an_intentional_work_has_an_exemplar
    (E F : Type)
    (world : E)
    (intentional : E → Prop)
    (inMind resembles : E → F → Prop)
    (creation : intentional world)
    (design : ∀ x, intentional x → ∃ f, inMind x f)
    (intention : ∀ x f, intentional x → inMind x f → resembles x f)
    : ∃ f, inMind world f ∧ resembles world f := by
  obtain ⟨f, conceived⟩ := design world creation
  exact ⟨f, conceived, intention world f creation conceived⟩

/-- ST I.15.2. Many intelligible accounts of one essence. -/
theorem plural_exemplars_from_distinct_modes_of_imitation
    (E F : Type)
    (a b : E)
    (mode : E → F)
    (ideaOf : F → E → Prop)
    (different : mode a ≠ mode b)
    (exemplar : ∀ x, ideaOf (mode x) x)
    : ∃ f g, f ≠ g ∧ ideaOf f a ∧ ideaOf g b := ⟨mode a, mode b, different, exemplar a, exemplar b⟩

/-- ST I.15.3. The idea as exemplar and as intelligible account. -/
theorem cognitive_idea_extends_beyond_production
    (E T : Type)
    (madeAt : E → T → Prop)
    (intelligible hasAccount hasExemplar : E → Prop)
    (production : ∀ x, hasExemplar x → ∃ t, madeAt x t)
    (design : ∀ x t, madeAt x t → hasExemplar x)
    (knowledge : ∀ x, intelligible x → hasAccount x)
    : (∀ x t, madeAt x t → hasExemplar x) ∧ (∀ x, intelligible x → (∀ t, ¬ madeAt x t) → hasAccount x ∧ ¬ hasExemplar x) := by
  refine ⟨design, ?_⟩
  intro x intelligibleObject absent
  refine ⟨knowledge x intelligibleObject, ?_⟩
  intro model
  obtain ⟨t, h⟩ := production x model
  exact absent t h

/-- ST I.16.1. Truth in an intellect and in its work. -/
theorem truth_of_a_work_through_its_principal_intellect
    (E F : Type)
    (work : E)
    (maker spectator : F)
    (originates : E → F → Prop)
    (conforms : E → F → Prop)
    (trueRelative : E → F → Prop)
    (art : originates work maker)
    (measure : ∀ x i, originates x i → conforms x i → trueRelative x i)
    (achieved : conforms work maker)
    (observer : ¬ originates work spectator)
    : trueRelative work maker ∧ ¬ originates work spectator := ⟨measure work maker art achieved, observer⟩

/-- ST I.16.2. Truth known as truth in judgment. -/
theorem judgment_can_recognize_its_conformity
    (E : Type)
    (judger sensor : E)
    (composes compares recognizes : E → Prop)
    (judgment : composes judger)
    (comparison : ∀ x, composes x → compares x)
    (reflexivity : ∀ x, recognizes x ↔ compares x)
    (mereSensation : ¬ compares sensor)
    : recognizes judger ∧ ¬ recognizes sensor := ⟨(reflexivity judger).mpr (comparison judger judgment), fun r => mereSensation ((reflexivity sensor).mp r)⟩

/-- ST I.16.3. Truth as being in relation to knowledge. -/
theorem truth_and_being_are_convertible
    (E : Type)
    (being knowable trueOfThing : E → Prop)
    (intelligibility : ∀ x, being x ↔ knowable x)
    (account : ∀ x, trueOfThing x ↔ knowable x)
    : ∀ x, being x ↔ trueOfThing x := fun x => (intelligibility x).trans (account x).symm

/-- ST I.16.4. Order of the true and the good. -/
theorem priority_of_truth_relative_to_appetite
    (E : Type)
    (truth good knowledge appetite : E)
    (correlates : E → E → Prop)
    (prior : E → E → Prop)
    (intellect : correlates truth knowledge)
    (desire : correlates good appetite)
    (cognitionFirst : prior knowledge appetite)
    (order : ∀ a b x y, correlates a x → correlates b y → prior x y → prior a b)
    : prior truth good := order truth good knowledge appetite intellect desire cognitionFirst

/-- ST I.16.5. The divine intellect as first truth. -/
theorem the_first_truth_measures_other_being
    (E : Type)
    (god divineBeing understanding : E)
    (measures : E → E → Prop)
    (ownBeing : god = divineBeing)
    (intellect : divineBeing = understanding)
    (cause : ∀ x, x ≠ god → measures understanding x)
    : god = understanding ∧ (∀ x, x ≠ god → measures god x) := by
  have equal := ownBeing.trans intellect
  exact ⟨equal, fun x other => equal.symm ▸ cause x other⟩

/-- ST I.16.6. The one measure and the many measured truths. -/
theorem many_created_judgments_one_divine_measure
    (E F : Type)
    (model : F)
    (first second : E)
    (judgedBy : E → F → Prop)
    (createdJudgment : E → Prop)
    (plurality : first ≠ second)
    (knowledge : createdJudgment first ∧ createdJudgment second)
    (measure : ∀ x, createdJudgment x → judgedBy x model)
    : first ≠ second ∧ judgedBy first model ∧ judgedBy second model := ⟨plurality, measure first knowledge.1, measure second knowledge.2⟩

/-- ST I.16.7. Eternal truth and an eternal knower. -/
theorem eternal_truth_belongs_to_the_eternal_intellect
    (E F : Type)
    (god : E)
    (truthOf : F → E)
    (eternalTruth : F → Prop)
    (eternalMind : E → Prop)
    (subject : ∀ f, eternalTruth f → eternalMind (truthOf f))
    (unique : ∀ x, eternalMind x → x = god)
    : ∀ f, eternalTruth f → truthOf f = god := fun f h => unique (truthOf f) (subject f h)

/-- ST I.16.8. How a judgment can cease to be true. -/
theorem conformity_and_the_two_sources_of_variation
    (T E : Type)
    (earlier later : T)
    (appraisal reality : T → E)
    (initialAgreement : appraisal earlier = reality earlier)
    (opinionFixed : appraisal earlier = appraisal later)
    (changedObject : reality earlier ≠ reality later)
    : appraisal later ≠ reality later := fun agreement => changedObject (initialAgreement.symm.trans (opinionFixed.trans agreement))

/-- ST I.17.1. Falsity relative to a perceiver. -/
theorem an_object_may_occasion_a_false_judgment
    (E F : Type)
    (object : E)
    (appearance nature : E → F)
    (observerJudges : E → F)
    (misleading : E → Prop)
    (seems : appearance object ≠ nature object)
    (uptake : observerJudges object = appearance object)
    (classification : ∀ x, observerJudges x ≠ nature x → misleading x)
    : observerJudges object ≠ nature object ∧ misleading object := by
  have error : observerJudges object ≠ nature object := fun right => seems (uptake.symm.trans right)
  exact ⟨error, classification object error⟩

/-- ST I.17.2. When sensation errs about its proper object. -/
theorem sensory_error_and_the_proper_object
    (E : Type)
    (proper healthy faithful error : E → Prop)
    (direct : ∀ x, proper x → healthy x → faithful x)
    (mismatch : ∀ x, error x → ¬ faithful x)
    : ∀ x, proper x → error x → ¬ healthy x := fun x h e well => mismatch x e (direct x h well)

/-- ST I.17.3. Error through composition. -/
theorem false_composition_can_follow_simple_apprehension
    (E F : Type)
    (thing : E)
    (feature : F)
    (grasped : E → Prop)
    (attributed holds : E → F → Prop)
    (falseJudgment : E → F → Prop)
    (apprehension : grasped thing)
    (predication : attributed thing feature)
    (absent : ¬ holds thing feature)
    (judgment : ∀ x f, attributed x f → ¬ holds x f → falseJudgment x f)
    : grasped thing ∧ falseJudgment thing feature := ⟨apprehension, judgment thing feature predication absent⟩

/-- ST I.17.4. True and false as contraries. -/
theorem falsity_requires_a_positive_apprehension
    (E : Type)
    (apprehends agrees : E → Prop)
    (noJudgment : ∃ x, ¬ apprehends x)
    : (∀ x, (apprehends x ∧ ¬ agrees x) → ¬ (apprehends x ∧ agrees x)) ∧ (∃ x, ¬ (apprehends x ∧ agrees x) ∧ ¬ (apprehends x ∧ ¬ agrees x)) := by
  obtain ⟨x, none⟩ := noJudgment
  exact ⟨fun _ wrong correct => wrong.2 correct.2, ⟨x, fun h => none h.1, fun h => none h.1⟩⟩

end Aquinas.Prima
