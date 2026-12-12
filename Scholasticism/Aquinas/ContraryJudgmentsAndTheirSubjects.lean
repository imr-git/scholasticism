import Scholasticism.Aquinas.ProperSensiblesAndFallibleDefinitions

namespace Aquinas.Prima

/-- ST I. 17.4, arg. 1 Does false merely negate true?. -/
theorem simple_negation_and_a_false_judgment_have_different_subject_requirements
    (Kind : Type)
    (unjudged : Kind)
    (hasJudgment trueAssessment falseAssessment : Kind → Prop)
    (silent : ¬ hasJudgment unjudged)
    (grounding : ∀ x, trueAssessment x → hasJudgment x)
    (falseGround : ∀ x, falseAssessment x → hasJudgment x)
    : ¬ trueAssessment unjudged ∧ ¬ falseAssessment unjudged := ⟨fun h => silent (grounding _ h),fun h => silent (falseGround _ h)⟩

/-- ST I. 17.4, arg. 2 Is one contrary in its contrary?. -/
theorem an_actor_can_bear_a_true_and_a_false_description_under_different_respects
    (Kind : Type)
    (actor hector : Kind)
    (portrays : Kind → Kind → Prop)
    (trueActor : Kind → Prop)
    (role : portrays actor hector ∧ actor ≠ hector)
    (craft : ∀ x y, portrays x y → trueActor x)
    : trueActor actor ∧ portrays actor hector ∧ actor ≠ hector := roscius_is_truly_an_actor_and_a_false_hector_on_account_of_distinct_predications Kind actor hector portrays trueActor role craft

/-- ST I. 17.4, arg. 3 Jeremiah’s lie and Augustine on contrary natures. -/
theorem the_gloss_on_jeremiah_supplies_an_idolatrous_opinion_without_an_essence_opposed_to_god
    (Kind : Type)
    (idol : Kind)
    (signifiesFalseWorship opposedByOpinion contraryNature : Kind → Prop)
    (gloss : signifiesFalseWorship idol)
    (worship : ∀ x, signifiesFalseWorship x → opposedByOpinion x)
    (augustine : ∀ x, ¬ contraryNature x)
    : opposedByOpinion idol ∧ ¬ (∀ x, opposedByOpinion x → contraryNature x) := by
  have h := worship _ gloss
  exact ⟨h,fun transfer => augustine _ (transfer _ h)⟩

/-- ST I. 17.4, s. c. Aristotle’s comparison of judgments. -/
theorem contrary_opinions_can_judge_one_and_the_same_subject_in_opposite_ways
    (Kind : Type)
    (subjectItem : Kind)
    (good bad : Kind → Prop)
    (caseGood : good subjectItem)
    (exclusion : ∀ x, bad x → ¬ good x)
    : ¬ (¬ good subjectItem) ∧ ¬ bad subjectItem := ⟨fun h => h caseGood,fun h => exclusion _ h caseGood⟩

/-- ST I. 17.4, co. Not seeing, blindness and a contrary color. -/
theorem negation_privation_and_a_positive_contrary_impose_different_conditions_on_the_subject
    (Kind : Type)
    (stone animal darkObject : Kind)
    (sees naturallySighted black colored : Kind → Prop)
    (stoneCase : ¬ sees stone ∧ ¬ naturallySighted stone)
    (deprivation : naturallySighted animal ∧ ¬ sees animal)
    (colorCase : black darkObject)
    (genus : ∀ x, black x → colored x)
    : (¬ sees stone ∧ ¬ (naturallySighted stone ∧ ¬ sees stone)) ∧ (naturallySighted animal ∧ ¬ sees animal) ∧ black darkObject ∧ colored darkObject := ⟨⟨stoneCase.1,fun h => stoneCase.2 h.1⟩,deprivation,colorCase,genus _ colorCase⟩

/-- ST I. 17.4, co. What is positive in falsehood?. -/
theorem agreement_and_disagreement_require_a_positive_apprehension_but_an_unjudged_case_has_neither
    (Kind : Type)
    (apprehends agrees : Kind → Prop)
    (unjudged : ∃ x, ¬ apprehends x)
    : (∀ x, (apprehends x ∧ ¬ agrees x) → ¬ (apprehends x ∧ agrees x)) ∧ (∃ x, ¬ (apprehends x ∧ agrees x) ∧ ¬ (apprehends x ∧ ¬ agrees x)) := falsity_requires_a_positive_apprehension Kind apprehends agrees unjudged

/-- ST I. 17.4, ad 1 The good is good and its denial. -/
theorem an_actual_affirmation_and_an_actual_denial_can_conflict_about_one_fully_specified_attribute
    (Kind : Type)
    (thing : Kind)
    (holds trueAffirmation falseDenial : Kind → Prop)
    (fact : holds thing)
    (affirmation : ∀ x, trueAffirmation x ↔ holds x)
    (denial : ∀ x, falseDenial x ↔ holds x)
    : trueAffirmation thing ∧ falseDenial thing := ⟨(affirmation _).2 fact,(denial _).2 fact⟩

/-- ST I. 17.4, ad 2 What falsehood is founded on. -/
theorem a_false_judgment_presupposes_a_real_subject_without_presupposing_the_opposite_true_judgment
    (Kind : Type)
    (act : Kind)
    (actual trueThing falseJudgment trueJudgment : Kind → Prop)
    (mistake : falseJudgment act)
    (bearer : ∀ x, falseJudgment x → actual x)
    (truthOfThing : ∀ x, actual x → trueThing x)
    (contrary : ∀ x, falseJudgment x → ¬ trueJudgment x)
    : actual act ∧ trueThing act ∧ ¬ trueJudgment act := ⟨bearer _ mistake,truthOfThing _ (bearer _ mistake),contrary _ mistake⟩

/-- ST I. 17.4, ad 3 The subject in which rival opinions occur. -/
theorem false_worship_opposes_the_true_human_judgment_of_unity_without_introducing_falsity_into_the_divine_intellect
    (Person Kind : Type)
    (human god : Person)
    (idolClaim : Kind)
    (assents : Person → Kind → Prop)
    (falseClaim : Kind → Prop)
    (worship : assents human idolClaim ∧ falseClaim idolClaim)
    (infallible : ∀ p, assents god p → ¬ falseClaim p)
    : assents human idolClaim ∧ ¬ assents god idolClaim ∧ human ≠ god := by
  have g : ¬ assents god idolClaim := fun h => infallible _ h worship.2
  exact ⟨worship.1,g,fun e => g (e ▸ worship.1)⟩

end Aquinas.Prima
