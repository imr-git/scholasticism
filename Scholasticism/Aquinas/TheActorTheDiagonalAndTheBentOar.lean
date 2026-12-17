import Mathlib.Data.Nat.Prime.Basic
import Scholasticism.Aquinas.SocratesSittingAndTheTwoWaysAJudgmentChanges

namespace Aquinas.Prima

/-- ST I. 17.1, arg. 1 Augustine’s challenge returns. -/
theorem the_identification_of_being_with_truth_would_leave_no_false_existent_in_the_same_respect
    (Kind : Type)
    (existing genuine falseAsSuch : Kind → Prop)
    (proposal : ∀ x, existing x → genuine x)
    (conflict : ∀ x, falseAsSuch x → ¬ genuine x)
    : ¬ (∃ x, existing x ∧ falseAsSuch x) := reasons_rejoinder_exposes_the_cost_of_identifying_every_existent_with_a_true_item Kind existing genuine falseAsSuch proposal conflict

/-- ST I. 17.1, arg. 2 Does the appearance itself deceive?. -/
theorem lack_of_an_intention_to_mislead_excludes_lying_but_leaves_an_unintended_error_possible
    (Kind : Type)
    (appearance : Kind)
    (intendsError lies occasionsMistake : Kind → Prop)
    (inanimate : ¬ intendsError appearance)
    (lying : ∀ x, lies x → intendsError x)
    (mistake : occasionsMistake appearance)
    : ¬ lies appearance ∧ ¬ (∀ x, occasionsMistake x → intendsError x) := ⟨fun h => inanimate (lying _ h),fun h => inanimate (h _ mistake)⟩

/-- ST I. 17.1, arg. 3 A natural thing and its divine measure. -/
theorem imitation_of_the_divine_measure_excludes_falsity_only_under_that_comparison
    (Kind : Type)
    (natural imitates trueForSource falseForSource : Kind → Prop)
    (creation : ∀ x, natural x → imitates x)
    (criterion : ∀ x, imitates x → trueForSource x)
    (conflict : ∀ x, trueForSource x → ¬ falseForSource x)
    : ∀ x, natural x → ¬ falseForSource x := fun x h => conflict _ (criterion _ (creation _ h))

/-- ST I. 17.1, s. c. Augustine’s true body and false unity. -/
theorem a_body_can_be_one_in_a_respect_while_failing_the_indivisibility_of_the_first_unity
    (Kind : Type)
    (bodyItem : Kind)
    (trueBody hasUnity indivisible hasParts : Kind → Prop)
    (body : trueBody bodyItem ∧ hasUnity bodyItem ∧ hasParts bodyItem)
    (indivisibility : ∀ x, hasParts x → ¬ indivisible x)
    : trueBody bodyItem ∧ hasUnity bodyItem ∧ ¬ indivisible bodyItem := ⟨body.1,body.2.1,indivisibility _ body.2.2⟩

/-- ST I. 17.1, co. A work measured by its maker, a natural thing estimated by an observer. -/
theorem a_failed_design_and_a_false_estimate_have_different_explanatory_subjects
    (Kind : Type)
    (artifact naturalThing : Kind)
    (realizesStandard trueUnderSource misestimated : Kind → Prop)
    (cases : ¬ realizesStandard artifact ∧ realizesStandard naturalThing ∧ misestimated naturalThing)
    (standard : ∀ x, trueUnderSource x ↔ realizesStandard x)
    : ¬ trueUnderSource artifact ∧ trueUnderSource naturalThing ∧ misestimated naturalThing := ⟨fun h => cases.1 ((standard _).1 h),(standard _).2 cases.2.1,cases.2.2⟩

/-- ST I. 17.1, co. The psalm on falsehood and John on doing truth. -/
theorem the_truth_of_a_life_and_the_falsehood_of_a_fault_compare_action_with_a_norm
    (Kind : Type)
    (disordered upright : Kind)
    (actualDeed dueOrder comesToLight : Kind → Prop)
    (deeds : actualDeed disordered ∧ ¬ dueOrder disordered ∧ dueOrder upright)
    (john : ∀ x, dueOrder x → comesToLight x)
    : (actualDeed disordered ∧ ¬ dueOrder disordered) ∧ comesToLight upright := ⟨⟨deeds.1,deeds.2.1⟩,john _ deeds.2.2⟩

/-- ST I. 17.1, co. The square’s diagonal. -/
theorem a_square_diagonal_has_no_measure_in_common_with_its_side_expressed_by_a_reduced_integer_ratio
    (m n : Nat)
    (reduced : Nat.Coprime m n)
    : m * m ≠ 2 * (n * n) := by
  intro h
  have hmSq : 2 ∣ m * m := ⟨n*n,h⟩
  have hm : 2 ∣ m := (Nat.prime_two.dvd_mul.mp hmSq).elim id id
  obtain ⟨k,hk⟩ := hm
  have hnSq : 2 ∣ n * n := ⟨k*k,by rw [hk] at h; nlinarith⟩
  have hn : 2 ∣ n := (Nat.prime_two.dvd_mul.mp hnSq).elim id id
  have both := Nat.dvd_gcd (show 2 ∣ m from ⟨k,hk⟩) hn
  rw [reduced] at both
  exact (by decide : ¬ 2 ∣ 1) both

/-- ST I. 17.1, co. Tin mistaken for silver and gall for honey. -/
theorem tin_or_gall_can_occasion_a_false_opinion_without_being_the_thing_it_appears_to_be
    (Person Kind : Type)
    (tin : Person)
    (silver : Kind)
    (appearance nature judgmentOf : Person → Kind)
    (misleading : Person → Prop)
    (surface : appearance tin = silver)
    (substance : nature tin ≠ silver)
    (response : judgmentOf tin = appearance tin)
    (criterion : ∀ x, judgmentOf x ≠ nature x → misleading x)
    : judgmentOf tin ≠ nature tin ∧ misleading tin := by
  have h : appearance tin ≠ nature tin := fun e => substance (e.symm.trans surface)
  exact an_object_may_occasion_a_false_judgment Person Kind tin appearance nature judgmentOf misleading h response criterion

/-- ST I. 17.1, ad 1 The actor playing Hector. -/
theorem roscius_is_truly_an_actor_and_a_false_hector_on_account_of_distinct_predications
    (Kind : Type)
    (roscius hector : Kind)
    (depicts : Kind → Kind → Prop)
    (genuineActor : Kind → Prop)
    (performance : depicts roscius hector ∧ roscius ≠ hector)
    (craft : ∀ a c, depicts a c → genuineActor a)
    : genuineActor roscius ∧ depicts roscius hector ∧ roscius ≠ hector := ⟨craft _ _ performance.1,performance⟩

/-- ST I. 17.1, ad 2 The occasion of error. -/
theorem an_unintended_resemblance_can_occasion_an_error_when_taken_as_proof_of_identity
    (Person Kind : Type)
    (first second : Person)
    (visibleFeature : Person → Kind)
    (resemblance : visibleFeature first = visibleFeature second)
    (difference : first ≠ second)
    : ¬ (∀ x y, visibleFeature x = visibleFeature y → x = y) := fun h => difference (h _ _ resemblance)

/-- ST I. 17.1, ad 3 Two intellects, two relations. -/
theorem truth_in_relation_to_the_divine_intellect_does_not_guarantee_the_accuracy_of_a_finite_observer
    (Kind : Type)
    (objectItem : Kind)
    (conforming misestimated : Kind → Prop)
    (caseThing : conforming objectItem ∧ misestimated objectItem)
    : ¬ (∀ x, conforming x → ¬ misestimated x) := fun h => h _ caseThing.1 caseThing.2

/-- ST I. 17.1, ad 4 The special reply to the contrary. -/
theorem an_imperfect_likeness_is_insufficient_for_the_usual_disposition_to_mislead
    (Kind : Type)
    (copyItem : Kind)
    (fallsShort usuallyMisleads falseByAppearance : Kind → Prop)
    (recognized : fallsShort copyItem ∧ ¬ usuallyMisleads copyItem)
    (scope : ∀ x, falseByAppearance x → usuallyMisleads x)
    : fallsShort copyItem ∧ ¬ falseByAppearance copyItem := ⟨recognized.1,fun h => recognized.2 (scope _ h)⟩

end Aquinas.Prima
