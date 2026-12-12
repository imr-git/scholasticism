import Scholasticism.Aquinas.TwoGroundsOfOpposition
import Scholasticism.Aquinas.MoralHope

namespace Aquinas.WithdrawalFromADesiredGood

open MoralPassions TwoGroundsOfOpposition

/-- The three irascible comparisons explicitly considered in I-II.23.2.
The order of the pair is immaterial, but the ground must be specified. -/
def partner : Ground → Passion → Option Passion
  | .opposedObjects, .hope => some .fear
  | .opposedObjects, .fear => some .hope
  | .directionAboutOneObject, .hope => some .despair
  | .directionAboutOneObject, .despair => some .hope
  | .directionAboutOneObject, .fear => some .daring
  | .directionAboutOneObject, .daring => some .fear
  | _, _ => none

theorem fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued
    {g : Ground} {a b : Passion} (comparison : AttestedContrast g a b) :
    partner g a = some b ∧ partner g b = some a := by
  induction comparison with
  | hopeAndFear | hopeAndDespair | daringAndFear => exact ⟨rfl,rfl⟩
  | reverse _ ih => exact ⟨ih.2,ih.1⟩

theorem fear_and_despair_are_each_the_unique_attested_contrary_of_hope_on_their_own_ground :
    (∀ b, AttestedContrast .opposedObjects .hope b ↔ b = .fear) ∧
    (∀ b, AttestedContrast .directionAboutOneObject .hope b ↔ b = .despair) ∧
    (Passion.fear ≠ Passion.despair) := by
  have earlier := no_single_partner_can_record_all_the_contraries_aquinas_gives_for_fear
  refine ⟨?_,?_,by decide⟩
  · intro b
    exact ⟨fun h => (Option.some.inj (fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued h).1).symm,
      fun eq => eq ▸ AttestedContrast.hopeAndFear⟩
  · intro b
    exact ⟨fun h => (Option.some.inj (fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued h).1).symm,
      fun eq => eq ▸ earlier.1⟩

/-- Hope at an earlier appraisal is compatible with despair later. The
exclusion applies to one subject, term and estimate at the same time. -/
theorem one_desired_good_can_be_hoped_for_and_later_given_up_when_the_estimate_changes
    {T G : Type} (first last : T) (good : G) (hopes despairs possible : T → G → Prop)
    (approach : ∀ t g, hopes t g → possible t g) (retreat : ∀ t g, despairs t g → ¬ possible t g)
    (start : hopes first good) (stop : despairs last good) :
    (hopes first good ∧ ¬ despairs first good) ∧ (despairs last good ∧ ¬ hopes last good) ∧ first ≠ last := by
  have excludes := MoralHope.despair_recedes_from_the_same_good hopes despairs possible first good approach retreat start
  have afterwards := fun h : hopes last good => retreat last good stop (approach last good h)
  exact ⟨⟨start,excludes⟩,⟨stop,afterwards⟩,fun eq => afterwards (eq ▸ start)⟩

/-- Aquinas explicitly allows the magnitude of the good to exceed the
agent's powers even when no intervening evil prevents access to it. -/
theorem a_good_can_exceed_ones_estimated_power_without_an_intervening_evil
    (power : Nat) :
    ∃ magnitude : Nat, ∃ obstacle : Bool,
      power < magnitude ∧ obstacle = false ∧ ¬ (magnitude ≤ power ∧ obstacle = false) := by
  exact ⟨power+1,false,Nat.lt_succ_self _,rfl,fun h => (Nat.not_le_of_gt (Nat.lt_succ_self power)) h.1⟩

inductive Stance where
  | approaching | withdrawing | atRest
  deriving DecidableEq

/-- When desire persists under an adverse estimate the recession is
a positive determination of appetite. Simple rest has another description. -/
theorem simple_absence_of_hope_also_holds_at_rest_and_does_not_identify_withdrawal :
    let hopes := fun s : Stance => s = .approaching
    let despairs := fun s : Stance => s = .withdrawing
    (∀ s, despairs s → ¬ hopes s) ∧ (∃ s, ¬ hopes s ∧ ¬ despairs s) ∧
      (∃ s, ¬ hopes s ∧ despairs s) := by
  dsimp only
  refine ⟨?_,⟨.atRest,by decide,by decide⟩,⟨.withdrawing,by decide,rfl⟩⟩
  intro s h
  subst s
  decide

theorem goods_outside_desire_are_outside_both_hope_and_despair
    {G : Type} (wanted indifferent : G) (desires hopes withdraws : G → Prop)
    (attracts : ∀ g, hopes g → desires g) (regret : ∀ g, withdraws g → desires g)
    (gaveUp : withdraws wanted) (neutral : ¬ desires indifferent) :
    (withdraws wanted ∧ desires wanted) ∧ (¬ hopes indifferent ∧ ¬ withdraws indifferent) ∧ wanted ≠ indifferent := by
  have still := regret wanted gaveUp
  exact ⟨⟨gaveUp,still⟩,⟨fun h => neutral (attracts indifferent h),fun h => neutral (regret indifferent h)⟩,
    fun eq => neutral (eq ▸ still)⟩

end Aquinas.WithdrawalFromADesiredGood
