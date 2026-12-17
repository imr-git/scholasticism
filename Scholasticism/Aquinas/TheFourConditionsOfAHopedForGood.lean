import Scholasticism.Aquinas.MoralHope
import Scholasticism.Aquinas.DesireHopeAndTheReturnToRest

namespace Aquinas.TheFourConditionsOfAHopedForGood

/-- Classify the object as presented to the subject. The classification
specifies the object to which a movement of hope can extend. -/
inductive Mark where
  | good | future | difficult | attainable
  deriving DecidableEq

def fitsHope (profile : Mark → Bool) : Prop := ∀ mark, profile mark = true

/-- Removing any one mark admits a profile excluded by the entire
description. In particular a good lacking only difficulty still meets
the other three tests. -/
theorem each_condition_removes_objects_that_the_other_three_conditions_would_admit
    (missing : Mark) :
    ∃ profile : Mark → Bool, (∀ k, k ≠ missing → profile k = true) ∧
      profile missing = false ∧ ¬ fitsHope profile := by
  let p := fun k : Mark => decide (k ≠ missing)
  have excluded : p missing = false := by simp [p]
  refine ⟨p,fun k different => by simp [p, different],excluded,?_⟩
  intro complete
  have actual := complete missing
  simp [p] at actual

/-- I-II.25.1 keeps arduous goods within the wider range of desire.
Taking a shared material object does not make the two acts coextensive. -/
theorem desire_and_hope_can_share_a_prize_while_only_desire_reaches_the_easy_good
    {G : Type} (desired hoped difficult futureGood possible : G → Prop) (prize easy : G)
    (goal : hoped prize) (wanted : desired easy) (easyGood : futureGood easy ∧ ¬ difficult easy)
    (marks : ∀ g, hoped g → futureGood g ∧ difficult g ∧ possible g)
    (priorDesire : ∀ g, hoped g → desired g) :
    (desired prize ∧ hoped prize) ∧ (desired easy ∧ ¬ hoped easy) ∧
      (∃ g, futureGood g ∧ difficult g) ∧ ¬ (∀ g, futureGood g → difficult g) := by
  have rangeOfGood := DesireHopeAndTheReturnToRest.the_range_of_simple_good_includes_arduous_goods_and_can_exceed_their_range
    futureGood difficult prize easy (marks prize goal).1 (marks prize goal).2.1 easyGood.1 easyGood.2
  have exception := MoralHope.hope_is_narrower_than_desire desired hoped difficult futureGood possible
    easy marks wanted easyGood.2
  exact ⟨⟨priorDesire prize goal,goal⟩,exception,rangeOfGood.2.1,rangeOfGood.2.2.1⟩

/-- Two lists can use a word in the same salient cases and nevertheless
give their words different extensions outside that restricted range. -/
theorem the_shared_place_of_desire_and_hope_in_two_lists_does_not_make_the_passions_identical :
    ∃ salient desired hoped : Bool → Prop,
      (∃ g, salient g ∧ hoped g) ∧ (∀ g, salient g → (desired g ↔ hoped g)) ∧
      (∀ g, hoped g → desired g) ∧ ¬ (∀ g, desired g → hoped g) := by
  exact ⟨fun g => g = true,fun _ => True,fun g => g = true,by decide⟩

/-- The argument from distinct faculties requires assignments of acts to
faculties and the principle that acts of one species belong to one faculty. -/
theorem the_two_faculty_assignments_exclude_identity_of_species_under_a_common_classification
    {Act Power Species : Type} (hope desire : Act) (irascible concupiscible : Power)
    (kind : Act → Species) (faculty : Act → Power)
    (h : faculty hope = irascible) (d : faculty desire = concupiscible)
    (distinct : irascible ≠ concupiscible)
    (common : ∀ a b, kind a = kind b → faculty a = faculty b) : kind hope ≠ kind desire := by
  intro same
  exact distinct (h.symm.trans ((common hope desire same).trans d))

/-- The power in another can be acknowledged while help for this
particular person is not expected. No antecedent asserts that the
person is really beyond help. This models Cajetan's distinction. -/
theorem believing_a_helper_able_does_not_entail_expecting_his_help_for_oneself :
    ∃ (canHelp expectsHelp desires hopes : Bool → Prop),
      (∀ p, canHelp p ∧ desires p) ∧ (∀ p, hopes p ↔ (desires p ∧ expectsHelp p)) ∧
      (hopes true ∧ ¬ hopes false) ∧ ¬ (∀ p, canHelp p → expectsHelp p) := by
  exact ⟨fun _ => True,fun p => p = true,fun _ => True,fun p => p = true,by decide⟩

/-- The person can misjudge what the circumstances allow. Aquinas's
last reply excludes movement toward what the person judges unattainable.
Success has a further condition even where the judgment is favorable. -/
theorem an_estimate_of_attainability_guides_pursuit_without_ensuring_attainment
    {T : Type} (ambitious resigned : T) (desires judgesPossible pursues obtains : T → Prop)
    (shared : desires ambitious ∧ desires resigned) (begins : pursues ambitious ∧ ¬ obtains ambitious)
    (givesUp : ¬ judgesPossible resigned) (condition : ∀ t, pursues t → judgesPossible t) :
    (desires resigned ∧ ¬ pursues resigned) ∧ (judgesPossible ambitious ∧ ¬ obtains ambitious) ∧
      ¬ (∀ t, judgesPossible t → obtains t) := by
  have estimate := condition ambitious begins.1
  exact ⟨⟨shared.2,fun h => givesUp (condition resigned h)⟩,⟨estimate,begins.2⟩,
    fun all => begins.2 (all ambitious estimate)⟩

end Aquinas.TheFourConditionsOfAHopedForGood
