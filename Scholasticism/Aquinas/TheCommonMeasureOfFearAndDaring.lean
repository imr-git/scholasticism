import Scholasticism.Aquinas.MoralPassionOrder
import Scholasticism.Aquinas.MoralVirtueSpecies

namespace Aquinas.TheCommonMeasureOfFearAndDaring

open MoralPassions

/-- The four examples are indexed by the practical matter picked out in
I–II.60.4. The next article further divides kinds of object. -/
inductive PracticalMatter where
  | attractionOrAversion | seriousDanger | arduousGood | injuryReceived
  deriving DecidableEq

def matter : Passion → PracticalMatter
  | .love | .desire | .joy | .hatred | .aversion | .sorrow => .attractionOrAversion
  | .fear | .daring => .seriousDanger
  | .hope | .despair => .arduousGood
  | .anger => .injuryReceived

/-- A common remote starting point and end may be granted for the whole
comparison. They do not identify the proper matters of fear and hope. -/
theorem a_remote_principle_and_end_common_to_all_the_passions_leave_distinct_practical_matters
    {B E : Type} (beginning : Passion → B) (endOf : Passion → E)
    (commonStart : ∀ p q, beginning p = beginning q) (commonEnd : ∀ p q, endOf p = endOf q) :
    (beginning .fear = beginning .hope ∧ endOf .fear = endOf .hope) ∧
    matter .fear ≠ matter .hope ∧ ¬ (∀ p q, beginning p = beginning q → endOf p = endOf q → matter p = matter q) :=
  ⟨⟨commonStart _ _,commonEnd _ _⟩,by decide,fun h => (by decide : matter .fear ≠ matter .hope)
    (h _ _ (commonStart _ _) (commonEnd _ _))⟩

/-- All paired contraries in the earlier classification share a practical
matter in this division. Fear and daring therefore have the same governor
under any rule specifying a governor from that matter. -/
theorem the_mean_governing_fear_and_daring_also_respects_the_earlier_pairs_of_contraries
    {V : Type} (governs : PracticalMatter → V) :
    (Passion.fear ≠ .daring ∧ governs (matter .fear) = governs (matter .daring)) ∧
    (∀ p q, paired p = some q → matter p = matter q) := by
  refine ⟨MoralVirtueSpecies.opposite_passions_can_share_one_virtue matter governs .fear .daring (by decide) rfl,?_⟩
  intro p q h
  cases p <;> simp [paired] at h <;> subst q <;> rfl

/-- The three phases of attaining a good are distinct in generation, while
retaining a common practical matter. The three movements regarding an evil
admit the corresponding sequence. -/
theorem the_order_from_love_through_desire_to_joy_preserves_one_matter_as_does_the_opposed_series :
    (MoralPassionOrder.stage .love < MoralPassionOrder.stage .desire ∧ MoralPassionOrder.stage .desire < MoralPassionOrder.stage .joy) ∧
    (matter .love = matter .desire ∧ matter .desire = matter .joy) ∧
    (MoralPassionOrder.stage .hatred < MoralPassionOrder.stage .aversion ∧ MoralPassionOrder.stage .aversion < MoralPassionOrder.stage .sorrow) ∧
    (matter .hatred = matter .aversion ∧ matter .aversion = matter .sorrow) :=
  ⟨MoralPassionOrder.love_desire_enjoyment,⟨rfl,rfl⟩,by decide,⟨rfl,rfl⟩⟩

/-- The earlier doctrine that anger has no paired passion does not remove
it from moral regulation. Its proper matter distinguishes it from fear
even where the generic arduous-evil aspect is shared. -/
theorem anger_has_its_own_practical_matter_even_without_a_paired_contrary :
    paired .anger = none ∧ (faculty .anger = faculty .fear ∧ objectOf .anger = objectOf .fear) ∧
    (matter .anger ≠ matter .fear ∧ matter .anger ≠ matter .hope) :=
  ⟨(MoralPassions.anger_has_no_paired_contrary .anger).mpr rfl,⟨rfl,rfl⟩,by decide⟩

/-- The four practical matters exhaust the comparison here. Six affections
belong to the first group. The irascible faculty has three different
objects of moral direction in the same comparison. -/
theorem the_six_concupiscible_kinds_share_a_matter_while_the_five_irascibles_fall_under_three :
    (∀ p, p ∈ concupiscibleKinds ↔ matter p = .attractionOrAversion) ∧
    (∀ p, p ∈ irascibleKinds ↔ matter p = .seriousDanger ∨ matter p = .arduousGood ∨ matter p = .injuryReceived) ∧
    (∀ p, p ∈ concupiscibleKinds ∨ p ∈ irascibleKinds) := by
  exact ⟨fun p => by cases p <;> decide,fun p => by cases p <;> decide,MoralPassions.eleven_kinds.2.2.2⟩

end Aquinas.TheCommonMeasureOfFearAndDaring
