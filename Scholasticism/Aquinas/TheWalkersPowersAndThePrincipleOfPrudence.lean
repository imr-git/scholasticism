import Scholasticism.Aquinas.TheGeometerWhoAlsoKnowsArithmetic
import Scholasticism.Aquinas.OneHumanDeedAndItsDistinctActs
import Scholasticism.Aquinas.MoralVirtueDivision

namespace Aquinas.TheWalkersPowersAndThePrincipleOfPrudence

/-- Habits distinguish finer aspects than powers. Different general fields
separate their specifications, though two specifications within one field
can remain as distinct as geometry and arithmetic. -/
theorem distinct_fields_of_power_separate_habits_but_the_finer_division_does_not_reverse
    {S P : Type} (field : S → P) (geometry arithmetic : S) (different : geometry ≠ arithmetic)
    (sameIntellect : field geometry = field arithmetic) :
    (∀ x y, field x ≠ field y → x ≠ y) ∧
    (∃ x y, x ≠ y ∧ field x = field y) ∧ ¬ (∀ x y, x ≠ y → field x ≠ field y) := by
  obtain ⟨separation,nonconverse⟩ :=
    TheGeometerWhoAlsoKnowsArithmetic.the_partition_by_species_can_be_finer_than_the_partition_by_genus
      field geometry arithmetic different sameIntellect
  exact ⟨separation,⟨geometry,arithmetic,different,sameIntellect⟩,nonconverse⟩

/-- Distinguish a habit's immediate seat from where it can have effects
and from what that seat receives. The two further powers may stand in
opposite causal orders relative to the same immediate subject. -/
theorem one_principal_subject_can_receive_from_one_power_and_extend_to_another
    {H P : Type} (seat : H → P) (reaches receivesFrom : H → P → Prop)
    (v : H) (p source executor : P) (inP : seat v = p)
    (supply : receivesFrom v source) (diffusion : reaches v executor)
    (before : p ≠ source) (afterPower : p ≠ executor) :
    (receivesFrom v source ∧ seat v ≠ source) ∧ (reaches v executor ∧ seat v ≠ executor) := by
  have acted := MoralVirtueSubjects.one_principal_subject_multiple_effects seat reaches v p executor inP diffusion afterPower
  exact ⟨⟨supply,fun eq => before (inP.symm.trans eq)⟩,acted⟩

inductive WalkPower where | reason | will | motor deriving DecidableEq
inductive WalkOffice where | directs | moves | executes deriving DecidableEq

def walkOffice : WalkPower → WalkOffice
  | .reason => .directs
  | .will => .moves
  | .motor => .executes

/-- Holding the token walk fixed, its ordered offices distinguish all three
contributors; treating them as equal in role contradicts the first reply. -/
theorem the_one_walk_can_depend_on_three_powers_while_distinguishing_all_three_offices :
    (∀ p q, walkOffice p = walkOffice q → p = q) ∧
    (∃ p q, walkOffice p = .directs ∧ walkOffice q = .executes ∧ p ≠ q) ∧
    walkOffice .will ≠ walkOffice .motor := by
  exact ⟨fun p q => by cases p <;> cases q <;> decide,
    ⟨.reason,.motor,rfl,rfl,by decide⟩,by decide⟩

/-- Reason and will can agree on a walk and yet a bodily impediment can
prevent execution. On a completed occasion the directive and execution form
one deed; neither this unity nor agreement forces every attempt to succeed. -/
theorem an_intended_walk_can_be_blocked_without_dividing_a_successful_walk_into_two_deeds
    {T : Type} (orders wills steps oneDeed : T → Prop) (blocked finished : T)
    (impediment : orders blocked ∧ wills blocked ∧ ¬ steps blocked)
    (success : orders finished ∧ steps finished)
    (unity : ∀ t, orders t → steps t → oneDeed t) :
    oneDeed finished ∧ blocked ≠ finished ∧ ¬ (∀ t, orders t → wills t → steps t) := by
  obtain ⟨⟨different,one⟩,_⟩ :=
    OneHumanDeedAndItsDistinctActs.a_command_can_be_issued_without_execution_although_both_belong_to_one_completed_deed
      blocked finished orders steps oneDeed ⟨impediment.1,impediment.2.2⟩ success unity
  exact ⟨one,different,fun h => impediment.2.2 (h blocked impediment.1 impediment.2.1)⟩

/-- Knowing what is due and choosing it under settled appetite are separable
conditions. Requiring all three tests for the deed gives no second seat to
the appetitive disposition. -/
theorem knowing_what_one_should_choose_can_be_present_when_settled_good_choice_is_absent :
    let qualifies := fun know choose steady : Bool => know = true ∧ choose = true ∧ steady = true
    qualifies true true true ∧ ¬ qualifies true false true ∧ ¬ qualifies true true false ∧
    (∀ k c s, qualifies k c s → k = true) := by
  exact ⟨⟨rfl,rfl,rfl⟩,fun h => (by decide : false ≠ true) h.2.1,
    fun h => (by decide : false ≠ true) h.2.2,fun _ _ _ h => h.1⟩

/-- The argument that prudence needs a right will locates a necessary
principle. Combining it with the distinct immediate seat in practical
reason preserves both claims without assigning prudence a second seat. -/
theorem the_right_end_required_for_prudence_can_supply_a_principle_distinct_from_its_subject
    {A P : Type} (prudent judges rightlyWills moral : A → Prop) (p : A)
    (seat : A → P) (reason will : P) (located : seat p = reason) (distinct : reason ≠ will)
    (has : prudent p) (particulars : ∀ x, prudent x → judges x)
    (ends : ∀ x, judges x → rightlyWills x) (inclination : ∀ x, rightlyWills x → moral x) :
    rightlyWills p ∧ moral p ∧ seat p ≠ will := by
  have formation := MoralVirtueDivision.practical_reason_requires_well_disposed_ends
    prudent judges rightlyWills moral p has particulars ends inclination
  exact ⟨ends p (particulars p has),formation,fun eq => distinct (located.symm.trans eq)⟩

end Aquinas.TheWalkersPowersAndThePrincipleOfPrudence
