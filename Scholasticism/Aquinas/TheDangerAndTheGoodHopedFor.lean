import Scholasticism.Aquinas.WhyHopeComesFirstAmongTheIrasciblePassions
import Scholasticism.Aquinas.MoralDaring
import Scholasticism.Aquinas.TheFourPrincipalPassions
import Scholasticism.Lombard.OriginalAndActualSin

namespace Aquinas.TheDangerAndTheGoodHopedFor
open MoralPassions MoralPassionOrder

/-- The good need not be numerically identical with the evil approached.
The relation 'for the sake of' links the distinct intentional objects. -/
theorem the_good_hoped_for_can_explain_approach_to_a_different_object
    {P O : Type} (p : P) (danger : O) (dares hopes : P → O → Prop)
    (approachesFor : P → O → O → Prop) (harmful good : O → Prop)
    (bold : dares p danger) (harm : harmful danger) (contrary : ∀ x, harmful x → ¬ good x)
    (end_ : ∀ x y, dares x y → ∃ g, approachesFor x y g)
    (source : ∀ x y g, approachesFor x y g → hopes x g) (worth : ∀ x g, hopes x g → good g) :
    ∃ g, approachesFor p danger g ∧ hopes p g ∧ good g ∧ danger ≠ g := by
  obtain ⟨g,acts,hope⟩ := MoralDaring.daring_derives_from_hope_of_overcoming dares approachesFor hopes
    p danger bold end_ source
  have value := worth p g hope
  exact ⟨g,acts,hope,value,fun eq => contrary danger harm (eq.symm ▸ value)⟩

/-- In the reply to the second objection the production of despair by
intense fear can precede a condition in which the fear has ceased. -/
theorem the_fear_from_which_despair_arises_need_not_persist_after_the_last_hope_of_escape_is_gone
    {T : Type} (first last : T) (fear escape fearedDifficulty despair : T → Prop)
    (start : fear first ∧ fearedDifficulty first) (development : fearedDifficulty first → despair last)
    (open_ : ∀ t, fear t → escape t) (closed : ¬ escape last) :
    (fear first ∧ escape first) ∧ (despair last ∧ ¬ fear last) ∧ first ≠ last := by
  have calm := fun h : fear last => closed (open_ last h)
  exact ⟨⟨start.1,open_ first start.1⟩,⟨development start.2,calm⟩,fun eq => calm (eq ▸ start.1)⟩

/-- A two-degree example tests both universal converses. The threshold
is illustrative and indexes two separate comparisons. Aquinas specifies
strength without a numerical rule. -/
theorem hope_can_remain_without_daring_and_fear_without_despair_at_a_lesser_intensity :
    ∃ hoped feared dares despairs : Nat → Prop,
      (∀ n, dares n → hoped n) ∧ (∀ n, despairs n → feared n) ∧
      (hoped 1 ∧ ¬ dares 1 ∧ feared 1 ∧ ¬ despairs 1) ∧ (dares 2 ∧ despairs 2) := by
  refine ⟨fun n => 0 < n,fun n => 0 < n,fun n => 1 < n,fun n => 1 < n,?_,?_,by decide,by decide⟩
  · intro n h
    omega
  · intro n h
    omega

/-- Hope and daring have different direct objects. Daring is also
absent from every principal heading, even though hope occupies one. -/
theorem dependence_on_hope_leaves_daring_outside_the_four_principal_headings :
    (∃ v t, principal v t = .hope) ∧ ¬ (∃ v t, principal v t = .daring) ∧
    (Passion.daring ≠ .hope) := by
  have headings := TheFourPrincipalPassions.the_four_headings_distinguish_repose_from_completion_within_appetitive_movement .daring
  have different : ¬ ((Passion.daring = .joy ∨ Passion.daring = .sorrow) ∨
    (Passion.daring = .hope ∨ Passion.daring = .fear)) := by decide
  exact ⟨⟨.good,.future,rfl⟩,fun h => different (headings.mp h),by decide⟩

/-- De veritate 26.5 ad 2 adds the prospect of at least escaping.
Expecting some attainable good does not require expecting victory. -/
theorem the_hope_that_supports_daring_can_be_hope_of_escape_without_expectation_of_victory
    {G : Type} (escape victory : G) (hopes worthwhile : G → Prop)
    (prospect : hopes escape) (doubts : ¬ hopes victory) (value : ∀ g, hopes g → worthwhile g) :
    (∃ g, hopes g ∧ worthwhile g ∧ g ≠ victory) ∧ ¬ (∀ g, hopes g → hopes victory) := by
  exact ⟨⟨escape,prospect,value escape prospect,fun eq => doubts (eq ▸ prospect)⟩,
    fun all => doubts (all escape prospect)⟩

/-- The Ethics lecture distinguishes acting from mere confidence in
success from freely choosing the good of the virtue. Both can approach
the same danger while only one retains the reason once confidence fails. -/
theorem losing_the_expectation_of_success_can_separate_two_initially_similar_approaches :
    ∃ acts : Bool → Bool → Prop, (acts true true ∧ acts false true) ∧
      (acts true false ∧ ¬ acts false false) ∧
      ¬ (∀ x y, acts x true → acts y true → (acts x false ↔ acts y false)) := by
  let acts := fun (forTheGood favorable : Bool) => forTheGood = true ∨ favorable = true
  have witness : acts true true ∧ acts false true ∧ acts true false ∧ ¬ acts false false := by
    dsimp [acts]
    decide
  exact ⟨acts,⟨witness.1,witness.2.1⟩,witness.2.2,
    fun all => witness.2.2.2 ((all true false witness.1 witness.2.1).mp witness.2.2.1)⟩

/-- In the comparison with Lombard II.34, a privation presupposes a
good due to the subject. Mere absence can occur in an inapt subject. -/
theorem the_good_presupposed_by_a_privation_need_not_be_present_where_it_is_due
    {S G : Type} (injured inapt : S) (corrupt : S → Prop) (due absent : S → G → Prop)
    (wound : corrupt injured) (privation : ∀ s, corrupt s → ∃ g, due s g ∧ absent s g)
    (noCapacity : ∀ g, ¬ due inapt g) (missing : ∀ g, absent inapt g) :
    ∃ g, (due injured g ∧ absent injured g) ∧ (absent inapt g ∧ ¬ corrupt inapt) ∧ injured ≠ inapt := by
  obtain ⟨g,apt,lost⟩ := privation injured wound
  have distinction := Lombard.corruption_requires_a_good_of_the_subject
    corrupt due absent privation inapt noCapacity
  exact ⟨g,⟨apt,lost⟩,⟨missing g,distinction⟩,fun eq => distinction (eq ▸ wound)⟩

open WhyHopeComesFirstAmongTheIrasciblePassions in
/-- Cajetan on I-II.45.2 compares I-II.25.3. The order by object places
the difficult good before the threatening evil. In avoidance the threat
can explain withdrawal from the good. The witness represents only this
local priority, without assigning a universal chronology to the passions. -/
theorem the_priority_of_despair_by_object_and_of_fear_in_avoidance_require_distinct_orders :
    (orderOfGeneration .hope < orderOfGeneration .despair ∧
      orderOfGeneration .despair < orderOfGeneration .fear) ∧
    (∃ avoidance : Passion → Nat, avoidance .fear < avoidance .despair) ∧
    ¬ (∃ rank : Passion → Nat, rank .despair < rank .fear ∧ rank .fear < rank .despair) := by
  have pairs := the_good_and_evil_pairs_refine_the_six_stages_in_the_order_of_generation
  refine ⟨⟨pairs.2.2.1, by decide⟩, ⟨fun p => if p = .fear then 0 else 1, by decide⟩, ?_⟩
  rintro ⟨rank, forward, backward⟩
  exact (Nat.lt_asymm forward) backward

end Aquinas.TheDangerAndTheGoodHopedFor
