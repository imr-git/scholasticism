import Scholasticism.Aquinas.MoralVirtueComparisons

namespace Aquinas.TheArchersTargetAndTheMeasureOfGrace

/-- I-II.66.1 arg. 1 and ad 1. A common growth factor preserves a
proportion between unequal quantities. The numbers illustrate the
logical distinction, without assigning cardinal measures to the virtues. -/
theorem proportional_growth_need_not_make_the_magnitudes_equal :
    ∃ a b factor : Nat, 0 < a ∧ a < b ∧ 1 < factor ∧
      a * (factor * b) = b * (factor * a) ∧ factor * a < factor * b :=
  ⟨1,2,3,by decide⟩

/-- I-II.66.1 co. For differently specified virtues, Aquinas explicitly
orders the four by proximity to reason, and treats superiority in that
order as superiority in the goodness proper to a human virtue. -/
theorem the_order_of_the_four_cardinal_virtues_follows_from_their_relations_to_reason
    {V : Type} (nearer better : V → V → Prop) (prudence justice courage temperance : V)
    (rational : nearer prudence justice) (will : nearer justice courage)
    (participation : nearer courage temperance) (source : ∀ v w, nearer v w → better v w)
    (trans : ∀ v w z, better v w → better w z → better v z) :
    (better prudence justice ∧ better justice courage ∧ better courage temperance) ∧
      better prudence temperance := by
  have p := source _ _ rational
  have j := source _ _ will
  have c := source _ _ participation
  exact ⟨⟨p,j,c⟩,trans _ _ _ p (trans _ _ _ j c)⟩

/-- I-II.66.1 co. The licensed Stoic claim concerns the whole range of
the kind; even fixing that range leaves open the participant's readiness.
The same formal measure can be shared by more and less accomplished archers. -/
theorem a_complete_range_and_a_common_target_can_be_shared_by_unequally_ready_bearers
    {Matter : Type} (rangeOfVirtue : Matter → Prop) (level : Nat) :
    (∃ a b : MoralHabitGrowth.Mastery Matter, a.knows = rangeOfVirtue ∧
      b.knows = rangeOfVirtue ∧ a.readiness < b.readiness) ∧
    ¬ (∀ a b : MoralHabitGrowth.Mastery Matter, a.knows = b.knows → a.readiness = b.readiness) := by
  obtain ⟨a,b,first,second,_,less⟩ :=
    MoralHabitGrowth.same_extension_different_readiness rangeOfVirtue level
  have counter := MoralVirtueComparisons.sharing_a_target_allows_unequal_readiness
    (fun x : MoralHabitGrowth.Mastery Matter => x.knows) (fun x => x.readiness) a b
    (first.trans second.symm) (Nat.ne_of_lt less)
  exact ⟨⟨a,b,first,second,less⟩,counter⟩

/-- I-II.66.1, arg. 2, co. and ad 2. Everyone can aim at one indivisible
mark while several distinct distances qualify as sufficiently close. -/
theorem hitting_the_exact_mark_is_stronger_than_being_within_an_allowed_distance :
    ∃ first second radius : Nat, first = 0 ∧ second ≠ 0 ∧
      first < second ∧ first ≤ radius ∧ second ≤ radius :=
  ⟨0,1,2,by decide⟩

/-- I-II.66.1 s.c. A comparison of the disciples' righteousness with that
of the scribes and Pharisees makes sense of strict excess and excludes an
unvarying degree among all bearers whenever the required excess is attained. -/
theorem achieved_excess_of_justice_excludes_equal_degrees_for_all_bearers
    {P : Type} (degree : P → Nat) (enters : P → Prop) (disciple standard : P)
    (entersKingdom : enters disciple)
    (condition : ∀ p, enters p → degree standard < degree p) :
    degree standard < degree disciple ∧ ¬ (∀ p q, degree p = degree q) := by
  have excess := condition disciple entersKingdom
  exact ⟨excess,fun eq => Nat.ne_of_lt excess (eq standard disciple)⟩

/-- I-II.66.1 arg. 3 and ad 3. Uniformity of the giver's power does not
force equality of gifts if gifts are distributed according to a wise
ordering that can assign different measures. -/
theorem one_giver_can_distribute_different_measures_without_a_change_in_power
    {P D W : Type} (giver : P → D) (measure : P → Nat) (power : D → W) (p q : P)
    (same : giver p = giver q) (dispensation : measure p < measure q) :
    power (giver p) = power (giver q) ∧ ¬ (∀ a b, giver a = giver b → measure a = measure b) :=
  ⟨congrArg power same,fun h => Nat.ne_of_lt dispensation (h p q same)⟩

/-- I-II.66.1 co. Knowing a part of grammar is compatible with lacking
some grammatical conclusion and acquiring it at the same level of facility.
Possession of the virtue, by Aquinas's premise, covers every proper matter. -/
theorem grammar_can_extend_while_a_virtue_already_covers_every_proper_matter
    {M : Type} (learner : MoralHabitGrowth.Mastery M) (fresh : M)
    (novel : ¬ learner.knows fresh) (proper exercised : M → Prop)
    (covers : ∀ m, proper m → exercised m) :
    (∃ later : MoralHabitGrowth.Mastery M, later.knows fresh ∧
      (∀ m, learner.knows m → later.knows m) ∧ learner.readiness = later.readiness) ∧
    ¬ (∃ m, proper m ∧ ¬ exercised m) := by
  obtain ⟨later,retains,learns,_,level⟩ :=
    MoralHabitGrowth.enlargement_by_new_conclusion learner fresh novel
  exact ⟨⟨later,learns,retains,level⟩,fun ⟨m,applies,misses⟩ => misses (covers m applies)⟩

/-- A possible course for one bearer in I-II.66.1 co. The ordering of
readiness represents growth without assigning a cardinal scale to grace. -/
theorem one_bearer_can_grow_in_readiness_across_times_with_the_same_proper_range {M : Type} (proper : M → Prop) (initial : Nat) :
    ∃ history : Nat → MoralHabitGrowth.Mastery M,
      (∀ t, (history t).knows = proper) ∧ (history 0).readiness = initial ∧
      ∀ s t, s < t → (history s).readiness < (history t).readiness := by
  exact ⟨fun t => ⟨proper, initial + t⟩, fun _ => rfl, rfl,
    fun _ _ earlier => Nat.add_lt_add_left earlier initial⟩

end Aquinas.TheArchersTargetAndTheMeasureOfGrace
