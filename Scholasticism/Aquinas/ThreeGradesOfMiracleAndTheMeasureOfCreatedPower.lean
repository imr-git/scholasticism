import Scholasticism.Aquinas.TheEclipseTheObserverAndTheProperMeaningOfMiracle

namespace Aquinas.Prima

/-- ST I. 105.8, arg. 1 What Augustine explains by one power. -/
theorem augustines_common_explanation_of_the_birth_and_the_entry_through_closed_doors_settles_their_source_without_comparing_their_difficulty_for_nature
    (Event Agent : Type)
    (birth entry : Event)
    (source : Event → Agent)
    (exceeds : Event → Nat)
    (common : source birth = source entry)
    (comparison : exceeds birth ≠ exceeds entry)
    : source birth = source entry ∧ ¬ (∃ f : Agent → Nat, ∀ e, exceeds e = f (source e)) := by
  refine ⟨common,?_⟩
  intro ⟨f,h⟩
  exact comparison ((h birth).trans ((congrArg f common).trans (h entry).symm))

/-- ST I. 105.8, arg. 2 The objection from infinity. -/
theorem being_within_a_single_unrestricted_power_does_not_make_strictly_different_finite_capacities_equal
    (fitsWithinPower : Nat → Prop)
    (small great : Nat)
    (unbounded : ∀ n, fitsWithinPower n)
    (comparison : small < great)
    : (fitsWithinPower small ∧ fitsWithinPower great) ∧ small ≠ great ∧ ¬ (∀ m n, fitsWithinPower m → fitsWithinPower n → m = n) := by
  exact ⟨⟨unbounded _,unbounded _⟩,Nat.ne_of_lt comparison,fun all => Nat.ne_of_lt comparison (all _ _ (unbounded _) (unbounded _))⟩

/-- ST I. 105.8, s. c. Greater works in John. -/
theorem greater_works_done_through_a_believer_leave_christ_the_source_of_both_works_in_augustines_reading_of_john
    (Agent Work : Type)
    (christ believer : Agent)
    (first greater : Work)
    (does : Agent → Work → Prop)
    (worksThrough : Agent → Agent → Work → Prop)
    (rank : Work → Nat)
    (initial : does christ first)
    (later : worksThrough christ believer greater)
    (agency : ∀ a b w, worksThrough a b w → does a w ∧ does b w)
    (promise : rank first < rank greater)
    : (does christ first ∧ does christ greater ∧ does believer greater) ∧ rank first < rank greater ∧ ¬ (∀ x y, does christ x → does christ y → rank x = rank y) := by
  have h := agency _ _ _ later
  exact ⟨⟨initial,h⟩,promise,fun all => Nat.ne_of_lt promise (all _ _ initial h.1)⟩

/-- ST I. 105.8, co. What can nature do, and in which subject?. -/
theorem an_effect_beyond_nature_in_kind_in_subject_or_only_in_manner_has_three_different_patterns_of_natural_reach
    (Event : Type)
    (glory rising rain : Event)
    (kind subject mode : Event → Prop)
    (nest : (∀ e, mode e → subject e) ∧ (∀ e, subject e → kind e))
    (highest : ¬ kind glory)
    (middle : kind rising ∧ ¬ subject rising)
    (lowest : subject rain ∧ ¬ mode rain)
    : (¬ subject glory ∧ ¬ mode glory) ∧ (kind rising ∧ ¬ mode rising) ∧ (kind rain ∧ ¬ mode rain) ∧ glory ≠ rising ∧ rising ≠ rain ∧ glory ≠ rain := by
  have gs : ¬ subject glory := fun s => highest (nest.2 _ s)
  have gm : ¬ mode glory := fun m => gs (nest.1 _ m)
  have rm : ¬ mode rising := fun m => middle.2 (nest.1 _ m)
  exact ⟨⟨gs,gm⟩,⟨middle.1,rm⟩,⟨nest.2 _ lowest.1,lowest.2⟩,fun e => highest (e ▸ middle.1),fun e => middle.2 (e ▸ lowest.1),fun e => gs (e ▸ lowest.1)⟩

/-- ST I. 105.8, co. Immediate healing and rain at prayer. -/
theorem the_cure_from_fever_can_exceed_ordinary_nature_in_manner_without_becoming_an_effect_unavailable_in_kind
    (Work : Type)
    (cure : Work)
    (naturalKind usualMode exceedsManner exceedsKind : Work → Prop)
    (possible : naturalKind cure)
    (sudden : ¬ usualMode cure)
    (speed : ∀ x, naturalKind x → ¬ usualMode x → exceedsManner x)
    (substantial : ∀ x, exceedsKind x → ¬ naturalKind x)
    : (exceedsManner cure ∧ ¬ exceedsKind cure) ∧ naturalKind cure := by
  have h := unusual_mode_of_restoration_differs_from_an_impossible_natural_effect Work cure naturalKind usualMode exceedsManner exceedsKind possible sudden speed substantial
  exact ⟨h,possible⟩

/-- ST I. 105.8, co. Comparing within a grade. -/
theorem different_degrees_within_one_class_of_miracles_are_compatible_with_its_place_beneath_a_higher_class
    (Work : Type)
    (first second higher : Work)
    (kindRank extent : Work → Nat)
    (classed : kindRank first = kindRank second)
    (inner : extent first < extent second)
    (outer : extent second < extent higher)
    : extent first < extent higher ∧ ¬ (∀ x y, kindRank x = kindRank y → extent x = extent y) := by
  exact ⟨Nat.lt_trans inner outer,fun all => Nat.ne_of_lt inner (all _ _ classed)⟩

/-- ST I. 105.8, ad arg. What the two objections have measured. -/
theorem the_joint_reply_blocks_the_transfer_from_the_identity_of_divine_power_to_the_equality_of_natural_excess
    (Event Agent : Type)
    (one two : Event)
    (source : Event → Agent)
    (extent : Event → Nat)
    (common : source one = source two)
    (strict : extent one < extent two)
    : source one = source two ∧ ¬ (∃ f : Agent → Nat, ∀ e, extent e = f (source e)) := by
  exact augustines_common_explanation_of_the_birth_and_the_entry_through_closed_doors_settles_their_source_without_comparing_their_difficulty_for_nature Event Agent one two source extent common (Nat.ne_of_lt strict)

end Aquinas.Prima
