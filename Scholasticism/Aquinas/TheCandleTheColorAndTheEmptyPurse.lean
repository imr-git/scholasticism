import Scholasticism.Aquinas.MoralVirtuesInGlory
import Scholasticism.Aquinas.ThePurchaseWithinReachAndTheFearThatRemains

namespace Aquinas.TheCandleTheColorAndTheEmptyPurse

/-- I-II.67.5 arg. 1, co., ad 1. A generic predicate can be true of
each act without preserving the individual under the specific difference.
The difference belongs to the act itself under the stated identity rule. -/
theorem a_shared_genus_of_cognition_leaves_the_enigmatic_and_open_acts_distinct
    {A K : Type} (knows obscure : A → Prop) (kind : A → K) (belief sight : A)
    (assents : knows belief ∧ obscure belief) (sees : knows sight ∧ ¬ obscure sight)
    (specific : ∀ x y, kind x = kind y → (obscure x ↔ obscure y)) :
    (knows belief ∧ knows sight) ∧ (belief ≠ sight ∧ kind belief ≠ kind sight) := by
  obtain ⟨first, second, distinct⟩ := MoralVirtuesInGlory.a_generic_agreement_does_not_preserve_the_same_cognition
    knows obscure belief sight assents sees
  exact ⟨⟨first, second⟩, distinct, fun eq => sees.2 ((specific belief sight eq).mp assents.2)⟩

/-- I-II.67.5 co. Human, animal, rational are here predicated of a whole.
A change in the reason for the denomination need not select a different
individual or a proper component of that individual. -/
theorem a_single_whole_can_bear_the_generic_specific_and_differential_predicates
    {B : Type} (sensitive intellectual : B → Prop) (p : B)
    (animal : sensitive p) (rational : intellectual p) :
    ∃ x, x = p ∧ sensitive x ∧ intellectual x ∧ (sensitive x ∧ intellectual x) :=
  ⟨p, rfl, animal, rational, animal, rational⟩

/-- I-II.67.5 s.c. The rival claim of partial numerical retention would
require a surviving proper part, or the surviving whole. Simplicity rules
out the first alternative, and the preceding article rules out the second. -/
theorem a_simple_habit_with_no_surviving_whole_leaves_no_surviving_constituent
    {C : Type} (habit : C) (constituent proper survives : C → Prop)
    (parts : ∀ x, constituent x → x = habit ∨ proper x) (simple : ∀ x, ¬ proper x)
    (ceases : ¬ survives habit) : ¬ ∃ x, constituent x ∧ survives x := by
  rintro ⟨x, inside, kept⟩
  rcases parts x inside with identical | part
  · exact ceases (identical ▸ kept)
  · exact simple x part

/-- I-II.67.5 co. Hope tends to an unachieved good. Fruition is rest in
the achieved term. The positive generic agreement identified for the two
cognitions cannot be inferred for these two descriptions of appetite. -/
theorem rest_in_the_term_excludes_the_movement_toward_it_as_still_outstanding
    {P G : Type} (hope fruition motion complete : P → G → Prop) (p : P) (g : G)
    (movement : ∀ x o, hope x o → motion x o) (lack : ∀ x o, motion x o → ¬ complete x o)
    (rest : ∀ x o, fruition x o → complete x o) (enjoyment : fruition p g) :
    fruition p g ∧ ¬ motion p g ∧ ¬ hope p g := by
  have ceased := ThePurchaseWithinReachAndTheFearThatRemains.completion_ends_a_movement_toward_its_own_term
    motion complete p g lack (rest _ _ enjoyment)
  exact ⟨enjoyment, ceased.1, fun h => ceased.1 (movement _ _ h)⟩

/-- I-II.67.5 arg. 2 and ad 2. Two lamps of unequal brightness can
coexist. Opposed conditions of the very same portion of air at the same
time cannot. The second comparison, not the first, fits the knower. -/
theorem a_candle_and_the_sun_supply_no_example_of_darkness_and_brightness_in_one_subject
    {S : Type} (bright dark : S → Prop) (sun air : S)
    (sunlight : bright sun) (darkAir : dark air) (opposed : ∀ x, dark x → ¬ bright x) :
    (bright sun ∧ dark air ∧ sun ≠ air) ∧ ¬ ∃ x, bright x ∧ dark x := by
  exact ⟨⟨sunlight, darkAir, fun same => opposed air darkAir (same ▸ sunlight)⟩,
    fun ⟨x, light, darkness⟩ => opposed x darkness light⟩

/-- I-II.67.5 arg. 3 and ad 3. A lack of money now can coexist with its
later return. Stability of vision excludes every admissible future case
of faith's unseen object. An available exercise cannot be inferred in
this case merely by analogy with the penniless generous person. -/
theorem a_future_opportunity_for_giving_has_no_parallel_under_stable_vision
    {S : Type} (accessible : S → Prop) (wealth sees faithAct : S → Prop) (now later : S)
    (penniless : ¬ wealth now) (prospect : accessible later ∧ wealth later)
    (stable : ∀ s, accessible s → sees s) (unseen : ∀ s, faithAct s → ¬ sees s) :
    (¬ wealth now ∧ ∃ s, accessible s ∧ wealth s) ∧ ¬ ∃ s, accessible s ∧ faithAct s :=
  ⟨⟨penniless, later, prospect⟩, fun ⟨s, future, act⟩ => unseen s act (stable s future)⟩

/-- I-II.67.5 co. In the example an individual color is individuated
with a particular determination of its bearer. Keeping the bearer while
altering white to black supplies two determinate colors in one genus. -/
theorem the_same_bearer_can_persist_through_two_distinct_determinate_colors
    {B F : Type} (bearer : B) (white black : F) (different : white ≠ black) :
    (bearer, white).1 = (bearer, black).1 ∧ (bearer, white) ≠ (bearer, black) :=
  ⟨rfl, fun same => different (congrArg Prod.snd same)⟩

/-- I-II.67.5 ad 3. The objection about losing one's money is blocked in two steps. Once stable sight precludes even possible exercise, continued possession would leave a habit without any possible act, contrary to the stated teleological premise. -/
theorem a_habit_ordered_to_possible_exercise_cannot_remain_when_every_future_act_is_excluded
    {S : Type} (future sight faithAct : S → Prop) (habitPersists : Prop)
    (stable : ∀ s, future s → sight s) (objectRule : ∀ s, faithAct s → ¬ sight s)
    (purpose : habitPersists → ∃ s, future s ∧ faithAct s) : ¬ habitPersists := by
  intro retained
  obtain ⟨s, accessible, act⟩ := purpose retained
  exact objectRule s act (stable s accessible)

/-- I-II.67.5 arg. 2, ad 2. Two unequal positive illuminations can reach one portion of air at once. A lower contribution from one source imposes no darkness on the common recipient. -/
theorem two_unequal_sources_can_both_illuminate_the_same_air
    {Zone : Type} (air : Zone) :
    ∃ intensity : Bool → Zone → Nat,
      0 < intensity false air ∧ intensity false air < intensity true air ∧
      ¬ (intensity false air = 0 ∨ intensity true air = 0) := by
  refine ⟨fun source _ => if source then 2 else 1, ?_⟩
  change 0 < (1 : Nat) ∧ 1 < (2 : Nat) ∧ ¬ ((1 : Nat) = 0 ∨ (2 : Nat) = 0)
  decide

end Aquinas.TheCandleTheColorAndTheEmptyPurse
