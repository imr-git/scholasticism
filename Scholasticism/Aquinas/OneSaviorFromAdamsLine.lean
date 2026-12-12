import Scholasticism.Aquinas.AssumableNature
import Scholasticism.Lombard.CreationAndImpeccabilityArguments

namespace Aquinas.OneSaviorFromAdamsLine

/-- III.4.5 arg. 1, s.c. and ad 1. Human nature specifies what can be
taken. Something consequent on the essential principles of humanity must
hold of each human supposit. Personal assumption fails that latter test. -/
theorem suitability_on_the_side_of_nature_is_not_an_essential_property_of_every_bearer
    {Subject : Type} (word : Subject) (human taken apt : Subject → Prop)
    (plural : ∃ a b, human a ∧ human b ∧ a ≠ b)
    (one : ∀ s, taken s → s = word) (eligible : ∀ s, human s → apt s) :
    (∀ s, human s → apt s) ∧ ¬ (∀ s, human s → taken s) :=
  ⟨eligible, Aquinas.AssumableNature.distinct_human_subjects_exclude_universal_personal_assumption
    word human taken plural one⟩

/-- III.4.5 arg. 2 and ad 2. Self-giving through suffering for another
presupposes a beneficiary distinct from the sufferer. Under universal
personal assumption no such human beneficiary survives as a distinct subject. -/
theorem dying_for_another_presupposes_a_distinction_universal_personal_assumption_removes
    {Subject : Type} (son other : Subject) (human assumed : Subject → Prop)
    (diesFor : Subject → Subject → Prop) (beneficiary : human other)
    (gift : diesFor son other) (forAnother : ∀ a b, diesFor a b → a ≠ b)
    (one : ∀ p, assumed p → p = son) : diesFor son other ∧ ¬ ∀ p, human p → assumed p := by
  refine ⟨gift, fun every => ?_⟩
  exact forAnother son other gift (one other (every other beneficiary)).symm

/-- III.4.5 co. If the firstborn enjoys precedence over at least one of
the brethren in the relevant dignity, equalizing all in that dignity
contradicts the relation. This reason differs from numerical collapse. -/
theorem the_precedence_of_the_firstborn_is_incompatible_with_universal_equality_in_that_dignity
    {Subject : Type} (first brother : Subject) (human : Subject → Prop)
    (rank : Subject → Nat) (firstHuman : human first) (brotherHuman : human brother)
    (precedes : rank brother < rank first) :
    first ≠ brother ∧ ¬ ∀ x y, human x → human y → rank x = rank y := by
  have unequal := Nat.ne_of_lt precedes
  exact ⟨fun e => unequal (congrArg rank e.symm),
    fun equal => unequal (equal brother first brotherHuman firstHuman)⟩

/-- III.4.5 co. and ad 3. Compare one representative with a second,
superfluous mediator. If the first suffices for each, adding another
enlarges the set of mediators without extending its coverage. -/
theorem a_single_sufficient_mediator_leaves_no_recipient_uncovered
    {Mediator Recipient : Type} (son extra : Mediator) (reaches : Mediator → Recipient → Prop)
    (distinct : son ≠ extra) (sufficient : ∀ r, reaches son r) :
    (∀ r, (reaches son r ∨ reaches extra r) ↔ reaches son r) ∧
      ∃ m, (m = son ∨ m = extra) ∧ m ≠ son :=
  ⟨fun r => ⟨fun _ => sufficient r, Or.inl⟩, extra, Or.inr rfl, Ne.symm distinct⟩

/-- III.4.6 co. Lombard III.12 and Aquinas both transmit Augustine's
alternative lineage. Add an explicit representative of the defeated stock.
The alternative remains possible; only the chosen history also exhibits
a victory by a member of that very stock. -/
theorem victory_in_the_defeated_stock_can_be_fitting_while_another_origin_remains_possible
    {Origin : Type} (chosen other : Origin) (ofAdam possible actual victory : Origin → Prop)
    (ancestry : ofAdam chosen) (outside : ¬ ofAdam other) (alternative : possible other)
    (fact : actual chosen) (line : ∀ n, actual n → ofAdam n) (wins : victory chosen) :
    (actual chosen ∧ ofAdam chosen ∧ victory chosen) ∧
      (∃ n, possible n ∧ ¬ actual n) ∧ ¬ (ofAdam other ∧ victory other) := by
  have earlier := Lombard.an_alternative_lineage_does_not_undo_the_fittingness_of_restoring_adams_own_line
    chosen other ofAdam possible actual ancestry outside alternative fact line
  exact ⟨⟨earlier.1.1, earlier.1.2, wins⟩, earlier.2, fun h => outside h.1⟩

/-- III.4.6 ad 1 and ad 2. The first cleanser cannot depend on the cleansing
he originates. Wisdom's account makes Adam a recipient. Priority of Adam in
generation therefore cannot establish his eligibility in this role. -/
theorem adams_need_for_cleansing_excludes_him_as_its_independent_source
    {Person : Type} (adam christ : Person) (cleanses : Person → Person → Prop)
    (needs : Person → Prop) (received : cleanses christ adam)
    (asPatient : ∀ a b, cleanses a b → needs b) (first : ¬ needs christ) :
    needs adam ∧ adam ≠ christ ∧ ¬ cleanses adam christ := by
  have need := asPatient christ adam received
  exact ⟨need, fun e => first (e ▸ need), fun h => first (asPatient adam christ h)⟩

/-- III.4.6 arg. 3 and ad 3. A common Adamic origin leaves open whether
a covenant sign and promise mark the intervening line. The sign marks an
ancestry without making every member personally innocent. -/
theorem a_covenant_sign_can_distinguish_an_ancestry_without_transferring_guilt_or_virtue :
    ∃ (adamic signedLine guilty : Bool → Bool → Prop),
      (∀ l p, adamic l p) ∧ (∀ p, signedLine true p) ∧ (∀ p, ¬ signedLine false p) ∧
      guilty true false ∧ ¬ guilty true true ∧ guilty false false := by
  exact ⟨fun _ _ => True, fun l _ => l = true, fun _ p => p = false,
    fun _ _ => trivial, fun _ => rfl, fun _ => Bool.noConfusion, rfl, Bool.noConfusion, rfl⟩

/-- III.4.5 co., third reason. Match the number of assuming subjects with
the number of natures assumed. This numerical correspondence selects one
in the comparison even when both the single and double assumptions are possible. -/
theorem matching_a_single_assuming_subject_selects_one_of_two_possible_counts :
    ∃ possible : Nat → Prop, possible 1 ∧ possible 2 ∧
      (∃ n, possible n ∧ n = 1) ∧ (∃ n, possible n ∧ n ≠ 1) := by
  exact ⟨fun n => n = 1 ∨ n = 2, Or.inl rfl, Or.inr rfl,
    ⟨1, Or.inl rfl, rfl⟩, ⟨2, Or.inr rfl, by decide⟩⟩

/-- III.4.6 co. Justice and the honor of the defeated share the identity
of the stock but have distinct additional premises. Exalting what was weak
manifests power by a further principle. Each result keeps its own warrant. -/
theorem reparation_by_the_injured_stock_and_the_elevation_of_weakness_have_three_grounds
    {Stock : Type} (injured victorious : Stock) (same : victorious = injured)
    (pays wins wasWeak raised just honored showsPower : Stock → Prop)
    (satisfies : pays victorious) (overcomes : wins victorious)
    (weak : wasWeak injured) (exalted : raised victorious)
    (justice : ∀ s, pays s → just s) (dignity : ∀ s, wins s → honored s)
    (manifestation : ∀ s, wasWeak s → raised s → showsPower s) :
    just injured ∧ honored injured ∧ showsPower injured := by
  subst victorious
  exact ⟨justice injured satisfies, dignity injured overcomes, manifestation injured weak exalted⟩

end Aquinas.OneSaviorFromAdamsLine
