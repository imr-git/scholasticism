import Scholasticism.Aquinas.MoralLove

namespace Aquinas.TheNamesAmorAndDilectio

/-- I-II.26.3 arg. 1–2, ad 1–2. The same object can elicit the two
affections under different modes. Agreement inside intellectual appetite
therefore does not yield coincidence over all the acts directed to it. -/
theorem the_same_good_can_be_loved_both_by_election_and_without_election
    {Act Good : Type} (rational animal : Act) (endOf : Act → Good)
    (love choice dilection intellectual : Act → Prop)
    (shared : endOf animal = endOf rational) (intellect : intellectual rational)
    (humanLove : love rational) (coincide : ∀ a, intellectual a → (love a ↔ dilection a))
    (sensible : love animal) (brute : ¬ choice animal)
    (elective : ∀ a, dilection a → choice a) :
    (dilection rational ∧ choice rational) ∧
    (love animal ∧ ¬ dilection animal) ∧ endOf animal = endOf rational ∧ animal ≠ rational := by
  have human := (coincide rational intellect).mp humanLove
  have witness := Aquinas.MoralLove.dilection_requires_choice love choice dilection animal sensible brute elective
  exact ⟨⟨human, elective rational human⟩, witness, shared, fun same => witness.2 (same ▸ human)⟩

inductive Name where
  | amor | dilectio | caritas | amicitia
  deriving DecidableEq
inductive Signification where
  | occurrent | habitual
  deriving DecidableEq

/-- An act of charity and the habit of charity are both so named.
'Occurrent' collects acts and passions without identifying the two. -/
def signifies : Name → Signification → Bool
  | .caritas, _ | .amicitia, .habitual | .amor, .occurrent | .dilectio, .occurrent => true
  | _, _ => false

theorem charity_can_name_both_an_act_and_a_habit_and_friendship_names_a_disposition
    (n : Name) :
    (signifies n .occurrent = true ∧ signifies n .habitual = true ↔ n = .caritas) ∧
    (signifies n .habitual = true ↔ n = .caritas ∨ n = .amicitia) ∧
    (signifies n .occurrent = true ↔ n ≠ .amicitia) := by
  cases n <;> decide

/-- I-II.26.3 co. In the range of acts, either special name entails love.
Prior choice and high estimation give different grounds for restriction. -/
theorem love_has_a_wider_extension_than_dilection_or_charity
    {Act : Type} (love choice prizes : Act → Prop) (impulse : Act)
    (felt : love impulse) (unchosen : ¬ choice impulse) (unvalued : ¬ prizes impulse) :
    let dilection := fun a => love a ∧ choice a
    let charity := fun a => love a ∧ prizes a
    (∀ a, dilection a ∨ charity a → love a) ∧
    (∃ a, love a ∧ ¬ dilection a ∧ ¬ charity a) := by
  exact ⟨fun _ h => h.elim And.left And.left,
    ⟨impulse, felt, fun h => unchosen h.2, fun h => unvalued h.2⟩⟩

/-- I-II.26.3 arg. 3 and ad 3. Scriptural use of both words for a
right and a perverse act defeats either lexical test for rectitude. -/
theorem neither_name_supplies_a_test_for_the_moral_quality_of_an_act_of_will
    {Act : Type} (right perverse : Act) (love dilection upright : Act → Prop)
    (good : upright right) (bad : ¬ upright perverse)
    (first : love right ∧ dilection right) (second : love perverse ∧ dilection perverse) :
    (¬ (∀ a, dilection a → upright a) ∧ ¬ (∀ a, love a → ¬ upright a)) ∧
    (right ≠ perverse ∧ love perverse ∧ dilection right) := by
  exact ⟨⟨fun h => bad (h perverse second.2), fun h => h right first.1 good⟩,
    fun heq => bad (heq ▸ good), second.1, first.2⟩

/-- I-II.26.3 s.c., ad 4. A theological premise supplies a possible
reach of love under divine attraction beyond a person's unaided judgment.
Comparison of the names does not make every voluntary love supra-rational. -/
theorem divine_attraction_can_extend_the_reach_of_love_beyond_unaided_judgment
    {Approach : Type} (judgment draws reachesByLove : Approach → Prop)
    (received : ∀ a, draws a → reachesByLove a)
    (beyond : ∃ a, draws a ∧ ¬ judgment a) :
    (∃ a, reachesByLove a ∧ ¬ judgment a) ∧ ¬ (∀ a, reachesByLove a → judgment a) := by
  obtain ⟨a, gift, limit⟩ := beyond
  exact ⟨⟨a, received a gift, limit⟩, fun all => limit (all a (received a gift))⟩

end Aquinas.TheNamesAmorAndDilectio
