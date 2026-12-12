import Batteries.Data.List.Lemmas
import Scholasticism.Aquinas.MoralCounsel

namespace Aquinas.ResolvingToTheFirstExecutableAct

/-- I–II.14.5 arg. 1–2, s.c., co. and ad 1–2. The same chain of required conditions determines opposed orders in deliberation and execution. A transitive, irreflexive order of execution therefore cannot agree everywhere with priority in inquiry. -/
theorem what_comes_first_in_inquiry_can_come_last_in_the_order_of_execution {Stage : Type}
    (first middle endGood : Stage)
    (needed execution deliberation : Stage → Stage → Prop)
    (one : needed first middle)
    (two : needed middle endGood)
    (causal : ∀ x y, needed x y → execution x y)
    (reverseOrder : ∀ x y, needed x y → deliberation y x)
    (etrans : ∀ x y z, execution x y → execution y z → execution x z)
    (dtrans : ∀ x y z, deliberation x y → deliberation y z → deliberation x z)
    (asymmetry : ∀ x y, execution x y → ¬ execution y x) :
    (execution first endGood ∧ deliberation endGood first) ∧ ¬ (∀ x y, deliberation x y → execution x y) := by
  obtain ⟨e,d⟩ := Aquinas.MoralCounsel.counsel_resolves_from_end_to_means needed execution deliberation first middle endGood one two causal reverseOrder
  have ex := etrans _ _ _ e.1 e.2
  have dl := dtrans _ _ _ d.1 d.2
  exact ⟨⟨ex,dl⟩,fun all => asymmetry _ _ ex (all _ _ dl)⟩

/-- I–II.14.5 co. An arbitrarily long finite chain of intended effects is read from the achieved end back to the first executable condition, reversing the intermediate stages as well. -/
theorem reversing_a_finite_plan_starts_at_the_end_and_finishes_at_the_first_step
    {Step : Type} (first goal : Step) (middle : List Step) :
    ((first :: middle) ++ [goal]).reverse = goal :: (middle.reverse ++ [first]) := by
  simp

/-- I–II.14.5 arg. 3 and ad 3. It can be known that an act lies within one’s power while it is irrelevant to the intended end. Conversely, a suitable act may still await a feasibility judgment. Suitability explains why the latter question arises in counsel. -/
theorem the_feasibility_of_a_step_is_a_practical_question_only_under_a_relevant_end {Act : Type}
    (irrelevant candidate : Act)
    (canDo suitable assess : Act → Prop)
    (idle : canDo irrelevant ∧ ¬ suitable irrelevant)
    (directed : ∀ a, assess a → suitable a)
    (underInquiry : assess candidate) :
    (canDo irrelevant ∧ ¬ assess irrelevant) ∧ suitable candidate ∧ ¬ (∀ a, canDo a → assess a) := by
  have excluded : ¬ assess irrelevant := fun h => idle.2 (directed _ h)
  exact ⟨⟨idle.1,excluded⟩,directed _ underInquiry,fun all => excluded (all _ idle.1)⟩

/-- I–II.14.6 s.c. and co. The end supplies a proper starting point. Perception and another science supply assumed particulars and universal norms. With these presupposed the inquiry can close on a first executable action without making those premises conclusions of this deliberation. -/
theorem a_completed_deliberation_can_leave_its_own_end_and_borrowed_premises_unexamined {Act Matter : Type}
    (endGood bread divineRule nutrition : Matter)
    (assumed settledHere : Matter → Prop)
    (reached doable last firstAct : Act → Prop)
    (starting : assumed endGood ∧ assumed bread ∧ assumed divineRule ∧ assumed nutrition)
    (role : ∀ m, assumed m → ¬ settledHere m)
    (completion : ∃ a, reached a ∧ doable a)
    (stop : ∀ a, reached a → doable a → last a)
    (execute : ∀ a, last a → doable a → firstAct a) :
    (∃ a, last a ∧ firstAct a) ∧ ¬ settledHere endGood ∧ ¬ settledHere bread ∧ ¬ settledHere divineRule ∧ ¬ settledHere nutrition := by
  have terminal := Aquinas.MoralCounsel.counsel_stops_at_the_first_doable_act doable last firstAct reached completion stop execute
  exact ⟨terminal,role _ starting.1,role _ starting.2.1,role _ starting.2.2.1,role _ starting.2.2.2⟩

/-- I–II.14.6 arg. 1, co. and ad 1. In a model whose next particular is numbered by a natural number, every completed initial segment is finite. For each such segment another particular remains available. -/
theorem an_open_supply_of_further_particulars_leaves_every_completed_initial_segment_finite
    (completed : Nat) :
    (List.range completed).length = completed ∧ completed ∉ List.range completed ∧
    completed ∈ List.range (completed + 1) := by
  simp [List.mem_range, Nat.lt_succ_self]

/-- I–II.14.6 arg. 2–3 and ad 2–3. A possible impediment need not be present. Socrates’ sitting at the time of deliberation can be certain for present action although he is standing at another time. -/
theorem a_possible_impediment_and_a_contingent_fact_need_not_keep_counsel_open {Moment : Type}
    (now later : Moment)
    (sits blocked : Moment → Prop)
    (investigateRemoval : Moment → Prop)
    (posture : sits now ∧ ¬ sits later)
    (obstacle : ¬ blocked now ∧ blocked later)
    (pertinence : ∀ t, investigateRemoval t → blocked t) :
    (sits now ∧ ¬ (∀ t, sits t)) ∧ ((∃ t, blocked t) ∧ ¬ investigateRemoval now) := by
  exact ⟨⟨posture.1,fun all => posture.2 (all later)⟩,⟨later,obstacle.2⟩,fun h => obstacle.1 (pertinence _ h)⟩

end Aquinas.ResolvingToTheFirstExecutableAct
