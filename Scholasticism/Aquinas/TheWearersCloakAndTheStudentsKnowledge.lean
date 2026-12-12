import Scholasticism.Aquinas.MoralHabit
import Scholasticism.Aquinas.PersonalBelongingAndAccidentalUnion

namespace Aquinas.TheWearersCloakAndTheStudentsKnowledge

inductive Example where
  | knowledge | height | companion | cloak
  deriving DecidableEq

inductive Mediation where
  | immediate | relation | covering
  deriving DecidableEq

def mannerOfHaving : Example → Mediation
  | .knowledge | .height => .immediate
  | .companion => .relation
  | .cloak => .covering

/-- The same verb applies to what inheres, to a friend and to what covers the
wearer. Even the absence of an intermediary leaves quality and quantity distinct. -/
theorem the_common_use_of_having_and_even_immediate_inherence_do_not_identify_a_quality :
    mannerOfHaving .knowledge = mannerOfHaving .height ∧ Example.knowledge ≠ .height ∧
    mannerOfHaving .companion ≠ mannerOfHaving .cloak ∧
    ¬ (∀ x, mannerOfHaving x = .immediate → x = Example.knowledge) := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  exact fun h => (by decide : Example.height ≠ .knowledge) (h .height rfl)

/-- Being clothed includes a covering and something covered. The manner of being
well or badly disposed has no such requirement; a naked subject can be healthy. -/
theorem a_healthy_person_can_have_a_quality_without_having_the_external_equipment_of_a_wearer
    {P C : Type} (healthy qualified clothed : P → Prop) (covers : C → P → Prop) (p : P)
    (health : healthy p) (mode : ∀ x, healthy x → qualified x)
    (wearing : ∀ x, clothed x → ∃ c, covers c x) (uncovered : ∀ c, ¬ covers c p) :
    qualified p ∧ ¬ clothed p ∧ ¬ (∀ x, qualified x → clothed x) := by
  have q := mode p health
  have bare : ¬ clothed p := by
    intro dress
    obtain ⟨c, h⟩ := wearing p dress
    exact uncovered c h
  exact ⟨q, bare, fun h => bare (h p q)⟩

/-- Health supplies the example of the mode by which a subject is well or badly
disposed. The classification works also for a habit that disposes badly. -/
theorem good_and_bad_dispositions_can_both_be_qualities_in_the_sense_relevant_to_action
    {H : Type} (habit disposition manner quality good : H → Prop) (virtue vice : H)
    (disposes : ∀ x, habit x → disposition x) (stands : ∀ x, disposition x → manner x)
    (qualifies : ∀ x, manner x → quality x)
    (v : habit virtue ∧ good virtue) (f : habit vice ∧ ¬ good vice) :
    quality virtue ∧ quality vice ∧ ¬ (∀ x, quality x → good x) := by
  have left := MoralHabit.habit_in_the_qualitative_sense habit disposition manner quality virtue disposes stands qualifies v.1
  have right := MoralHabit.habit_in_the_qualitative_sense habit disposition manner quality vice disposes stands qualifies f.1
  exact ⟨left, right, fun h => f.2 (h vice right)⟩

/-- Aquinas's reply distinguishes order in place, an aptitude in preparation, and
achieved possession. A change of posture need not change knowledge, and completing
knowledge is possible while posture stays fixed. -/
theorem the_order_of_a_students_parts_in_place_does_not_determine_his_degree_of_knowledge :
    let position := fun s : Bool × Bool => s.1
    let complete := fun s : Bool × Bool => s.2
    (position (false, false) = position (false, true) ∧ complete (false, false) ≠ complete (false, true)) ∧
    (position (false, true) ≠ position (true, true) ∧ complete (false, true) = complete (true, true)) := by decide

/-- In the Metaphysics lecture the third division is shape of the quantitative
whole; in this reply it is perfected disposition. The same ordering words need
not yield the same categorical assignments in the two expositions. -/
inductive Aspect where
  | place | power | form
  deriving DecidableEq

inductive Reading where
  | position | aptitude | perfection | powersOfParts | quantitativeFigure
  deriving DecidableEq

def sumReading : Aspect → Reading
  | .place => .position
  | .power => .aptitude
  | .form => .perfection

def lectureReading : Aspect → Reading
  | .place => .position
  | .power => .powersOfParts
  | .form => .quantitativeFigure

theorem the_summa_and_the_metaphysics_lecture_share_the_spatial_case_but_distinguish_form_differently :
    sumReading .place = lectureReading .place ∧ sumReading .power ≠ lectureReading .power ∧
    sumReading .form ≠ lectureReading .form ∧ ¬ (∀ a, sumReading a = lectureReading a) := by
  exact ⟨rfl, by decide, by decide, fun h => (by decide : sumReading .form ≠ lectureReading .form) (h .form)⟩

/-- Augustine's garment can receive the wearer's shape. The use of the word
habitus in Philippians does not permit every property of clothing, including
its accidental union, to pass over into the Christological application. -/
theorem augustines_clothing_example_does_not_make_every_application_of_habitus_an_accidental_union
    {C : Type} (wisdom food ring garment incarnation : C) (changed changesReceiver accidental : C → Prop)
    (w : ¬ changed wisdom ∧ changesReceiver wisdom) (f : changed food ∧ changesReceiver food)
    (r : ¬ changed ring ∧ ¬ changesReceiver ring) (g : changed garment ∧ ¬ changesReceiver garment)
    (i : changed incarnation ∧ ¬ changesReceiver incarnation) (external : accidental garment) (personal : ¬ accidental incarnation) :
    (changed garment ∧ ¬ changesReceiver garment ∧ accidental garment) ∧
    (changed incarnation ∧ ¬ changesReceiver incarnation ∧ ¬ accidental incarnation) ∧
    ¬ (∀ x, changed x → ¬ changesReceiver x → accidental x) := by
  have limit := PersonalBelongingAndAccidentalUnion.the_garment_comparison_transfers_a_direction_of_change_without_transferring_accidental_union
    wisdom food ring garment incarnation changed changesReceiver accidental w f r g i external personal
  exact ⟨limit.1, ⟨i.1, i.2, personal⟩, limit.2.2⟩

/-- Hard to dislodge allows for loss. It does not by itself put an item in the
independent category of wearing or having equipment. -/
theorem a_quality_hard_to_displace_can_persist_through_one_change_and_still_be_lost :
    let present := fun disturbance : Nat => disturbance < 3
    present 0 ∧ present 1 ∧ ¬ present 3 ∧ ¬ (∀ n, present n) := by
  exact ⟨by decide, by decide, by decide, fun h => (by decide : ¬ ((3:Nat) < 3)) (h 3)⟩

end Aquinas.TheWearersCloakAndTheStudentsKnowledge
