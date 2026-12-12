import Scholasticism.Aquinas.KnowledgeHabitAndTheDifferentMeasuresOfAContinuingPassionDisputed

namespace Aquinas.TheMeasureOfAngerThePenaltyAndTheVirtuousActDisputed

/-- II-II.157.1, arg. 1. The objector links anger, the desire for redress and the external penalty. The first article’s distinction between the immediate objects allows both habits to contribute to a common outcome without identifying them. -/
theorem a_shared_outcome_of_restrained_response_does_not_identify_the_habits_producing_it
    {V O E : Type}
    (immediate : V → O)
    (contributes : V → E → Prop)
    (meek clem : V)
    (restrained : E)
    (difference : immediate meek ≠ immediate clem)
    (common : contributes meek restrained ∧ contributes clem restrained) :
    ∃ e, contributes meek e ∧ contributes clem e ∧ meek ≠ clem := Aquinas.ClemencyAndMeekness.meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes immediate contributes meek clem restrained difference common

/-- II-II.157.1, arg. 2. The objector reads Cicero as making hatred the immediate object of clemency and invokes Augustine on anger as a source of hatred. Recognizing hatred as an obstacle leaves the external penalty as clemency’s immediate object. -/
theorem a_passion_that_impedes_a_virtues_act_can_differ_from_its_immediate_object
    {O : Type}
    (impedes : O → Prop)
    (hatred penalty directObject : O)
    (obstacle : impedes hatred)
    (external : directObject = penalty)
    (distinct : hatred ≠ penalty) :
    ∃ x, impedes x ∧ x ≠ directObject := ⟨hatred,obstacle,fun eq => distinct (eq.trans external)⟩

/-- II-II.157.1, arg. 3. The objection argues that cruelty has just one properly opposed virtue. Its inference requires both habits to stand in that very opposition to cruelty. The reply later distinguishes their proper opposites. -/
theorem the_inference_from_a_common_opposite_requires_uniqueness_as_well_as_proper_opposition
    {V F : Type}
    (properlyOpposed : V → F → Prop)
    (meek clem : V)
    (cruelty : F)
    (first : properlyOpposed meek cruelty)
    (second : properlyOpposed clem cruelty)
    (unique : ∀ v w f, properlyOpposed v f → properlyOpposed w f → v = w) :
    meek = clem := unique meek clem cruelty first second

/-- II-II.157.1, s. c.. Seneca’s definition of clemency requires authority over the other person. Meekness between peers supplies a separating instance when that relation is absent. -/
theorem a_peer_can_practice_meekness_where_the_superior_relation_required_by_senecas_definition_is_absent
    {P : Type}
    (meekToward clementToward superior : P → P → Prop)
    (one other : P)
    (peer : ¬ superior one other)
    (gentle : meekToward one other)
    (jurisdiction : ∀ p q, clementToward p q → superior p q) :
    ∃ p q, meekToward p q ∧ ¬ clementToward p q := ⟨one,other,gentle,fun h => peer (jurisdiction one other h)⟩

/-- II-II.157.1, ad 1. Aquinas distinguishes the desire for vindication from the external penalty. Since the two immediate objects differ, the habits with those immediate objects also differ. -/
theorem distinct_immediate_objects_separate_moderation_of_a_desire_and_moderation_of_a_penalty
    {V O : Type}
    (immediate : V → O)
    (meek clem : V)
    (appetite penalty : O)
    (internal : immediate meek = appetite)
    (external : immediate clem = penalty)
    (distinct : appetite ≠ penalty) :
    meek ≠ clem := fun h => distinct (internal.symm.trans ((congrArg immediate h).trans external))

/-- II-II.157.1, ad 2. Aquinas distinguishes willing another person’s suffering in itself from accepting a penalty for justice or correction. Given his account of a loving agent and these two possibilities, a penalty that is willed must have a further end. -/
theorem loving_the_other_person_makes_another_end_necessary_to_willing_their_penalty
    {A : Type}
    (willsPenalty forItself forAnotherEnd loves : A → Prop)
    (choice : A)
    (love : loves choice)
    (act : willsPenalty choice)
    (aversion : ∀ a, loves a → ¬ forItself a)
    (ends : ∀ a, willsPenalty a → forItself a ∨ forAnotherEnd a) :
    forAnotherEnd choice := (ends choice act).resolve_left (aversion choice love)

/-- II-II.157.1, ad 3. Aquinas uses Seneca’s distinction between possessing a ground for judgment and keeping due measure. Cruelty in a case with a ground and an excessive response defeats the inference from having grounds to acting without cruelty. This is separate from his further class of delight in suffering itself. -/
theorem a_ground_for_penalty_does_not_exclude_cruelty_when_the_measure_is_exceeded
    {A : Type}
    (hasGround exceeds cruel : A → Prop)
    (ruling : A)
    (cause : hasGround ruling)
    (excess : exceeds ruling)
    (classification : ∀ a, hasGround a → exceeds a → cruel a) :
    ¬ (∀ a, hasGround a → ¬ cruel a) := fun h => h ruling cause (classification ruling cause excess)

/-- II-II.157.2, arg. 1. The objection regards severity as a virtue opposed to both clemency and meekness. If true opposition required incompatible responses in the same situation, two prescriptions that never apply to the same case would not establish such an opposition. -/
theorem calling_two_virtues_contrary_merely_because_one_lowers_a_penalty_overlooks_the_circumstances
    {C : Type}
    (demandsFirmness demandsLenity : C → Prop)
    (separation : ∀ c, demandsFirmness c → ¬ demandsLenity c) :
    ¬ (∃ c, demandsFirmness c ∧ demandsLenity c) := fun ⟨c,f,l⟩ => separation c f l

theorem a_decrease_from_excess_may_land_exactly_on_the_rational_mean : (3 : Nat) < 5 ∧ ¬ (3 : Nat) < 3 := by decide

/-- II-II.157.2, arg. 3. The objection combines Matthew 5 and Galatians 5 with the difference between habits, acts and fruits. A name borne by a habit and by its operation need not put its two bearers in the same category. -/
theorem the_appearance_of_meekness_among_the_beatitudes_does_not_exclude_a_habit_called_meekness
    {N H A : Type}
    (nameHabit : H → N)
    (nameAct : A → N)
    (produces : H → A → Prop)
    (gentleHabit : H)
    (gentleAct : A)
    (meekness : N)
    (habit : nameHabit gentleHabit = meekness)
    (act : nameAct gentleAct = meekness)
    (exercise : produces gentleHabit gentleAct) :
    ∃ h a, produces h a ∧ nameHabit h = nameAct a := ⟨gentleHabit,gentleAct,exercise,habit.trans act.symm⟩

/-- II-II.157.2, s. c.. The contrary names good persons who exercise leniency. Their example shows that a habit is exercised by a good person. To classify the habit as a virtue from the cited account one also needs its role in making its bearer and the work good. -/
theorem senecas_good_persons_are_examples_while_the_aristotelian_criterion_applies_to_the_habit_that_makes_them_and_their_works_good
    {H P : Type}
    (exercises : P → H → Prop)
    (goodPerson : P → Prop)
    (perfectsAgent perfectsAct virtue : H → Prop)
    (leniency : H)
    (witness : P)
    (seneca : goodPerson witness ∧ exercises witness leniency)
    (efficacy : perfectsAgent leniency ∧ perfectsAct leniency)
    (account : ∀ h, perfectsAgent h → perfectsAct h → virtue h) :
    (∃ p, goodPerson p ∧ exercises p leniency) ∧ virtue leniency := ⟨⟨witness,seneca⟩,account leniency efficacy.1 efficacy.2⟩

/-- II-II.157.2, ad 1. Aquinas assigns severity and clemency to different circumstances. A single case cannot instantiate both under a partition by whether the full penalty remains due. Both prescriptions can be satisfied across the partition. -/
theorem right_reason_can_require_firmness_in_one_case_and_a_lesser_penalty_in_another
    {C : Type}
    (fullDue applyFull mitigate : C → Prop)
    (ordinary exceptionCase : C)
    (ordinaryDue : fullDue ordinary)
    (exceptionDue : ¬ fullDue exceptionCase)
    (severity : ∀ c, fullDue c → applyFull c)
    (clemency : ∀ c, ¬ fullDue c → mitigate c) :
    applyFull ordinary ∧ mitigate exceptionCase ∧ ordinary ≠ exceptionCase := ⟨severity ordinary ordinaryDue,clemency exceptionCase exceptionDue,fun h => exceptionDue (h ▸ ordinaryDue)⟩

/-- II-II.157.2, ad 2. Aquinas contrasts a lower penalty relative to the general legal schedule with a deficiency relative to reason. His distinction between clemency and remission of a genuinely due penalty turns on which measure is used. -/
theorem a_penalty_below_the_general_schedule_can_equal_the_measure_due_in_this_case
    (actual general due : Nat)
    (reduction : actual < general)
    (measure : actual = due) :
    actual < general ∧ ¬ actual < due ∧ ¬ due < actual := ⟨reduction,(Aquinas.MoralVirtueMean.agreement_with_measure actual due).mp measure⟩

/-- II-II.157.2, ad 3. The reply assigns virtue to the habit, beatitude to its act and fruit to the delight of the act. In the earlier theology of fruits, a fitting final act produced by the Spirit can receive the name of fruit through the delight of its operation. -/
theorem the_delight_of_an_act_of_meekness_fits_the_earlier_account_of_spiritual_fruit
    {A : Type}
    (fromSpirit fitting delights finalAct fruit : A → Prop)
    (gentleAct : A)
    (operation : fromSpirit gentleAct ∧ fitting gentleAct ∧ finalAct gentleAct)
    (joy : ∀ a, fitting a → delights a)
    (figure : ∀ a, fromSpirit a → finalAct a → delights a → fruit a) :
    fruit gentleAct := Aquinas.MoralFruits.a_spiritual_fruit_is_an_operation_of_its_principle fromSpirit fitting delights finalAct fruit gentleAct operation joy figure

end Aquinas.TheMeasureOfAngerThePenaltyAndTheVirtuousActDisputed
