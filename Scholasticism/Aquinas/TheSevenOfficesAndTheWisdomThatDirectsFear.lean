import Scholasticism.Aquinas.MoralGifts

namespace Aquinas.TheSevenOfficesAndTheWisdomThatDirectsFear

/-- I-II.68.4 s.c. and co. Existence requires all seven cases as well as the injectivity proved earlier. Uniqueness belongs to this division of offices and does not license restricting later applications of any gift to just one object. -/
theorem each_of_isaiahs_seven_received_names_has_one_office_in_this_division
    (g : MoralGifts.Gift) :
    ∃ o, MoralGifts.giftFor o = g ∧ ∀ p, MoralGifts.giftFor p = g → p = o := by
  let office : MoralGifts.Gift → MoralGifts.Office
    | .understanding => .speculativeApprehension
    | .counsel => .practicalInquiry
    | .wisdom => .speculativeJudgment
    | .knowledge => .practicalJudgment
    | .piety => .dutyToOthers
    | .fortitude => .firmnessInDanger
    | .fear => .restraintOfDesire
  have assigned : MoralGifts.giftFor (office g) = g := by cases g <;> rfl
  exact ⟨office g, assigned, fun p h =>
    MoralGifts.seven_gifts_have_distinct_offices p (office g) (h.trans assigned.symm)⟩

/-- I-II.68.4 arg. 1 and ad 1. The skill of a principal maker may concern a product even when the implement shares no such skill. In the question the infused gifts concern the recipient's good life. -/
theorem a_principal_artificers_skill_does_not_require_the_same_art_in_the_instrument
    {A W : Type} (maker tool : A) (work : W) (makes used skilled : A → W → Prop)
    (author : makes maker work ∧ skilled maker work)
    (instrument : used tool work ∧ ¬ skilled tool work) :
    (∃ a, makes a work ∧ skilled a work) ∧ ¬ (∀ a, used a work → skilled a work) :=
  ⟨⟨maker, author⟩, fun all => instrument.2 (all tool instrument.1)⟩

/-- I-II.68.4 arg. 1 and ad 1. Both temperance and the gift of fear can dispose someone to withdraw from a harmful pleasure. The end of reason and reverence for God specify the response differently. -/
theorem two_motives_for_refusing_a_disordered_pleasure_can_govern_the_same_outward_deed
    {D M : Type} (refusal : D) (reason reverence : M) (eligible : D → M → Prop)
    (temperance : eligible refusal reason) (fear : eligible refusal reverence)
    (distinct : reason ≠ reverence) :
    (eligible refusal reason ∧ eligible refusal reverence) ∧
      ¬ (∀ d x y, eligible d x → eligible d y → x = y) :=
  ⟨⟨temperance, fear⟩, fun unique => distinct (unique refusal reason reverence temperance fear)⟩

/-- I-II.68.4 arg. 2 and ad 2. The move from the language of father and country to doing good for all rests on God's fatherhood of all and a premise that reverence extends to those related to the father. -/
theorem reverence_for_a_common_father_extends_piety_to_all_who_stand_under_him
    {P : Type} (belongs serves : P → Prop) (allChildren : ∀ p, belongs p)
    (duty : ∀ p, belongs p → serves p) : ∀ p, serves p :=
  fun p => duty p (allChildren p)

/-- I-II.68.4 arg. 3 and ad 3. The artisan's contact with a tool illustrates a requirement for motion. The further identification of the roots as faith, hope and charity is a theological premise. -/
theorem the_union_presupposed_by_divine_motion_has_an_asymmetric_role
    {P : Type} (follows united faith hope charity : P → Prop)
    (contact : ∀ p, follows p → united p)
    (roots : ∀ p, united p → faith p ∧ hope p ∧ charity p) :
    (∀ p, follows p → faith p ∧ hope p ∧ charity p) ∧
      (∀ p, ¬ united p → ¬ follows p) :=
  ⟨fun p moved => roots p (contact p moved), fun p apart moved => apart (contact p moved)⟩

/-- I-II.68.4 arg. 4 and ad 4. The good for whose sake someone withdraws and the evil from which that person withdraws occupy different object positions. -/
theorem evil_receded_from_for_gods_sake_does_not_make_god_the_evil_feared
    {O : Type} (god evil : O) (bad respected shunned : O → Prop)
    (good : ¬ bad god) (reverence : respected god) (threat : bad evil ∧ shunned evil)
    (asEvil : ∀ o, shunned o → bad o) :
    (respected god ∧ ¬ shunned god) ∧ evil ≠ god :=
  ⟨⟨reverence, fun h => good (asEvil god h)⟩, fun eq => good (eq ▸ threat.1)⟩

/-- I-II.68.4 arg. 5 and ad 5. No eighth gift is required to direct fear if a single source can direct both understanding and fear. Their diverse offices do not impose injectivity on the relation of direction. -/
theorem one_wisdom_can_direct_both_intellectual_understanding_and_affective_fear
    (directs : MoralGifts.Gift → MoralGifts.Gift → Prop)
    (intellectual : directs .wisdom .understanding) (affective : directs .wisdom .fear) :
    (directs .wisdom .understanding ∧ directs .wisdom .fear) ∧
      ¬ (∀ a b c, directs a b → directs a c → b = c) := by
  refine ⟨⟨intellectual, affective⟩, fun exclusive => ?_⟩
  cases exclusive _ _ _ intellectual affective

/-- I–II.68.4 co., compared with II-II.8.6 ad 3. A gift can have a unique
office in this enumeration and still apply to both speculative and
practical matters in a later classification by object. -/
theorem one_specified_office_does_not_restrict_understanding_to_a_single_domain :
    ∃ applies : MoralGifts.Gift → Bool → Prop,
      applies .understanding true ∧ applies .understanding false ∧
      ∀ o, MoralGifts.giftFor o = .understanding → o = .speculativeApprehension := by
  exact ⟨fun g _ => g = .understanding, rfl, rfl, fun o assigned =>
    MoralGifts.seven_gifts_have_distinct_offices o .speculativeApprehension assigned⟩

end Aquinas.TheSevenOfficesAndTheWisdomThatDirectsFear
