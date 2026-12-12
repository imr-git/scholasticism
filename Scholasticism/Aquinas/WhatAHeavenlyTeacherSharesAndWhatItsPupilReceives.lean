import Scholasticism.Lombard.BodiesAndOrdersArguments
import Scholasticism.Lombard.MissionsAndGuardiansArguments
import Scholasticism.Aquinas.TheEarthlyTeacherAndTheDirectionOfAngelicIllumination

namespace Aquinas.Prima

/-- ST I. 106.4, arg. 1 The objection from a universal conception. -/
theorem the_greater_unity_of_a_conception_implies_greater_scope_only_if_scope_and_mode_increase_together
    (Knower Truth : Type)
    (higher lower : Knower)
    (mode : Knower → Nat)
    (knows : Knower → Truth → Prop)
    (clarity : mode lower < mode higher)
    (sameObjects : ∀ t, knows higher t ↔ knows lower t)
    : mode higher ≠ mode lower ∧ ¬ (∃ t, knows higher t ∧ ¬ knows lower t) := by
  exact ⟨(Nat.ne_of_lt clarity).symm,fun ⟨t,k,n⟩ => n ((sameObjects _).1 k)⟩

/-- ST I. 106.4, arg. 2 The report in Lombard II.11. -/
theorem the_two_histories_reported_by_lombard_distinguish_an_advance_herald_from_a_later_recipient_of_the_completed_news
    (Angel : Type)
    (herald lower : Angel)
    (informed fullBefore fullAfter : Angel → Prop)
    (prior : informed herald)
    (incomplete : ¬ fullBefore herald)
    (excluded : ¬ informed lower)
    (condition : ∀ a, fullBefore a → informed a)
    (manifest : ∀ a, fullAfter a)
    : (∃ a, informed a ∧ ¬ fullBefore a ∧ fullAfter a) ∧ (∃ a, ¬ informed a ∧ ¬ fullBefore a ∧ fullAfter a) ∧ herald ≠ lower := by
  have histories := Lombard.the_heralds_partial_advance_disclosure_and_the_other_angels_later_discovery_can_both_end_in_full_knowledge_of_the_event herald lower informed fullBefore fullAfter prior incomplete excluded condition manifest
  exact ⟨histories.1,histories.2.1,histories.2.2.1⟩

/-- ST I. 106.4, arg. 2 Two questions at the ascension. -/
theorem a_request_to_identify_the_king_or_explain_his_garments_need_not_express_ignorance_of_everything_about_him
    (Truth : Type)
    (event manner : Truth)
    (divine disclosed known announces : Truth → Prop)
    (message : disclosed event)
    (detail : ¬ disclosed manner)
    (further : divine manner)
    (access : ∀ p, known p ↔ disclosed p)
    (able : ∀ p, known p → announces p)
    : (known event ∧ announces event) ∧ ¬ known manner ∧ event ≠ manner := by
  exact an_angel_can_be_commissioned_to_announce_the_incarnation_without_knowing_every_particular_of_its_manner Truth event manner divine disclosed known announces message detail further access able

/-- ST I. 106.4, arg. 3 Can a teacher have anything left to give?. -/
theorem passing_on_everything_currently_known_exhausts_future_instruction_only_if_the_teacher_receives_nothing_new
    (Truth : Type)
    (fresh : Truth)
    (before afterward passed : Truth → Prop)
    (complete : ∀ t, before t → passed t)
    (later : afterward fresh)
    (novel : ¬ before fresh)
    : (∀ t, before t → passed t) ∧ (∃ t, afterward t ∧ ¬ before t) ∧ ¬ (∀ t, afterward t → before t) := by
  exact ⟨complete,⟨fresh,later,novel⟩,fun all => novel (all _ later)⟩

/-- ST I. 106.4, s. c. A common gift can give one order its name. -/
theorem the_knowledge_that_names_the_cherubim_need_not_be_their_exclusive_possession
    (Choir Gift : Type)
    (cherub seraph : Choir)
    (knowledge : Gift)
    (has namedFor : Choir → Gift → Prop)
    (name : namedFor cherub knowledge)
    (share : has seraph knowledge)
    (different : seraph ≠ cherub)
    : namedFor cherub knowledge ∧ ¬ (∀ a, has a knowledge → a = cherub) := by
  exact Lombard.a_gift_that_names_one_order_can_belong_to_another_order cherub seraph knowledge has namedFor name share different

/-- ST I. 106.4, s. c. Gregory’s qualification concerning charity. -/
theorem an_office_held_through_anothers_charity_may_remain_unavailable_as_ones_own_office_in_gregorys_homily
    (Order Gift : Type)
    (ruler fellow : Order)
    (office : Gift)
    (owns shares : Order → Gift → Prop)
    (loves : Order → Order → Prop)
    (proper : owns ruler office ∧ ¬ owns fellow office)
    (charity : loves fellow ruler)
    (union : ∀ a b g, loves a b → owns b g → shares a g)
    : (shares fellow office ∧ ¬ owns fellow office) ∧ ¬ (∀ a g, shares a g → owns a g) := by
  have h := union _ _ _ charity proper.1
  exact ⟨⟨h,proper.2⟩,fun all => proper.2 (all _ _ h)⟩

/-- ST I. 106.4, co. A single truth in a teacher and a pupil. -/
theorem one_pupils_receipt_of_every_truth_shared_by_the_teacher_can_leave_the_teacher_superior_in_the_manner_of_understanding
    (Angel Truth : Type)
    (master pupil : Angel)
    (receives shares learns : Angel → Truth → Prop)
    (clearer : Angel → Angel → Prop)
    (sends : ∀ a t, receives a t → shares a t)
    (lesson : ∀ t, shares master t → learns pupil t)
    (rank : clearer master pupil)
    (gift : ∃ t, receives master t)
    : (∀ t, receives master t → learns pupil t) ∧ (∃ t, learns pupil t ∧ clearer master pupil) := by
  have one := fun t h => shared_truth_and_unequal_intellectual_perfection_are_compatible Angel Truth master pupil t receives shares learns clearer h sends lesson rank
  obtain ⟨t,source⟩ := gift
  exact ⟨fun t h => (one t h).1,⟨t,one t source⟩⟩

/-- ST I. 106.4, ad 1 The measure of universality. -/
theorem the_same_truths_can_be_known_in_one_more_unified_conception_and_in_several_particular_conceptions
    (Truth Concept : Type)
    (first second : Truth)
    (higher lower : Truth → Concept)
    (unity : higher first = higher second)
    (division : lower first ≠ lower second)
    : first ≠ second ∧ (∃ x y, higher x = higher y ∧ lower x ≠ lower y) ∧ ¬ (∃ f : Concept → Concept, ∀ x, lower x = f (higher x)) := by
  refine ⟨fun e => division (congrArg lower e),⟨first,second,unity,division⟩,?_⟩
  intro ⟨f,h⟩
  exact division ((h first).trans ((congrArg f unity).trans (h second).symm))

/-- ST I. 106.4, ad 2 How Aquinas qualifies the Master’s lower angels. -/
theorem a_genuine_progress_in_the_knowledge_of_the_incarnation_can_begin_from_partial_prior_knowledge_in_the_inferior_angel
    (beforeHigher beforeLower laterLower : Nat)
    (prior : 0 < beforeLower)
    (hierarchy : beforeLower < beforeHigher)
    (fulfilment : beforeLower < laterLower)
    : (0 < beforeLower ∧ beforeLower < laterLower) ∧ beforeLower ≠ beforeHigher ∧ ¬ (beforeLower < laterLower → beforeLower = 0) := by
  exact ⟨⟨prior,fulfilment⟩,Nat.ne_of_lt hierarchy,fun all => Nat.ne_of_gt prior (all fulfilment)⟩

/-- ST I. 106.4, ad 3 New objects of instruction until judgment. -/
theorem future_instruction_can_continue_up_to_judgment_even_when_every_divine_disclosure_received_at_each_earlier_stage_is_shared
    (Truth : Type)
    (lastStage : Nat)
    (receives shares : Nat → Truth → Prop)
    (communication : ∀ n t, receives n t → shares n t)
    (novelty : ∀ n, n < lastStage → (∃ t, receives (n + 1) t ∧ ¬ receives n t))
    : ∀ n, n < lastStage → (∃ t, shares (n + 1) t ∧ ¬ receives n t) := by
  intro n h
  obtain ⟨t,new,old⟩ := novelty _ h
  exact ⟨t,communication _ _ new,old⟩

end Aquinas.Prima
