import Scholasticism.Lombard.EssenceAndOriginArguments
namespace Lombard

/-- I.6.1 §1. The newly acquired human decision is the excluded model. -/
theorem an_acquired_will_to_beget_would_require_mutability {Time : Type}
    (wills : Time → Prop)
    (former latter : Time)
    (immutable : ∀ t u, wills t ↔ wills u) :
    ¬ (¬ wills former ∧ wills latter) := by
  intro acquired
  exact acquired.1 ((immutable latter former).mp acquired.2)

/-- I.6.1 §2. The opponent’s inference would also make the Father cause his own deity by choice. -/
theorem the_counterquestion_rejects_voluntary_constitution_of_deity {Fact : Type}
    (deity : Fact)
    (willinglyHeld producedByChoice : Fact → Prop)
    (unreluctant : willinglyHeld deity)
    (underived : ¬ producedByChoice deity) :
    ¬ (∀ f, willinglyHeld f → producedByChoice f) := by
  intro trap
  exact underived (trap deity unreluctant)

/-- I.6. The dialogue excludes external necessitation and then excludes an antecedent decision because rational willing presupposes wisdom. The dialogue explicitly identifies the Son as Wisdom. SCTA pll1d6c1-d1e3479. -/
theorem rational_willing_cannot_precede_the_wisdom_it_already_presupposes {Moment : Type}
    (hasWisdom rationallyWills : Moment → Prop)
    (priorWill needCompulsion : Prop)
    (reason : ∀ t, rationallyWills t → hasWisdom t)
    (priority : priorWill → ∃ t, rationallyWills t ∧ ¬ hasWisdom t)
    (divine : ¬ needCompulsion) :
    ¬ priorWill ∧ ¬ needCompulsion := by
  refine ⟨?_,divine⟩
  intro earlier
  obtain ⟨t,wills,absent⟩ := priority earlier
  exact absent (reason t wills)

/-- I.6. The human acquisition of a will supplies Augustine’s illustration of change. Applying that temporal history to Eunomius’s account of the Son would require mutability in God. SCTA pll1d6c1-d1e3499. -/
theorem the_acquisition_of_an_intention_in_a_human_yields_no_instance_of_an_acquired_divine_intention {Time : Type}
    (old now : Time)
    (human divine : Time → Prop)
    (history : ¬ human old ∧ human now)
    (fixed : ∀ t s, divine t ↔ divine s) :
    (∃ t s, ¬ human t ∧ human s) ∧ ¬ (¬ divine old ∧ divine now) ∧ ¬ (∀ t, divine t ↔ human t) := by
  have unchanging := an_acquired_will_to_beget_would_require_mutability divine old now fixed
  refine ⟨⟨old,now,history⟩,unchanging,?_⟩
  intro matchAll
  exact unchanging ⟨fun value => history.1 ((matchAll old).1 value),(matchAll now).2 history.2⟩

/-- I.6. The objector would infer an unwilling deity suffers misery and that a willing deity chooses itself into being. The counterquestion rules out the consequences through two distinct premises. SCTA pll1d6c1-d1e3522. -/
theorem the_two_horns_of_the_counterquestion_exclude_divine_misery_and_voluntary_self_constitution_on_separate_grounds {Fact : Type}
    (deity : Fact)
    (willing reluctant caused : Fact → Prop)
    (misery : Prop)
    (positive : willing deity)
    (noOrigin : ¬ caused deity)
    (refusal : reluctant deity → misery)
    (blessed : ¬ misery) :
    (¬ reluctant deity ∧ willing deity) ∧ ¬ (∀ f, willing f → caused f) := by
  exact ⟨⟨fun r => blessed (refusal r),positive⟩,the_counterquestion_rejects_voluntary_constitution_of_deity deity willing caused positive noOrigin⟩

/-- I.6. The Master first distinguishes the objects of knowing and willing, then the objects of foreknowledge and predestination. Both comparisons work even on the stated identity of essential divine reality. SCTA pll1d6c1-d1e3546. -/
theorem the_common_reality_of_knowledge_and_will_does_not_force_identical_ranges_for_foreknowledge_and_predestination {Reality Object : Type}
    (knowledge will : Reality)
    (fault : Object)
    (knows approves foreknows destines good : Object → Prop)
    (unity : knowledge = will)
    (known : knows fault ∧ foreknows fault)
    (defect : ¬ good fault)
    (limits : (∀ x, approves x → good x) ∧ (∀ x, destines x → good x)) :
    knowledge = will ∧ (∃ x, knows x ∧ ¬ approves x) ∧ (∃ x, foreknows x ∧ ¬ destines x) := by
  exact ⟨unity,knowledge_and_will_have_distinct_object_ranges fault knows approves good known.1 defect limits.1,knowledge_and_will_have_distinct_object_ranges fault foreknows destines good known.2 defect limits.2⟩

/-- I.6. The objection transfers natural explanation of deity or sonship to an efficient choice by substituting will for nature. Identity of the underlying reality does not supply the equivalence of these explanatory predicates. SCTA pll1d6c1-d1e3543. -/
theorem the_natural_and_voluntary_explanations_are_not_interchangeable_simply_because_divine_nature_and_will_are_one {Reality : Type}
    (nature will : Reality)
    (whatGodIs : Reality → Prop)
    (deityFromDecision : Reality → Prop)
    (one : nature = will)
    (natural : whatGodIs nature)
    (underived : ¬ deityFromDecision will) :
    (whatGodIs will ∧ ¬ deityFromDecision nature) ∧ ¬ (∀ x, whatGodIs x → deityFromDecision x) := by
  exact ⟨⟨one ▸ natural,one.symm ▸ underived⟩,fun transfer => underived (transfer will (one ▸ natural))⟩

/-- I.6. Lombard accepts a willing Father as he accepts the powerful good and wise Father. He expressly excludes both a will newly acquired in God and willing before the Father is God. SCTA pll1d6c1-d1e3551. -/
theorem the_father_can_be_willing_powerful_good_and_wise_in_begetting_without_being_willing_before_he_is_god {Time : Type}
    (now : Time)
    (isGod willing powerful good wise begets : Time → Prop)
    (priorChoice : Prop)
    (birth : begets now)
    (presence : ∀ t, begets t → isGod t)
    (simple : ∀ t, isGod t → willing t ∧ powerful t ∧ good t ∧ wise t)
    (neverBefore : ∀ t, isGod t)
    (priority : priorChoice → ∃ t, willing t ∧ ¬ isGod t) :
    (willing now ∧ powerful now ∧ good now ∧ wise now) ∧ ¬ priorChoice := by
  refine ⟨simple now (presence now birth),?_⟩
  intro first
  obtain ⟨t,_,before⟩ := priority first
  exact before (neverBefore t)

/-- I.6. The appeal to the Ephesians commentary juxtaposes the Son who always was with his Father and believers whose adoption was predestined. The latter temporal pattern does not apply to natural sonship. SCTA pll1d6c1-d1e3551. -/
theorem jeromes_contrast_between_the_son_and_those_predestined_for_adoption_does_not_put_a_decree_before_natural_sonship {Time : Type}
    (earlier later : Time)
    (sonPresent generates wills adopted : Time → Prop)
    (priorDecree : Prop)
    (alwaysSon : ∀ t, sonPresent t)
    (voluntary : ∀ t, generates t → wills t)
    (earlierWill : priorDecree → ∃ t, wills t ∧ ¬ sonPresent t)
    (history : ¬ adopted earlier ∧ adopted later) :
    ((∀ t, generates t → wills t) ∧ ¬ priorDecree) ∧ (∃ t s, ¬ adopted t ∧ adopted s) ∧ ¬ (∀ t, adopted t ↔ sonPresent t) := by
  have eternal := willing_is_present_without_deliberative_priority wills sonPresent generates priorDecree alwaysSon voluntary earlierWill
  exact ⟨eternal,⟨earlier,later,history⟩,fun same => history.1 ((same earlier).2 (alwaysSon earlier))⟩

/-- I.6. Hilary transmits condemnations of an unwilling Father and of making the Son by will as one of the creatures. Their conjunction leaves natural and willing generation available without making a creature. SCTA pll1d6c1-d1e3581. -/
theorem the_confessions_about_counsel_and_unwillingness_do_not_make_the_son_a_work_created_by_a_decision {Being : Type}
    (son : Being)
    (createdByChoice byNature : Being → Prop)
    (unwilling coerced unwillingByNecessity voluntary : Prop)
    (birth : byNature son)
    (distinction : byNature son → ¬ createdByChoice son)
    (free : voluntary ∧ ¬ unwilling)
    (coercion : (coerced → unwilling) ∧ (unwillingByNecessity → unwilling)) :
    (voluntary ∧ byNature son ∧ ¬ createdByChoice son) ∧ ¬ coerced ∧ ¬ unwillingByNecessity := by
  exact ⟨⟨free.1,birth,distinction birth⟩,fun c => free.2 (coercion.1 c),fun n => free.2 (coercion.2 n)⟩

/-- I.6. The fuller Latin explicitly derives one will for the three from unity of essence and the identity of divine being and willing. This is an authentic premise within the opponent’s inference. SCTA pll1d6c1-d1e3543. -/
theorem one_will_for_the_three_follows_from_the_common_essence_without_supplying_an_earlier_act_of_choice {Person Reality : Type}
    (father son spirit : Person)
    (nature will : Person → Reality)
    (common : nature father = nature son ∧ nature son = nature spirit)
    (simple : ∀ p, will p = nature p) :
    (will father = will son ∧ will son = will spirit) ∧ will father = will spirit := by
  have first := (simple father).trans (common.1.trans (simple son).symm)
  have second := (simple son).trans (common.2.trans (simple spirit).symm)
  exact ⟨⟨first,second⟩,first.trans second⟩

end Lombard
