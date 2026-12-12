import Scholasticism.Aquinas.MoralNecessity
import Scholasticism.Aquinas.IntellectPassionAndSelfMotion

namespace Aquinas.TheModesOfVoluntaryMotion

/-- I–II.10.1 arg. 1, s.c., co. and ad 1. What belongs to will by nature is not limited to the particular perfection of a single faculty. Truth and life give two sources within the common scope. -/
theorem the_natural_scope_of_willing_includes_goods_of_faculty_and_substance {Good : Type}
    (truth life : Good)
    (fitsIntellect fitsSubstance fitsNature naturallyWilled : Good → Prop)
    (knowing : fitsIntellect truth)
    (living : fitsSubstance life)
    (distinct : ¬ fitsIntellect life)
    (faculty : ∀ x, fitsIntellect x → fitsNature x)
    (being : ∀ x, fitsSubstance x → fitsNature x)
    (inclination : ∀ x, fitsNature x → naturallyWilled x) :
    truth ≠ life ∧ naturallyWilled truth ∧ naturallyWilled life ∧ ¬ (∀ x, naturallyWilled x → fitsIntellect x) := by
  obtain ⟨t,l⟩ := Aquinas.MoralNecessity.natural_inclination_to_truth_and_life fitsIntellect fitsSubstance fitsNature naturallyWilled truth life knowing living faculty being inclination
  exact ⟨fun h => distinct (h ▸ knowing), t, l, fun h => distinct (h _ l)⟩

/-- I–II.10.1 arg. 2 and ad 2. In Aquinas’s example fire retains heat both at its place and away from it. Its ascent occurs only when displaced. Volition in a finite subject likewise requires a disposition for exercise. -/
theorem one_form_can_persist_while_the_motion_that_follows_it_occurs_only_in_some_conditions {State : Type}
    (atPlace away : State)
    (hot displaced rises : State → Prop)
    (form : ∀ s, hot s)
    (rest : ¬ displaced atPlace)
    (out : displaced away)
    (naturalMotion : ∀ s, rises s ↔ displaced s) :
    atPlace ≠ away ∧ (hot atPlace ∧ hot away) ∧ rises away ∧ ¬ rises atPlace ∧ ¬ (∀ s, hot s → rises s) := by
  have no : ¬ rises atPlace := fun h => rest ((naturalMotion _).mp h)
  exact ⟨fun eq => rest (eq ▸ out), ⟨form _, form _⟩, (naturalMotion _).mpr out, no, fun h => no (h _ (form _))⟩

/-- I–II.10.1 arg. 3 and ad 3. A single genus of good can be instantiated by two distinct particular goods. Conformity to that common object does not fix which is taken. -/
theorem one_general_formal_object_can_admit_contrary_particular_choices {Option State : Type}
    (left right : Option)
    (here there : State)
    (chosen : State → Option)
    (good : Option → Prop)
    (one : chosen here = left)
    (two : chosen there = right)
    (apart : left ≠ right)
    (range : ∀ s, good (chosen s)) :
    good left ∧ good right ∧ here ≠ there ∧ ¬ (∃ x, ∀ s, chosen s = x) := by
  refine ⟨one ▸ range here, two ▸ range there, fun e => apart (one.symm.trans ((congrArg chosen e).trans two)), ?_⟩
  rintro ⟨x,h⟩
  exact apart (one.symm.trans ((h here).trans ((h there).symm.trans two)))

/-- I–II.10.2 arg. 1, s.c., co. and ad 1. The conditional applies while an act is exercised. Even an object without defect need not be considered on every occasion. -/
theorem a_good_which_specifies_every_actual_choice_under_a_description_need_not_be_attended_to_at_every_time {Good State : Type}
    (perfect : Good)
    (considers wills : State → Good → Prop)
    (exercises : State → Prop)
    (aversion : ∃ s, ¬ considers s perfect)
    (attention : ∀ s x, wills s x → considers s x)
    (specifies : ∀ s, exercises s → wills s perfect) :
    (∀ s, exercises s → wills s perfect) ∧ (∃ s, ¬ wills s perfect ∧ ¬ exercises s) ∧ ¬ (∀ s, wills s perfect) := by
  obtain ⟨s,no⟩ := Aquinas.MoralNecessity.an_object_does_not_necessitate_exercise considers wills perfect aversion attention
  exact ⟨specifies, ⟨s, no, fun h => no (specifies s h)⟩, fun all => no (all s)⟩

/-- I–II.10.2 arg. 2, co. and ad 2. An unmixed good has no aspect of defect. Two aspects of a particular good provide a counterexample to uniform acceptability; two states of a contingent claim test the parallel inference about intellect. -/
theorem good_under_one_consideration_can_fail_under_another_just_as_a_contingent_claim_can_change_truth_value {Aspect State : Type}
    (favorable defective : Aspect)
    (first second : State)
    (perfect particular : Aspect → Prop)
    (necessary contingent : State → Prop)
    (whole : ∀ x, perfect x)
    (yes : particular favorable)
    (no : ¬ particular defective)
    (always : ∀ s, necessary s)
    (thenTrue : contingent first)
    (thenFalse : ¬ contingent second) :
    favorable ≠ defective ∧ first ≠ second ∧ (∀ a, perfect a) ∧ ¬ (∀ a, particular a) ∧ (∀ s, necessary s) ∧ ¬ (∀ s, contingent s) := by
  exact ⟨fun eq => no (eq ▸ yes), fun eq => thenFalse (eq ▸ thenTrue), whole, fun all => no (all _), always, fun all => thenFalse (all _)⟩

/-- I–II.10.2 arg. 3 and ad 3. Life and existence are necessary for the human end. One possible means can be omitted in a realization of the end. Its instrumental relevance does not make it indispensable. -/
theorem wanting_an_end_extends_to_an_indispensable_condition_but_need_not_extend_to_every_possible_means {Plan : Type}
    (plan : Plan)
    (ends lives usesOptional : Plan → Prop)
    (realized : ends plan)
    (life : ∀ p, ends p → lives p)
    (alternative : ¬ usesOptional plan) :
    lives plan ∧ ¬ (∀ p, ends p → usesOptional p) ∧ ¬ (∀ p, lives p → usesOptional p) := by
  have alive := life _ realized
  exact ⟨alive, fun h => alternative (h _ realized), fun h => alternative (h _ alive)⟩

/-- I–II.10.3 arg. 1, s.c. and replies 1–2. The Pauline occurrence of desire and voluntary consent are separate descriptions. Residual rational control can be exercised even while the impulse persists. -/
theorem an_impulse_can_arise_without_consent_and_consent_can_be_withheld_before_the_impulse_abates {State : Type}
    (resists complies : State)
    (impulse consent rational : State → Prop)
    (arises : impulse resists)
    (endures : impulse complies)
    (free : rational resists)
    (refusal : ¬ consent resists)
    (submission : consent complies) :
    resists ≠ complies ∧ impulse complies ∧ (impulse resists ∧ rational resists ∧ ¬ consent resists) ∧ ¬ (∀ s, impulse s → consent s) ∧ ¬ (∀ s, ¬ consent s → ¬ impulse s) := by
  exact ⟨fun eq => refusal (eq ▸ submission), endures, ⟨arises, free, refusal⟩, fun h => refusal (h _ arises), fun h => h _ refusal arises⟩

/-- I–II.10.3 arg. 2, co. and ad 2. Given Aquinas’s division, total eclipse excludes voluntary action. If an actual choice remains the subject can resist, even where an impulse persists. -/
theorem the_absence_of_rational_choice_and_choice_with_capacity_to_resist_exhaust_the_two_cases {State : Type}
    (s : State)
    (bound free voluntary canResist : State → Prop)
    (division : bound s ∨ free s)
    (eclipse : ∀ x, bound x → ¬ voluntary x)
    (discretion : ∀ x, free x → canResist x) :
    (¬ voluntary s ∨ canResist s) ∧ ¬ (voluntary s ∧ ¬ canResist s) := by
  have h := Aquinas.MoralNecessity.passion_does_not_necessitate_an_act_of_will bound free voluntary canResist s division eclipse discretion
  exact ⟨Classical.or_iff_not_imp_left.mpr (fun nn => h (Classical.byContradiction nn)), fun bad => bad.2 (h bad.1)⟩

/-- I–II.10.3 arg. 3 and ad 3. The objection moves from the need for particular apprehension to the need for appetite conditioned by passion. Aquinas appeals to choice where reason resists passion. -/
theorem a_reasoned_choice_of_a_particular_good_can_take_place_without_a_concurring_passion {Action : Type}
    (act : Action)
    (particular perceived chosen passionSupports : Action → Prop)
    (object : particular act)
    (appraisal : perceived act)
    (decision : chosen act)
    (without : ¬ passionSupports act) :
    (∃ x, particular x ∧ perceived x ∧ chosen x) ∧ ¬ (∀ x, particular x → chosen x → passionSupports x) := by
  exact ⟨⟨act, object, appraisal, decision⟩, fun all => without (all _ object decision)⟩

/-- I–II.10.4 arg. 1 and 3, s.c., co. and ad 1 and 3. Given efficacious motion to an act, the opposite cannot be conjoined with that motion. The consequent by itself can fail in another admissible order. -/
theorem efficacy_in_every_possible_order_does_not_make_one_particular_choice_necessary_in_all_orders {Order : Type}
    (actual alternate : Order)
    (moved wills : Order → Prop)
    (current : moved actual)
    (efficacy : ∀ w, moved w → wills w)
    (possibleOtherwise : ¬ wills alternate) :
    (∀ w, ¬ (moved w ∧ ¬ wills w)) ∧ wills actual ∧ ¬ moved alternate ∧ actual ≠ alternate ∧ ¬ (∀ w, wills w) := by
  have choice := efficacy _ current
  exact ⟨fun w h => h.2 (efficacy _ h.1), choice, fun h => possibleOtherwise (efficacy _ h), fun eq => possibleOtherwise (eq ▸ choice), fun all => possibleOtherwise (all _)⟩

/-- I–II.10.4 arg. 2 and ad 2. Aquinas offers resurrection as the example. Natural subjection to divine power does not entail that everything God brings about is natural to the recipient. -/
theorem an_effect_produced_by_god_can_exceed_the_created_subjects_natural_power {Effect : Type}
    (rise ordinary : Effect)
    (divinelyDone natural : Effect → Prop)
    (resurrection : divinelyDone rise)
    (above : ¬ natural rise)
    (normal : natural ordinary)
    (providence : divinelyDone ordinary) :
    rise ≠ ordinary ∧ (divinelyDone rise ∧ divinelyDone ordinary) ∧ ¬ (∀ e, divinelyDone e → natural e) := by
  exact ⟨fun eq => above (eq ▸ normal), ⟨resurrection, providence⟩, fun h => above (h _ resurrection)⟩

/-- I–II.10.4 co. and ad 1. Dionysius supplies the preservation premise and Sirach the deliberative example. A single providential order can include actually produced effects with different causal modes. -/
theorem providential_direction_can_preserve_the_distinct_modes_of_a_contingent_and_a_necessary_cause {Act Cause : Type}
    (will : Cause)
    (deed other : Act)
    (openCause : Cause → Prop)
    (governs produces : Cause → Act → Prop)
    (contingent necessary : Act → Prop)
    (options : openCause will)
    (moved : governs will deed)
    (action : produces will deed)
    (preserves : ∀ c a, openCause c → governs c a → produces c a → contingent a)
    (modes : ∀ a, contingent a → ¬ necessary a)
    (otherMode : necessary other) :
    contingent deed ∧ deed ≠ other ∧ ¬ (∀ a, contingent a ∨ necessary a → necessary a) := by
  obtain ⟨c,no⟩ := Aquinas.MoralNecessity.providence_preserves_contingent_agency openCause governs produces contingent necessary will deed options moved action preserves modes
  exact ⟨c, fun eq => no (eq ▸ otherMode), fun all => no (all _ (Or.inl c))⟩

/-- I–II.10.2 ad 3. Specify which realizable plans count as ways to the end. A person who wills the end and its recognized indispensable conditions wills life. An available plan without a particular means prevents that rule from forcing the means. -/
theorem willing_every_recognized_necessary_condition_does_not_force_choice_of_an_optional_means {Means Plan : Type}
    (witness : Plan)
    (life optional : Means)
    (achieves : Plan → Prop)
    (uses : Plan → Means → Prop)
    (wills : Means → Prop)
    (possible : achieves witness)
    (without : ¬ uses witness optional)
    (requiredLife : ∀ p, achieves p → uses p life)
    (assent : ∀ m, (∀ p, achieves p → uses p m) → wills m) :
    wills life ∧ life ≠ optional ∧ ¬ (∀ p, achieves p → uses p optional) ∧ (∃ accepts : Means → Prop, (∀ m, (∀ p, achieves p → uses p m) → accepts m) ∧ ¬ accepts optional) := by
  have necessary := requiredLife _ possible
  have notRequired : ¬ (∀ p, achieves p → uses p optional) := fun all => without (all _ possible)
  exact ⟨assent _ requiredLife, fun eq => without (eq ▸ necessary), notRequired,
    ⟨fun m => ∀ p, achieves p → uses p m, fun _ h => h, notRequired⟩⟩

/-- I–II.10.4 ad 3. A two-order interpretation discharges the possible-alternative premise of the preceding conditional theorem in a concrete countermodel. -/
theorem the_conditional_efficacy_of_divine_motion_admits_a_two_order_countermodel :
    ∃ moved wills : Bool → Prop, (∀ w, ¬ (moved w ∧ ¬ wills w)) ∧
      (moved true ∧ wills true) ∧ (¬ moved false ∧ ¬ wills false) ∧ ¬ (∀ w, wills w) := by
  let acts : Bool → Prop := fun w => w = true
  have here : acts true := rfl
  have elsewhere : ¬ acts false := by
    change false ≠ true
    decide
  obtain ⟨efficacy, deed, absent, _, contingent⟩ :=
    efficacy_in_every_possible_order_does_not_make_one_particular_choice_necessary_in_all_orders
      true false acts acts here (fun _ h => h) elsewhere
  exact ⟨acts, acts, efficacy, ⟨here, deed⟩, ⟨absent, elsewhere⟩, contingent⟩

/-- I–II.9.2 and I–II.10.3 ad 2. Take the earlier angry and calm evaluations of the same option. If its rational disapproval persists, the subject can still have opposed appraisals while angry, even though the two powers belong to the same subject. -/
theorem a_passions_change_in_appraisal_can_coexist_with_a_stable_contrary_rational_judgment {Good State : Type}
    (anger calm : State)
    (option : Good)
    (suitable movesAsObject approves : State → Good → Prop)
    (disposition : suitable anger option ∧ ¬ suitable calm option)
    (presentation : ∀ s g, movesAsObject s g ↔ suitable s g)
    (judgment : ¬ approves anger option)
    (stable : approves anger option ↔ approves calm option) :
    (movesAsObject anger option ∧ ¬ approves anger option) ∧ (¬ movesAsObject calm option ∧ ¬ approves calm option) ∧ ¬ (∀ s g, movesAsObject s g ↔ approves s g) := by
  obtain ⟨_, first, second, _⟩ := Aquinas.IntellectPassionAndSelfMotion.one_sensible_option_can_win_approval_in_anger_and_lose_it_in_calm anger calm option suitable movesAsObject disposition presentation
  exact ⟨⟨first, judgment⟩, ⟨second, fun h => judgment (stable.mpr h)⟩, fun h => judgment ((h _ _).mp first)⟩

end Aquinas.TheModesOfVoluntaryMotion
