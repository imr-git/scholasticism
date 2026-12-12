import Scholasticism.Aquinas.SubtractionByMeasureAndObstructionOfAStandingCapacity

namespace Aquinas.TheFourWoundsAndAugustinesTwoPenalConditions

/-- I-II.85.3, arg. 1. The first objection supposes that the fault whose effect is a wound is the fault that wound is said to cause. -/
theorem a_cause_of_one_fault_cannot_be_its_own_effect_in_the_same_asymmetric_order
    {C : Type}
    (wound act : C)
    (causes : C → C → Prop)
    (origin : causes wound act)
    (asymmetry : ∀ x y, causes x y → ¬ causes y x) :
    ¬ causes act wound := asymmetry _ _ origin

/-- I-II.85.3, ad 1. A previous act disorders the soul, facilitating another act. Two acts and a disposition occupy successive places. -/
theorem an_earlier_fault_can_produce_a_disposition_which_contributes_to_a_later_fault_without_making_the_later_fault_its_own_cause
    {C : Type}
    (first wound later : C)
    (before : C → C → Prop)
    (history : before first wound ∧ before wound later)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (noCycle : ∀ x, ¬ before x x) :
    before first later ∧ first ≠ later ∧ ¬ before later first := by
  have h := trans _ _ _ history.1 history.2
  exact ⟨h,fun eq => noCycle _ (eq ▸ h),fun back => noCycle _ (trans _ _ _ h back)⟩

/-- I-II.85.3, arg. 2. The objection takes malice to name the particular wrong already done. The response will change the reference to a propensity. -/
theorem malice_considered_as_the_earlier_fault_cannot_be_the_later_result_of_that_same_fault
    {C : Type}
    (earlier malice : C)
    (produces : C → C → Prop)
    (same : malice = earlier)
    (noSelf : ∀ c, ¬ produces c c) :
    ¬ produces earlier malice := fun h => noSelf _ (same ▸ h)

/-- I-II.85.3, ad 2. Aquinas invokes Genesis 8:21 about proneness from youth. The inference concerns the inclination of the will. The proof separates persistence of the inclination from its occurrent exercise. -/
theorem a_propensity_to_choose_evil_can_persist_without_a_new_deliberate_choice_of_evil_on_every_occasion
    {S : Type}
    (quiet later : S)
    (prone choosesWrong : S → Prop)
    (retained : prone quiet ∧ prone later)
    (rest : ¬ choosesWrong quiet)
    (exercise : choosesWrong later) :
    (prone quiet ∧ ¬ choosesWrong quiet) ∧ (prone later ∧ choosesWrong later) ∧ ¬ (∀ s, prone s → choosesWrong s) := ⟨⟨retained.1,rest⟩,⟨retained.2,exercise⟩,fun all => rest (all _ retained.1)⟩

/-- I-II.85.3, arg. 3. The objection appeals to the naturalness of the sensitive appetite and treats that as a sufficient criterion of compatibility with the proper order. -/
theorem the_natural_exercise_of_the_power_of_desire_would_be_excluded_as_a_wound_if_the_name_always_denoted_that_exercise
    {A : Type}
    (desire : A)
    (naturalExercise wound : A → Prop)
    (appetite : naturalExercise desire)
    (sameRespect : ∀ a, naturalExercise a → ¬ wound a) :
    ¬ wound desire := sameRespect _ appetite

/-- I-II.85.3, ad 3. The distinction concerns excess beyond reason, rather than merely the presence of a sensitive appetite. -/
theorem desire_under_rational_measure_and_desire_in_excess_can_belong_to_the_same_kind_of_power_and_differ_as_to_disorder
    {A : Type}
    (measured excess : A)
    (desires ordered wounded : A → Prop)
    (appetite : desires measured ∧ desires excess)
    (limit : ordered measured ∧ ¬ ordered excess)
    (outcome : ∀ a, desires a → (wounded a ↔ ¬ ordered a)) :
    (desires measured ∧ ¬ wounded measured) ∧ (desires excess ∧ wounded excess) := by
  exact ⟨⟨appetite.1,fun w => ((outcome _ appetite.1).mp w) limit.1⟩,⟨appetite.2,(outcome _ appetite.2).mpr limit.2⟩⟩

/-- I-II.85.3, arg. 4. The objection takes weakness broadly for a passion that impedes reason. It therefore finds overlap in a list understood as having disjoint members. -/
theorem an_unqualified_weakness_category_would_include_the_passional_cupidity_which_the_fourfold_list_gives_a_separate_place
    {A : Type}
    (desire : A)
    (passions broadWeak cupidity : A → Prop)
    (instanceOfPassion : passions desire ∧ cupidity desire)
    (inclusivity : ∀ a, passions a → broadWeak a) :
    ∃ a, cupidity a ∧ broadWeak a := ⟨desire,instanceOfPassion.2,inclusivity _ instanceOfPassion.1⟩

/-- I-II.85.3, ad 4. The reply restricts the named wound of weakness to the irascible power. The broader meaning classifies a passion by its interference with reason. -/
theorem weakness_by_impediment_of_reason_can_apply_to_a_desire_which_is_outside_the_strict_defect_of_fortitude
    {A : Type}
    (desire : A)
    (impedesReason irascible broadWeak narrowWeak : A → Prop)
    (passion : impedesReason desire)
    (broad : ∀ a, impedesReason a → broadWeak a)
    (faculty : ¬ irascible desire)
    (strict : ∀ a, narrowWeak a → irascible a) :
    (broadWeak desire ∧ ¬ narrowWeak desire) ∧ ¬ (∀ a, broadWeak a → narrowWeak a) := by
  have w := broad _ passion
  have n := fun h => faculty (strict _ h)
  exact ⟨⟨w,n⟩,fun all => n (all _ w)⟩

/-- I-II.85.3, arg. 5. Augustine quotes his earlier division: ignorance leads to error and difficulty to suffering. Treating the four names as one flat list suppresses the two causal links. -/
theorem augustines_two_penal_conditions_and_their_two_consequences_do_not_supply_four_peer_faculties
    {D : Type}
    (ignorance difficulty error distress : D)
    (follows : D → D → Prop)
    (condition consequence : D → Prop)
    (paired : follows error ignorance ∧ follows distress difficulty)
    (first : condition ignorance ∧ condition difficulty)
    (second : ∀ x y, condition y → follows x y → consequence x) :
    (condition ignorance ∧ condition difficulty) ∧ consequence error ∧ consequence distress := ⟨first,second _ _ first.1 paired.1,second _ _ first.2 paired.2⟩

/-- I-II.85.3, ad 5. Aquinas maps malice, weakness and concupiscence to Augustine’s broader difficulty. A common heading for three does not collapse them into one wound of one power. -/
theorem three_different_appetitive_impediments_can_share_one_description_as_difficulty_while_error_and_distress_follow_as_consequences
    {W : Type}
    (malice weakness cupidity : W)
    (appetiteWound difficulty : W → Prop)
    (three : appetiteWound malice ∧ appetiteWound weakness ∧ appetiteWound cupidity)
    (breadth : ∀ w, appetiteWound w → difficulty w)
    (distinct : malice ≠ weakness) :
    (difficulty malice ∧ difficulty weakness ∧ difficulty cupidity) ∧ ¬ (∀ x y, difficulty x → difficulty y → x = y) := by
  have m := breadth _ three.1
  have w := breadth _ three.2.1
  exact ⟨⟨m,w,breadth _ three.2.2⟩,fun all => distinct (all _ _ m w)⟩

/-- I-II.85.3, s. c.. Aquinas appeals to Bede by name and Bonaventure explicitly attributes the four terms to him. The identifiable Lucan passage witnesses a retained power and a real wound. This source-critical inference distinguishes attribution from identification of the exact enumeration in that passage. -/
theorem shared_attribution_of_the_fourfold_list_does_not_by_itself_identify_the_passage_of_bedes_commentary_that_contains_each_item
    {W : Type}
    (summa commentary : W)
    (attributes namesFour givesParable : W → Prop)
    (appeal : attributes summa)
    (list : namesFour summa)
    (gloss : givesParable commentary)
    (wording : ¬ namesFour commentary) :
    (attributes summa ∧ namesFour summa ∧ givesParable commentary) ∧ ¬ (∀ w, givesParable w → namesFour w) := ⟨⟨appeal,list,gloss⟩,fun all => wording (all _ gloss)⟩

/-- I-II.85.3, co.. The theological premise about lost justice enters before the four natural relations. Actual faults can further impede the same powers. The result tracks the four kinds and does not count all particular occurrences. -/
theorem the_loss_of_original_justice_explains_four_distinct_descriptions_through_the_four_powers_ordered_to_truth_good_difficulty_and_measured_pleasure
    {P : Type}
    (person : P)
    (lacksJustice losesOrder ignorance malice weakness desire : P → Prop)
    (fall : lacksJustice person)
    (gift : ∀ p, lacksJustice p → losesOrder p)
    (cognition : ∀ p, losesOrder p → ignorance p)
    (affection : ∀ p, losesOrder p → malice p)
    (firmness : ∀ p, losesOrder p → weakness p)
    (measure : ∀ p, losesOrder p → desire p) :
    lacksJustice person ∧ ignorance person ∧ malice person ∧ weakness person ∧ desire person := by
  have r := Aquinas.MoralWounds.four_wounds_answer_to_four_powers losesOrder ignorance malice weakness desire person (gift _ fall) cognition affection firmness measure
  exact ⟨fall,r⟩

end Aquinas.TheFourWoundsAndAugustinesTwoPenalConditions
