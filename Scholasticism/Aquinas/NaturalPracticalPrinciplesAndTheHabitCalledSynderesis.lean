import Scholasticism.Aquinas.OneIntellectualPowerInContemplationAndPracticalDirection
import Scholasticism.Lombard.EndsAndElicitedActsArguments

namespace Aquinas.Prima

/-- ST I. 79.12, arg. 1 Jerome’s fourth figure. -/
theorem the_eagles_office_in_jeromes_report_corrects_the_other_three_and_does_not_settle_the_metaphysical_genus_of_the_fourth
    (Person Kind : Type)
    (eagle human lion calf : Person)
    (role : Person → Kind)
    (corrects : Person → Person → Prop)
    (office : corrects eagle human ∧ corrects eagle lion ∧ corrects eagle calf)
    (distinction : ∀ x y, corrects x y → role x ≠ role y)
    : (eagle ≠ human ∧ eagle ≠ lion ∧ eagle ≠ calf) ∧ (∀ x, corrects eagle x → role eagle ≠ role x) := by
  have ne : ∀ x, corrects eagle x → eagle ≠ x := fun x h e => distinction _ _ h (congrArg role e)
  exact ⟨⟨ne _ office.1,ne _ office.2.1,ne _ office.2.2⟩,fun x h => distinction _ _ h⟩

/-- ST I. 79.12, arg. 1 What the spark in Cain establishes. -/
theorem cains_retained_awareness_of_a_good_and_the_failure_of_that_good_to_direct_conduct_can_be_affirmed_together
    (Person Kind : Type)
    (spark rival : Person)
    (before after : Kind)
    (inclines governs effective : Person → Kind → Prop)
    (aided aware : Kind → Prop)
    (survival : ∀ t, inclines spark t)
    (rivalBefore : governs rival before)
    (impediment : ∀ t, governs rival t → ¬ effective spark t)
    (help : aided after)
    (relief : ∀ t, aided t → effective spark t)
    (displacement : ∀ t, aided t → ¬ effective rival t)
    (awareness : ∀ t, inclines spark t → aware t)
    : (aware before ∧ ¬ effective spark before) ∧ before ≠ after ∧ ¬ (∀ t, aware t → effective spark t) := by
  have account := Lombard.cains_surviving_spark_in_the_reported_two_motion_account_can_will_good_before_it_effectively_directs_conduct spark rival before after inclines governs effective aided survival rivalBefore impediment help relief displacement
  have retained := awareness before account.1.1
  exact ⟨⟨retained,account.1.2⟩,account.2.2.1.2,fun all => account.1.2 (all _ retained)⟩

/-- ST I. 79.12, arg. 2 The serpent and the protesting judgment. -/
theorem contrary_inclinations_toward_one_proposed_action_do_not_by_themselves_make_sensuality_and_synderesis_two_species_of_power
    (Person Kind : Type)
    (protest attraction : Person)
    (course : Kind)
    (approves : Person → Kind → Prop)
    (opposition : ¬ approves protest course ∧ approves attraction course)
    : protest ≠ attraction ∧ (∃ x, approves attraction x ∧ ¬ approves protest x) := by
  exact ⟨fun e => opposition.1 (e ▸ opposition.2),⟨_,opposition.2,opposition.1⟩⟩

/-- ST I. 79.12, arg. 3 Augustine’s lights and Aquinas’s seeds. -/
theorem shared_unchanging_rules_can_be_consulted_by_two_minds_without_making_the_two_powers_numerically_one
    (Person Kind : Type)
    (first second : Person)
    (rule : Kind)
    (considers : Person → Kind → Prop)
    (fixed : Kind → Prop)
    (common : considers first rule ∧ considers second rule)
    (stable : fixed rule)
    (persons : first ≠ second)
    : (∃ k, fixed k ∧ considers first k ∧ considers second k) ∧ ¬ (∀ x y k, fixed k → considers x k → considers y k → x = y) := by
  exact ⟨⟨_,stable,common⟩,fun all => persons (all _ _ _ stable common.1 common.2)⟩

/-- ST I. 79.12, s. c. Whether it is a rational power. -/
theorem a_habit_ordered_only_to_the_good_lacks_the_open_to_contraries_character_of_a_rational_power_as_such
    (Person Kind : Type)
    (synderesis : Person)
    (good bad : Kind)
    (power rational : Person → Prop)
    (tends : Person → Kind → Prop)
    (intellectual : power synderesis → rational synderesis)
    (twoWays : ∀ p, rational p → tends p good ∧ tends p bad)
    (firstPrinciples : tends synderesis good ∧ ¬ tends synderesis bad)
    : ¬ power synderesis ∧ tends synderesis good := by
  exact ⟨fun h => firstPrinciples.2 ((twoWays _ (intellectual h)).2),firstPrinciples.1⟩

/-- ST I. 79.12, co. The analogy with speculative first principles. -/
theorem naturally_known_first_principles_can_underwrite_a_practical_deduction_without_a_second_reasoning_power
    (Person : Type)
    (first conclusion : Person)
    (practicalStep : Person → Person → Prop)
    (warranted : Person → Prop)
    (chain : ReasoningChain79 practicalStep first conclusion)
    (natural : warranted first)
    (rule : ∀ x y, practicalStep x y → warranted x → warranted y)
    : warranted first ∧ warranted conclusion := by
  exact ⟨natural,a_sequence_of_valid_steps_from_an_understood_principle_preserves_truth_at_the_conclusion Person first conclusion practicalStep warranted chain natural rule⟩

/-- ST I. 79.12, co. The two contrary classifications. -/
theorem being_a_natural_habit_of_practical_principles_rules_out_both_a_higher_power_and_identity_with_reason_as_a_power
    (Kind : Type)
    (synderesis principles reason : Kind)
    (graspedBy : Kind → Kind)
    (naturalHabit power : Kind → Prop)
    (location : graspedBy principles = synderesis)
    (innateness : naturalHabit (graspedBy principles))
    (distinction : ∀ x, naturalHabit x → ¬ power x)
    (reasoning : power reason)
    : (naturalHabit synderesis ∧ ¬ power synderesis) ∧ synderesis ≠ reason := by
  have h := synderesis_is_the_habit_of_practical_first_principles Kind synderesis principles graspedBy naturalHabit power location innateness distinction
  exact ⟨h,fun e => h.2 (e ▸ reasoning)⟩

/-- ST I. 79.12, ad 1 Acts in Jerome’s division. -/
theorem an_admonition_and_a_different_intellectual_act_may_differ_in_office_despite_their_single_faculty
    (Person Kind : Type)
    (correcting considering : Person)
    (faculty : Person → Kind)
    (rebukes : Person → Prop)
    (contrast : rebukes correcting ∧ ¬ rebukes considering)
    (unity : faculty correcting = faculty considering)
    : (correcting ≠ considering ∧ faculty correcting = faculty considering) ∧ ¬ (∀ x y, faculty x = faculty y → (rebukes x ↔ rebukes y)) := by
  exact ⟨⟨fun e => contrast.2 (e ▸ contrast.1),unity⟩,fun all => contrast.2 ((all _ _ unity).1 contrast.1)⟩

/-- ST I. 79.12, ad 2 Opposition between exercises. -/
theorem an_opposition_between_the_directions_of_two_acts_is_compatible_with_a_difference_of_genus_between_their_principles
    (Person Kind : Type)
    (sensuality synderesis : Person)
    (course : Kind)
    (urges : Person → Kind → Prop)
    (power habit : Person → Prop)
    (opposition : urges sensuality course ∧ ¬ urges synderesis course)
    (first : power sensuality)
    (second : habit synderesis)
    (distinct : ∀ x, habit x → ¬ power x)
    : (urges sensuality course ∧ ¬ urges synderesis course) ∧ (power sensuality ∧ ¬ power synderesis) ∧ sensuality ≠ synderesis := by
  have n := distinct _ second
  exact ⟨opposition,⟨first,n⟩,fun e => n (e ▸ first)⟩

/-- ST I. 79.12, ad 3 Faculty, habit and a fallible application. -/
theorem soundness_of_a_practical_first_principle_does_not_guarantee_the_truth_of_a_judgment_using_a_mistaken_minor_premise
    (Kind : Type)
    (deed : Kind)
    (unjust appearsJust licit : Kind → Prop)
    (firstRule : ∀ x, unjust x → ¬ licit x)
    (fact : unjust deed)
    (error : appearsJust deed)
    : (unjust deed ∧ appearsJust deed ∧ ¬ licit deed) ∧ ¬ (∀ x, appearsJust x → licit x) := by
  have n := firstRule _ fact
  exact ⟨⟨fact,error,n⟩,fun all => n (all _ error)⟩

end Aquinas.Prima
