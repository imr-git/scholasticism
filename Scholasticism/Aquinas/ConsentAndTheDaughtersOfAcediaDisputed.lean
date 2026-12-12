import Scholasticism.Aquinas.SorrowAndTheDivineGoodDisputed

namespace Aquinas.ConsentAndTheDaughtersOfAcediaDisputed

/-- II-II.35.3, arg. 1. The objection assumes no commandment is opposed to acedia and reasons from the requirement that mortal sin conflict with a divine precept. -/
theorem the_argument_from_the_decalogue_requires_excluding_every_moral_reading_of_its_precepts
    {A C : Type}
    (mortal : A → Prop)
    (opposes : A → C → Prop)
    (sorrow : A)
    (requirement : ∀ a, mortal a → ∃ c, opposes a c)
    (reviewOfPrecepts : ∀ c, ¬ opposes sorrow c) :
    ¬ mortal sorrow := fun h => let ⟨c, hc⟩ := requirement sorrow h; reviewOfPrecepts c hc

/-- II-II.35.3, arg. 2. The objection compares interior sorrow with a work omitted, appealing to a counsel whose omission does not incur a mortal fault. Its conclusion requires the two cases to share a relevant object. -/
theorem a_counsel_left_unfulfilled_furnishes_the_objection_with_a_case_of_external_omission
    {A : Type}
    (atLeastAsGrave : A → A → Prop)
    (mortal : A → Prop)
    (omission reluctance : A)
    (counsel : ¬ mortal omission)
    (comparison : atLeastAsGrave omission reluctance)
    (transfer : ∀ a b, atLeastAsGrave a b → mortal b → mortal a) :
    ¬ mortal reluctance := fun h => counsel (transfer omission reluctance comparison h)

/-- II-II.35.3, arg. 3. The objection attributes the experience to a saint and assumes moral perfection excludes mortal faults in that person’s acts. -/
theorem cassians_account_of_the_hermit_can_exclude_mortal_fault_whenever_the_episode_is_attributed_to_a_perfect_person
    {P E : Type}
    (perfect : P → Prop)
    (experiences : P → E → Prop)
    (mortal : E → Prop)
    (hermit : P)
    (episode : E)
    (sanctity : perfect hermit)
    (cassian : experiences hermit episode)
    (premise : ∀ p e, perfect p → experiences p e → ¬ mortal e) :
    ¬ mortal episode := premise hermit episode sanctity cassian

/-- II-II.35.3, s. c.. The opposing text identifies worldly sorrow as working death, and the argument applies that language to acedia under the distinction between worldly and godly sorrow. -/
theorem the_contrast_in_second_corinthians_supplies_the_opposing_argument_about_the_issue_of_worldly_sorrow
    {A : Type}
    (worldly worksDeath : A → Prop)
    (acedia : A)
    (paul : ∀ a, worldly a → worksDeath a)
    (classification : worldly acedia) :
    worksDeath acedia := paul acedia classification

/-- II-II.35.3, ad 1. Aquinas reads the command to sanctify the Sabbath as prescribing rest of mind in God and connects acedia to the precept through its contrary object. -/
theorem spiritual_sorrow_can_conflict_with_the_moral_rest_prescribed_by_the_sabbath_commandment
    {C : Type}
    (prescribesRest conflictsWithAcedia : C → Prop)
    (sabbath : C)
    (moralReading : prescribesRest sabbath)
    (contrary : ∀ c, prescribesRest c → conflictsWithAcedia c) :
    ∃ c, conflictsWithAcedia c := ⟨sabbath, contrary sabbath moralReading⟩

/-- II-II.35.3, ad 2. The reply distinguishes reluctance about pressure to perform an unowed work from grief at what one must do for God. -/
theorem sorrow_over_being_pressed_to_perform_an_unowed_work_does_not_by_itself_specify_sorrow_over_the_divine_good
    {A : Type}
    (resentsPressure concernsDivineGood acediaProper : A → Prop)
    (resistance : A)
    (pressure : resentsPressure resistance)
    (caseDescription : ¬ concernsDivineGood resistance)
    (formalObject : ∀ a, acediaProper a → concernsDivineGood a) :
    resentsPressure resistance ∧ ¬ acediaProper resistance := ⟨pressure, fun h => caseDescription (formalObject resistance h)⟩

/-- II-II.35.3, ad 3. Aquinas accepts Cassian’s observations while applying the distinction between an imperfect movement and the consent of reason. -/
theorem a_saints_incomplete_movement_of_sorrow_falls_short_of_the_refusal_that_requires_consent
    {A : Type}
    (reluctant consents complete : A → Prop)
    (movement : A)
    (experienced : reluctant movement)
    (limit : ¬ consents movement)
    (completion : ∀ a, complete a → consents a) :
    reluctant movement ∧ ¬ complete movement := Aquinas.CharityAndAcedia.the_first_movement_of_reluctance_can_lack_consent reluctant consents complete movement experienced limit completion

/-- II-II.35.4, arg. 1. The objection takes withdrawal from action unconditionally. Together with the causal condition for a capital vice, that prevents classification as capital. -/
theorem the_objection_from_inaction_requires_acedia_to_inhibit_every_act_including_the_means_of_escape
    {V A : Type}
    (capital : V → Prop)
    (moves : V → A → Prop)
    (acedia : V)
    (causalCondition : ∀ v, capital v → ∃ a, moves v a)
    (allAction : ∀ a, ¬ moves acedia a) :
    ¬ capital acedia := fun h => let ⟨a, ha⟩ := causalCondition acedia h; allAction a ha

/-- II-II.35.4, arg. 2. Among several challenges to Gregory’s six daughters, the objection takes rancor as hatred already explained by envy. The exclusivity premise is singled out here. -/
theorem an_alternative_source_for_rancor_excludes_a_second_one_only_under_an_exclusivity_premise
    {V : Type}
    (produces : V → V → Prop)
    (envy acedia rancor : V)
    (different : envy ≠ acedia)
    (claim : produces envy rancor)
    (exclusive : ∀ x y z, produces x z → produces y z → x = y) :
    ¬ produces acedia rancor := fun h => different (exclusive envy acedia rancor claim h)

/-- II-II.35.4, arg. 3. The objection juxtaposes the classifications of Gregory and Isidore. Their lists differ when one requires the same names as entries. -/
theorem different_names_in_isidores_and_gregorys_lists_do_not_yield_identical_lists_by_literal_membership
    {N : Type}
    (gregory isidore : N → Prop)
    (sleepiness : N)
    (isidoreEntry : isidore sleepiness)
    (gregoryLiteral : ¬ gregory sleepiness) :
    ¬ (∀ n, isidore n ↔ gregory n) := fun h => gregoryLiteral ((h sleepiness).mp isidoreEntry)

/-- II-II.35.4, s. c.. The opposing authority names acedia a capital vice and assigns offspring to it, supporting both parts of the classification. -/
theorem gregorys_account_provides_an_instance_of_a_capital_vice_with_derivative_faults
    {V : Type}
    (classifiedCapital : V → Prop)
    (offspring : V → V → Prop)
    (acedia despair : V)
    (gregory : classifiedCapital acedia)
    (list : offspring acedia despair) :
    ∃ v, classifiedCapital v ∧ (∃ f, offspring v f) := ⟨acedia, gregory, despair, list⟩

/-- II-II.35.4, ad 1. Aquinas grants that sorrow hinders certain acts but observes that a different act can be chosen as a means of escaping it. The earlier final-cause argument proves existence of a motivated act. -/
theorem withdrawal_from_one_practice_can_be_the_end_that_moves_another_act
    {V A : Type}
    (weighsDown : V → Prop)
    (seeksEscape : A → V → Prop)
    (motivates : V → A → Prop)
    (acedia : V)
    (otherAct : A)
    (weight : weighsDown acedia)
    (choice : seeksEscape otherAct acedia)
    (endReason : ∀ v a, weighsDown v → seeksEscape a v → motivates v a) :
    ∃ a, motivates acedia a := Aquinas.CharityAndAcedia.avoidance_of_an_oppressive_sorrow_can_generate_a_further_fault weighsDown seeksEscape motivates acedia otherAct weight choice endReason

inductive Daughter where
  | despair
  | pusillanimity
  | torpor
  | rancor
  | malice
  | wandering
  deriving DecidableEq

inductive ResponseToSorrow where
  | withdrawFromEnd
  | withdrawFromCounsel
  | neglectPrecept
  | resentAdviser
  | rejectSpiritualGood
  | turnToUnlawfulDiversion
  deriving DecidableEq

def classify : ResponseToSorrow → Daughter
  | .withdrawFromEnd => .despair
  | .withdrawFromCounsel => .pusillanimity
  | .neglectPrecept => .torpor
  | .resentAdviser => .rancor
  | .rejectSpiritualGood => .malice
  | .turnToUnlawfulDiversion => .wandering

def characteristicResponse : Daughter → ResponseToSorrow
  | .despair => .withdrawFromEnd
  | .pusillanimity => .withdrawFromCounsel
  | .torpor => .neglectPrecept
  | .rancor => .resentAdviser
  | .malice => .rejectSpiritualGood
  | .wandering => .turnToUnlawfulDiversion

/-- II-II.35.4, ad 2. Aquinas distinguishes escape from the end, arduous counsels, and common precepts, resistance to an adviser or to the spiritual good itself, and diversion toward other pleasures. In the finite reading each response and each daughter recover one another. -/
theorem the_six_daughters_of_acedia_are_distinguished_by_the_response_and_its_object :
    (∀ d, classify (characteristicResponse d) = d) ∧
      (∀ r, characteristicResponse (classify r) = r) := by
  constructor
  · intro d; cases d <;> rfl
  · intro r; cases r <;> rfl

inductive IsidorianManifestation where
  | bitterness
  | idleness
  | drowsiness
  | mentalIntrusiveness
  | curiosity
  | loquacity
  | bodilyRestlessness
  | instability
  deriving DecidableEq

def groupManifestation : IsidorianManifestation → Daughter
  | .bitterness => .rancor
  | .idleness => .torpor
  | .drowsiness => .torpor
  | .mentalIntrusiveness => .wandering
  | .curiosity => .wandering
  | .loquacity => .wandering
  | .bodilyRestlessness => .wandering
  | .instability => .wandering

/-- II-II.35.4, ad 3. Aquinas treats bitterness as an effect of rancor, idleness and sleepiness as forms of torpor, and five further manifestations as types of wandering. The finite model proves the grouping exhausts those eight named comparisons and is many-to-one. -/
theorem isidores_finer_names_can_share_a_gregorian_category_while_remaining_distinct_manifestations :
    (∀ x, groupManifestation x = .rancor ∨ groupManifestation x = .torpor ∨
       groupManifestation x = .wandering) ∧
      (IsidorianManifestation.idleness ≠ .drowsiness ∧
       groupManifestation .idleness = groupManifestation .drowsiness) := by
  refine ⟨?_, by decide, rfl⟩
  intro x
  cases x <;> simp [groupManifestation]

end Aquinas.ConsentAndTheDaughtersOfAcediaDisputed
