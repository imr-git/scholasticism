import Scholasticism.Aquinas.TheJohannineDivisionAndTheOrderOfPassionToChoice

namespace Aquinas.PassionPriorResolutionAndTheThreeSensesOfVenial

/-- I-II.77.7, arg. 1. The objector reads Galatians 5:17 as a claim that every passion-induced deed was fully involuntary. -/
theorem the_galatian_opposition_of_flesh_and_spirit_would_excuse_every_outward_deed_only_if_it_established_complete_involuntariness_in_each_case
    {A : Type}
    (passion involuntary excused : A → Prop)
    (reading : ∀ a, passion a → involuntary a)
    (fullExcuse : ∀ a, involuntary a → excused a) :
    ∀ a, passion a → excused a := fun a p => fullExcuse a (reading a p)

/-- I-II.77.7, ad 1. Aquinas reads Galatians either of unwilled interior concupiscence or of an act contrary to prior resolution. Leonine VII p.69 main text has continentibus, with incontinentibus in the apparatus. The time distinction survives either label. -/
theorem the_inward_impulse_can_oppose_the_persons_wish_without_an_outward_act_while_a_later_deed_can_oppose_a_preceding_resolution
    {P G : Type}
    (resisting yielding : P)
    (prior actual : P → G)
    (impulse carriesOut : P → Prop)
    (interior : impulse resisting ∧ ¬ carriesOut resisting)
    (later : impulse yielding ∧ carriesOut yielding)
    (resolution : prior yielding ≠ actual yielding) :
    ((impulse resisting ∧ ¬ carriesOut resisting) ∧ (carriesOut yielding ∧ prior yielding ≠ actual yielding)) ∧ ¬ (∀ p, impulse p → carriesOut p) := ⟨⟨interior,later.2,resolution⟩,fun all => interior.2 (all _ interior.1)⟩

/-- I-II.77.7, arg. 2. The objection treats every case of particular ignorance as having the exculpatory force of ignorance not remediable by due diligence. -/
theorem a_passion_blocking_particular_application_would_wholly_excuse_if_all_particular_ignorance_were_inculpable
    {A : Type}
    (agent : A)
    (passion ignorance excused : A → Prop)
    (movement : passion agent)
    (application : ∀ a, passion a → ignorance a)
    (generalization : ∀ a, ignorance a → excused a) :
    excused agent := generalization _ (application _ movement)

/-- I-II.77.7, ad 2. The reply distinguishes ignorance of a circumstance surviving real diligence from passion’s blocking the application of a rule that reason could have brought to bear. -/
theorem an_unascertainable_circumstance_and_a_preventable_failure_to_apply_a_known_rule_have_different_relations_to_due_diligence
    {A : Type}
    (circumstance blocked : A)
    (ignorant preventable excused : A → Prop)
    (inculpable : ignorant circumstance ∧ ¬ preventable circumstance)
    (remediable : ignorant blocked ∧ preventable blocked)
    (condition : ∀ a, excused a ↔ ignorant a ∧ ¬ preventable a) :
    (excused circumstance ∧ ¬ excused blocked) ∧ ¬ (∀ a, ignorant a → excused a) := by
  have n := fun e => ((condition blocked).mp e).2 remediable.2
  exact ⟨⟨(condition _).mpr inculpable,n⟩,fun all => n (all _ remediable.1)⟩

/-- I-II.77.7, arg. 3. The objector compares bodily illness that removes reason with what it considers a graver illness of soul. The comparison has omitted voluntariness. -/
theorem an_argument_from_severity_of_spiritual_illness_requires_exculpation_to_increase_with_severity_alone
    {A : Type}
    (body soul : A)
    (graver : A → A → Prop)
    (excused : A → Prop)
    (bodily : excused body)
    (ranking : graver soul body)
    (transfer : ∀ a b, graver a b → excused b → excused a) :
    excused soul := transfer _ _ ranking bodily

/-- I-II.77.7, ad 3. Aquinas’s comparison between bodily illness and intoxication distinguishes an unchosen bodily impairment from voluntary origin. -/
theorem whether_the_impairment_was_voluntary_in_its_cause_matters_even_when_both_impairments_are_bodily
    {A : Type}
    (illness intoxication : A)
    (bodily chosenCause excusedAsUnchosen : A → Prop)
    (cases : (bodily illness ∧ ¬ chosenCause illness) ∧ (bodily intoxication ∧ chosenCause intoxication))
    (test : ∀ a, excusedAsUnchosen a ↔ bodily a ∧ ¬ chosenCause a) :
    (excusedAsUnchosen illness ∧ ¬ excusedAsUnchosen intoxication) ∧ ¬ (∀ a, bodily a → excusedAsUnchosen a) := by
  have n := fun h => ((test intoxication).mp h).2 cases.2.2
  exact ⟨⟨(test _).mpr cases.1,n⟩,fun all => n (all _ cases.2.1)⟩

/-- I-II.77.7, s. c.. The Romans 7:5 expression requires Aquinas’s causal interpretation. A passion associated with an actually culpable outcome suffices to defeat the universal claim. -/
theorem pauls_expression_passions_of_sins_refutes_universal_exculpation_if_it_denotes_a_genuinely_imputable_case
    {A : Type}
    (deed : A)
    (fromPassion fault whollyExcused : A → Prop)
    (reading : fromPassion deed ∧ fault deed)
    (division : ∀ a, whollyExcused a → ¬ fault a) :
    ¬ (∀ a, fromPassion a → whollyExcused a) := fun all => division _ (all _ reading.1) reading.2

/-- I-II.77.7, co.. The article asks both whether loss of rational use is total and whether its cause was willed. A preventable movement can also remain indirectly voluntary through failure to intervene. -/
theorem total_unwilled_loss_of_rational_use_and_a_partly_resistible_impulse_support_different_judgments_about_the_subsequent_act
    {A : Type}
    (overwhelmed preventable : A)
    (unchosen total involuntary voluntary culpable couldPrevent neglected : A → Prop)
    (origin : unchosen overwhelmed)
    (incapacity : total overwhelmed)
    (failure : ∀ a, unchosen a → total a → involuntary a)
    (freedom : ∀ a, involuntary a → ¬ voluntary a)
    (imputation : ∀ a, culpable a → voluntary a)
    (alternatives : couldPrevent preventable ∧ neglected preventable)
    (indirect : ∀ a, couldPrevent a → neglected a → voluntary a) :
    (involuntary overwhelmed ∧ ¬ culpable overwhelmed) ∧ (couldPrevent preventable ∧ voluntary preventable) := by
  have n := Aquinas.MoralWeakness.unwilled_total_loss_of_reason_excuses unchosen total involuntary voluntary culpable overwhelmed origin incapacity failure freedom imputation
  exact ⟨⟨failure _ origin incapacity,n⟩,alternatives.1,indirect _ alternatives.1 alternatives.2⟩

/-- I-II.77.8, arg. 1. The objection transfers the opposition between venial by kind and mortal to the different sense of having a reason for pardon. -/
theorem calling_weakness_venial_would_exclude_mortal_fault_if_a_ground_for_pardon_and_venial_by_kind_were_interchangeable
    {A : Type}
    (deed : A)
    (excuseGround venialKind mortal : A → Prop)
    (weakness : excuseGround deed)
    (transfer : ∀ a, excuseGround a → venialKind a)
    (opposition : ∀ a, venialKind a → ¬ mortal a) :
    ¬ mortal deed := opposition _ (transfer _ weakness)

/-- I-II.77.8, ad 1. The reply distinguishes weakness as a ground of indulgence, actual forgiveness following repentance, and a venial kind exemplified by an idle word. Only the third excludes mortal classification by kind. -/
theorem venial_by_reason_for_pardon_venial_by_the_event_of_forgiveness_and_venial_by_kind_are_three_distinct_predications
    {A : Type}
    (grave forgiven idle : A)
    (ground receivesPardon venialKind mortalKind : A → Prop)
    (weak : ground grave ∧ mortalKind grave)
    (pardoned : receivesPardon forgiven ∧ mortalKind forgiven)
    (idleWord : venialKind idle)
    (opposition : ∀ a, venialKind a → ¬ mortalKind a) :
    ((ground grave ∧ ¬ venialKind grave) ∧ (receivesPardon forgiven ∧ ¬ venialKind forgiven)) ∧ (venialKind idle ∧ ¬ mortalKind idle) := by
  exact ⟨⟨⟨weak.1,fun v => opposition _ v weak.2⟩,pardoned.1,fun v => opposition _ v pardoned.2⟩,idleWord,opposition _ idleWord⟩

/-- I-II.77.8, arg. 2. The objection applies the maxim about a cause and its effect to passion as a movement of sense and to the deliberate outcome. -/
theorem the_moral_grade_of_the_causal_impulse_would_bound_the_grade_of_the_result_only_if_both_were_graded_under_the_same_respect
    {A : Type}
    (passion result : A)
    (mortal : A → Prop)
    (causes : A → A → Prop)
    (movement : causes passion result)
    (sensual : ¬ mortal passion)
    (purported : ∀ x y, causes x y → mortal y → mortal x) :
    ¬ mortal result := fun h => sensual (purported _ _ movement h)

/-- I-II.77.8, ad 2. The reply distinguishes the relevant causal and evaluative respects. The classification of the impulse does not bound the classification of the deliberate act. -/
theorem the_impulse_explains_turning_to_a_good_while_aversion_from_the_last_end_accounts_for_mortality
    {A : Type}
    (impulse deed : A)
    (drawsToGood : A → A → Prop)
    (turnsFromEnd mortal : A → Prop)
    (desire : drawsToGood impulse deed)
    (sense : ¬ mortal impulse)
    (aversion : turnsFromEnd deed)
    (criterion : ∀ a, turnsFromEnd a → mortal a) :
    (drawsToGood impulse deed ∧ mortal deed) ∧ ¬ (∀ x y, drawsToGood x y → mortal y → mortal x) := by
  have m := criterion _ aversion
  exact ⟨⟨desire,m⟩,fun all => sense (all _ _ desire m)⟩

/-- I-II.77.8, arg. 3. The inference from passion to the impossibility of mortal fault depends on the full interruption of the power directing to the end. -/
theorem passions_interference_would_exclude_aversion_from_god_if_every_interference_completely_extinguished_rational_use
    {A : Type}
    (deed : A)
    (passionate usesReason mortal : A → Prop)
    (impulse : passionate deed)
    (totalLoss : ∀ a, passionate a → ¬ usesReason a)
    (aversion : ∀ a, mortal a → usesReason a) :
    ¬ mortal deed := fun h => totalLoss _ impulse (aversion _ h)

/-- I-II.77.8, ad 3. The reply limits each conclusion by the scope of lost rational use. A partial impediment leaves room for deliberation. -/
theorem total_loss_of_reason_excludes_both_mortal_and_venial_personal_fault_while_partial_impediment_can_leave_free_choice
    {A : Type}
    (total limited : A)
    (usesReason passion mortal venial : A → Prop)
    (loss : ¬ usesReason total)
    (remainder : passion limited ∧ usesReason limited)
    (rationalFault : ∀ a, mortal a ∨ venial a → usesReason a) :
    (¬ mortal total ∧ ¬ venial total) ∧ (passion limited ∧ usesReason limited) ∧ ¬ (∀ a, passion a → ¬ usesReason a) := ⟨⟨fun m => loss (rationalFault _ (Or.inl m)),fun v => loss (rationalFault _ (Or.inr v))⟩,remainder,fun all => all _ remainder.1 remainder.2⟩

/-- I-II.77.8, s. c.. Aquinas connects the language of Romans 7:5 with the moral sense of bearing fruit for death. The premise is confined to the case described. -/
theorem the_fruit_for_death_in_pauls_account_gives_an_instance_of_mortal_fault_under_a_passion_in_theological_usage
    {A : Type}
    (deed : A)
    (passionate bearsDeath mortal : A → Prop)
    (paul : passionate deed ∧ bearsDeath deed)
    (reading : ∀ a, bearsDeath a → mortal a) :
    (∃ a, passionate a ∧ mortal a) ∧ ¬ (∀ a, passionate a → ¬ mortal a) := by
  have m := reading _ paul.2
  exact ⟨⟨deed,paul.1,m⟩,fun all => all _ paul.1 m⟩

/-- I-II.77.8, co.. Aquinas distinguishes a sudden movement from a choice reached after the agent could intervene. The available opportunity and actual consent are premises in judging this case. -/
theorem an_opportunity_for_deliberation_between_a_passions_onset_and_consent_can_make_mortal_choice_possible_when_the_object_opposes_the_last_end
    {A : Type}
    (deed : A)
    (passion grave opportunity usesChance deliberates consents mortal : A → Prop)
    (movement : passion deed)
    (objectAndTime : grave deed ∧ opportunity deed ∧ usesChance deed)
    (considers : ∀ a, opportunity a → usesChance a → deliberates a)
    (assent : consents deed)
    (assessment : ∀ a, grave a → deliberates a → consents a → mortal a) :
    (∃ a, passion a ∧ mortal a) ∧ ¬ (∀ a, passion a → ¬ mortal a) := by
  have facts := And.intro objectAndTime.1 (And.intro (considers _ objectAndTime.2.1 objectAndTime.2.2) assent)
  have e := Aquinas.MoralWeakness.passion_can_coexist_with_deliberate_mortal_choice passion grave deliberates consents mortal deed movement facts assessment
  exact ⟨e,fun all => e.elim (fun a h => all a h.1 h.2)⟩

end Aquinas.PassionPriorResolutionAndTheThreeSensesOfVenial
