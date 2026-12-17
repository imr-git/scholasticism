import Scholasticism.Aquinas.CircumstancesHarmAndForeseeability

namespace Aquinas.PersonsWrongedAndPersonsResponsible

/-- I-II.73.9, arg. 1. The objection compares a patient recipient with one additionally injured by interior disturbance. It relies on grading solely by the disturbance experienced. -/
theorem if_the_recipients_inner_distress_were_the_exhaustive_measure_the_patience_of_a_virtuous_recipient_would_reduce_the_assessment
    {P : Type}
    (patient disturbed : P)
    (distress assessment : P → Nat)
    (endurance : distress patient < distress disturbed)
    (measure : ∀ p, assessment p = distress p) :
    assessment patient < assessment disturbed := by simpa only [measure] using endurance

/-- I-II.73.9, ad 1. The absence of the effect is attributed to the good of the patient. It cannot eliminate the offender’s part in the wrong. -/
theorem the_patient_recipients_freedom_from_inner_disturbance_does_not_rule_out_a_wrongful_attempt_to_disturb
    {A : Type}
    (act : A)
    (aimsToDisturb disturbs culpable : A → Prop)
    (aim : aimsToDisturb act)
    (patience : ¬ disturbs act)
    (wrongfulAim : ∀ a, aimsToDisturb a → culpable a) :
    (culpable act ∧ ¬ disturbs act) ∧ ¬ (∀ a, culpable a → disturbs a) := by
  have c := wrongfulAim _ aim
  exact ⟨⟨c,patience⟩,fun all => patience (all _ c)⟩

/-- I-II.73.9, arg. 2. The objection joins Cicero’s parental debts with the Aristotelian example of one’s own property. Without attention to control over the good these comparisons run in different directions. -/
theorem the_counterexample_about_ones_own_and_anothers_property_targets_an_unqualified_rule_that_closer_kinship_always_increases_gravity
    {A : Type}
    (own other : A)
    (proximity gravity : A → Nat)
    (closer : proximity other < proximity own)
    (lighter : gravity own < gravity other) :
    ¬ (∀ x y, proximity x < proximity y → gravity x < gravity y) := fun all => Nat.lt_asymm lighter (all other own closer)

/-- I-II.73.9, ad 2. The actor’s control over certain possessions is distinct from kinship with their owner. Aquinas also distinguishes natural and spiritual goods from goods subject to disposal. -/
theorem kinship_does_not_transfer_the_power_to_dispose_of_anothers_possessions_in_the_absence_of_consent
    {P G : Type}
    (actor kinsman : P)
    (property : G)
    (kin : P → P → Prop)
    (owns consents mayDispose : P → G → Prop)
    (related : kin actor kinsman)
    (title : owns kinsman property)
    (noConsent : ¬ consents kinsman property)
    (boundary : ∀ g, owns kinsman g → mayDispose actor g → consents kinsman g) :
    (kin actor kinsman ∧ ¬ mayDispose actor property) ∧ ¬ (∀ g, owns kinsman g → mayDispose actor g) := by
  have n : ¬ mayDispose actor property := fun h => noConsent (boundary _ title h)
  exact ⟨⟨related,n⟩,fun all => n (all _ title)⟩

/-- I-II.73.9, arg. 3. Wisdom 6 and Luke 12 speak of responsibility of the agent. Transferring that ranking to recipients would treat wealth or knowledge by itself as a reason for grading injuries. -/
theorem the_objection_from_divine_impartiality_assumes_that_the_rich_and_poor_cases_differ_only_in_wealth
    {P : Type}
    (rich poor : P)
    (wealth : P → Nat)
    (injury : P → Nat)
    (unequal : wealth poor < wealth rich)
    (impartial : injury poor = injury rich) :
    ¬ (∀ p q, wealth p < wealth q → injury p < injury q) := fun all => Nat.ne_of_lt (all poor rich unequal) impartial

/-- I-II.73.9, ad 3. The third reply locates the increase in the injury to several. The very same public rule grades both cases. -/
theorem an_impartial_rule_based_on_the_number_affected_can_distinguish_two_cases_without_making_rank_itself_the_measure
    {A : Type}
    (publicCase privateCase : A)
    (scope assessment : A → Nat)
    (publicHarm : scope privateCase < scope publicCase)
    (oneRule : ∀ a, assessment a = scope a) :
    assessment privateCase < assessment publicCase ∧ ¬ (∀ a b, assessment a = assessment b) := by
  have h : assessment privateCase < assessment publicCase := by simpa only [oneRule] using publicHarm
  exact ⟨h,fun all => Nat.ne_of_lt h (all _ _)⟩

/-- I-II.73.9, s. c.. The counterauthority adduces III Kings 19, Micah 7 and Job 34. The shared fact of censure leaves more than one relation by which the recipient is relevant. -/
theorem the_scriptural_examples_pick_out_different_relations_in_the_prophet_the_parent_and_the_ruler
    {P R : Type}
    (prophet parent ruler : P)
    (divine kinship civic : R)
    (relation : P → R)
    (censured : P → Prop)
    (cases : censured prophet ∧ censured parent ∧ censured ruler)
    (grounds : relation prophet = divine ∧ relation parent = kinship ∧ relation ruler = civic)
    (distinct : divine ≠ civic) :
    (censured prophet ∧ censured parent ∧ censured ruler) ∧ ¬ (∀ p q, censured p → censured q → relation p = relation q) := ⟨cases,fun all => distinct (grounds.1.symm.trans ((all prophet ruler cases.1 cases.2.2).trans grounds.2.2))⟩

/-- I-II.73.9, co.. Zechariah 2, Sirach 14 and Exodus 22 are cited under three relations, to God, to the agent and to the community. The proof isolates the representative’s civic relation. -/
theorem injury_to_a_public_representative_can_involve_a_wider_community_and_thus_a_further_reason_for_aggravation
    {A : Type}
    (publicAct : A)
    (againstOffice publicInjury harmsMany aggravated : A → Prop)
    (representative : againstOffice publicAct)
    (capacity : ∀ a, againstOffice a → publicInjury a)
    (extension : ∀ a, publicInjury a → harmsMany a)
    (scope : ∀ a, harmsMany a → aggravated a) :
    harmsMany publicAct ∧ aggravated publicAct := ⟨extension _ (capacity _ representative),Aquinas.MoralSinGravity.an_injury_can_extend_beyond_its_immediate_recipient publicInjury harmsMany aggravated publicAct (capacity _ representative) extension scope⟩

/-- I-II.73.10, arg. 1. The objection juxtaposes Sirach 25 on the fear of God with 2 Chronicles 30 on those who seek him despite a defect of purification. This supplies a counterexample to a universal increase of imputation through dignity. -/
theorem hezekiahs_prayer_gives_a_case_of_pardon_for_ritual_deficiency_among_those_seeking_god_in_their_heart
    {P : Type}
    (worshipper : P)
    (seeksGod rituallyDeficient forgiven : P → Prop)
    (pilgrim : seeksGod worshipper ∧ rituallyDeficient worshipper)
    (petitionGranted : ∀ p, seeksGod p → rituallyDeficient p → forgiven p) :
    (seeksGod worshipper ∧ forgiven worshipper) ∧ ¬ (∀ p, seeksGod p → rituallyDeficient p → ¬ forgiven p) := by
  have f := petitionGranted _ pilgrim.1 pilgrim.2
  exact ⟨⟨pilgrim.1,f⟩,fun all => all _ pilgrim.1 pilgrim.2 f⟩

/-- I-II.73.10, ad 1. Aquinas reads the Chronicles testimony under the heading of inadvertent weakness. It need not supply a precedent for the contrasting class of deliberate acts. -/
theorem forgiveness_in_a_case_of_weakness_does_not_set_the_assessment_for_a_deliberate_violation_by_someone_in_office
    {A : Type}
    (lapse choice : A)
    (inadvertent pardoned : A → Prop)
    (weakness : inadvertent lapse)
    (deliberately : ¬ inadvertent choice)
    (concession : ∀ a, inadvertent a → pardoned a) :
    (pardoned lapse ∧ lapse ≠ choice) ∧ ¬ (∀ a, inadvertent a) := ⟨⟨concession _ weakness,fun e => deliberately (e ▸ weakness)⟩,fun all => deliberately (all choice)⟩

/-- I-II.73.10, arg. 2. The objection from Romans 2 takes the cases as precisely the same. A common measure of responsibility does give the same result on equal grounds. -/
theorem impartiality_requires_equal_assessment_in_cases_equal_in_relevant_features
    {A F : Type}
    (x y : A)
    (relevant : A → F)
    (assess : F → Nat)
    (matched : relevant x = relevant y) :
    assess (relevant x) = assess (relevant y) := congrArg assess matched

/-- I-II.73.10, ad 2. The reply defends impartiality by explaining why cases with unequal responsibilities need not constitute equal faults. -/
theorem a_common_measure_is_consistent_with_unequal_assessments_when_knowledge_or_an_office_changes_a_relevant_feature
    {A : Type}
    (official other : A)
    (responsibility assessment : A → Nat)
    (greater : responsibility other < responsibility official)
    (equalRule : ∀ a, assessment a = responsibility a) :
    assessment other < assessment official ∧ ¬ (∀ a b, assessment a = assessment b) := by
  have h : assessment other < assessment official := by simpa only [equalRule] using greater
  exact ⟨h,fun all => Nat.ne_of_lt h (all _ _)⟩

/-- I-II.73.10, arg. 3. The third objection takes the increased judgment to be a loss incurred from the good itself. -/
theorem counting_the_good_gift_itself_as_the_reason_for_a_penalty_would_conflict_with_the_rule_against_harm_on_account_of_a_good
    {G : Type}
    (gift : G)
    (good lossBecauseOf : G → Prop)
    (benefit : good gift)
    (principle : ∀ g, good g → ¬ lossBecauseOf g) :
    ¬ lossBecauseOf gift := principle _ benefit

/-- I-II.73.10, ad 3. Possession alone does not account for the adverse judgment when faithful and unfaithful use of a gift differ. -/
theorem possessing_a_good_office_can_be_common_to_a_faithful_and_an_unfaithful_holder_while_the_penalty_attaches_to_misuse
    {P : Type}
    (faithful unfaithful : P)
    (holds misuses penalized : P → Prop)
    (offices : holds faithful ∧ holds unfaithful)
    (practice : ¬ misuses faithful ∧ misuses unfaithful)
    (rule : ∀ p, penalized p ↔ misuses p) :
    (holds faithful ∧ ¬ penalized faithful) ∧ (holds unfaithful ∧ penalized unfaithful) ∧ ¬ (∀ p, holds p → penalized p) := by
  have n : ¬ penalized faithful := fun h => practice.1 ((rule _).1 h)
  exact ⟨⟨offices.1,n⟩,⟨offices.2,(rule _).2 practice.2⟩,fun all => n (all _ offices.1)⟩

/-- I-II.73.10, s. c.. Isidore Sentences II.18 places the maxim in an account of relative responsibility, explicitly comparing what is forgiven to lesser and imputed to greater persons. -/
theorem isidores_comparison_allows_an_offense_pardoned_in_a_lesser_official_to_be_imputed_in_a_person_of_greater_responsibility
    {P : Type}
    (lesser greater : P)
    (high pardoned imputed : P → Prop)
    (exampleOfMercy : pardoned lesser ∧ ¬ imputed lesser)
    (greaterCase : high greater ∧ imputed greater) :
    (pardoned lesser ∧ imputed greater) ∧ lesser ≠ greater := ⟨⟨exampleOfMercy.1,greaterCase.2⟩,fun eq => exampleOfMercy.2 (eq ▸ greaterCase.2)⟩

/-- I-II.73.10, co.. Aquinas distinguishes sudden weakness from deliberation and names four reasons for aggravation, greater capacity, ingratitude, conflict with duty and public example. The proof instantiates the third rather than making every public lapse greater. -/
theorem a_deliberate_violation_of_the_justice_entrusted_to_an_official_can_aggravate_by_conflict_with_office
    {P : Type}
    (official : P)
    (guards violates breaches aggravated : P → Prop)
    (trust : guards official)
    (wrong : violates official)
    (conflict : ∀ p, guards p → violates p → breaches p)
    (imputation : ∀ p, breaches p → aggravated p) :
    breaches official ∧ aggravated official := ⟨conflict _ trust wrong,Aquinas.MoralSinGravity.responsibility_of_office_can_aggravate_deliberate_fault guards violates breaches aggravated official trust wrong conflict imputation⟩

end Aquinas.PersonsWrongedAndPersonsResponsible
