import Scholasticism.Aquinas.SupplementJudicialAuthorityAndDelegation
import Scholasticism.Lombard.MercyTribunalAndManifestationArguments

namespace Aquinas.Supplement

/-- ST Suppl. 89.3, arg. 1 The Son of Man with the angels. -/
theorem matthews_angelic_attendance_yields_judicial_office_only_if_all_attendants_have_that_office
    (Person : Type)
    (angel : Person)
    (attends judges : Person → Prop)
    (matthew : attends angel)
    (office : ∀ p, attends p → judges p)
    : judges angel := office _ matthew

/-- ST Suppl. 89.3, arg. 2 The name of an angelic order. -/
theorem the_name_thrones_points_to_final_assessors_only_if_the_two_judicial_offices_are_the_same
    (Person : Type)
    (angel : Person)
    (throne servesJudgment finalAssessor : Person → Prop)
    (name : throne angel)
    (office : ∀ p, throne p → servesJudgment p)
    (sameTribunal : ∀ p, servesJudgment p → finalAssessor p)
    : finalAssessor angel := sameTribunal _ (office _ name)

/-- ST Suppl. 89.3, arg. 3 Like the angels. -/
theorem equality_of_reward_would_transfer_every_office_only_if_reward_alone_determined_office
    (Person : Type)
    (human angel : Person)
    (reward : Person → Nat)
    (office : Person → Prop)
    (equality : reward human = reward angel)
    (givenOffice : office human)
    (determination : ∀ p q, reward p = reward q → office p → office q)
    : office angel := determination _ _ equality givenOffice

/-- ST Suppl. 89.3, s. c. 1 Because he is the Son of Man. -/
theorem the_requirement_of_human_conformity_excludes_an_angel_from_the_assessors_office
    (Person : Type)
    (angel : Person)
    (human visibleAssessor : Person → Prop)
    (spiritualNature : ¬ human angel)
    (conformity : ∀ a, visibleAssessor a → human a)
    : ¬ visibleAssessor angel := fun h => spiritualNature (conformity _ h)

/-- ST Suppl. 89.3, s. c. 2 Matthew 13.41. -/
theorem the_angels_gathering_of_scandals_assigns_a_ministry_distinct_from_the_assessors_office
    (Person : Type)
    (angel : Person)
    (gathers minister assessor : Person → Prop)
    (matthew : gathers angel)
    (service : ∀ a, gathers a → minister a)
    (roles : ∀ a, minister a → ¬ assessor a)
    : minister angel ∧ ¬ assessor angel := ⟨service _ matthew,roles _ (service _ matthew)⟩

/-- ST Suppl. 89.3, co. Visible humanity, assent and authority. -/
theorem angelic_consent_can_remain_after_the_requirement_of_visible_human_conformity_excludes_assessorship
    (Person : Type)
    (angel : Person)
    (human assessor approves : Person → Prop)
    (distinction : ¬ human angel)
    (publicOffice : ∀ p, assessor p → human p)
    (assent : approves angel)
    : approves angel ∧ ¬ (∀ p, approves p → assessor p) := by
  have h := angelic_approval_is_distinct_from_the_human_office_of_visible_assessor Person angel human assessor approves distinction publicOffice assent
  exact ⟨h.1,fun rule => h.2 (rule angel h.1)⟩

/-- ST Suppl. 89.3, ad 1 What attending with Christ means. -/
theorem guardian_witnesses_can_attend_the_judgment_while_another_attendant_is_the_assessor
    (Person : Type)
    (assessor guardian : Person)
    (attends hasOffice : Person → Prop)
    (present : attends assessor ∧ attends guardian)
    (distinction : hasOffice assessor ∧ ¬ hasOffice guardian)
    : ¬ (∀ p, attends p → hasOffice p) ∧ assessor ≠ guardian := a_common_attendance_does_not_preclude_a_distinctive_function_assigned_to_one_order Person assessor guardian attends hasOffice present distinction

/-- ST Suppl. 89.3, ad 2 The office of the Thrones. -/
theorem one_governmental_title_can_designate_executing_providence_without_designating_an_assessor_of_the_final_human_court
    (Kind : Type)
    (governance lastJudgment : Kind)
    (angelMinisters needsHumanAssessor : Kind → Prop)
    (administration : angelMinisters governance ∧ ¬ needsHumanAssessor governance)
    (court : needsHumanAssessor lastJudgment)
    : governance ≠ lastJudgment ∧ ¬ (∀ k, angelMinisters k → needsHumanAssessor k) := ⟨fun h => administration.2 (h ▸ court),fun h => administration.2 (h _ administration.1)⟩

/-- ST Suppl. 89.3, ad 3 The essential and the additional. -/
theorem equality_in_essential_reward_does_not_make_equality_in_every_additional_office_necessary
    (Person : Type)
    (saint angel : Person)
    (essential : Person → Nat)
    (additional : Person → Prop)
    (equality : essential saint = essential angel)
    (different : additional saint ∧ ¬ additional angel)
    : ¬ (∀ p q, essential p = essential q → (additional p ↔ additional q)) := fun h => different.2 ((h _ _ equality).mp different.1)

/-- ST Suppl. 89.4, arg. 1 How broadly is lordship abolished?. -/
theorem abolition_of_every_kind_of_precedence_would_exclude_any_later_execution_of_a_sentence_by_a_subordinate_agent
    (Person : Type)
    (demon : Person)
    (precedes executes : Person → Prop)
    (universal : ∀ p, ¬ precedes p)
    (office : ∀ p, executes p → precedes p)
    : ¬ executes demon := fun h => universal _ (office _ h)

/-- ST Suppl. 89.4, arg. 2 The fault of the proposed minister. -/
theorem greater_guilt_disqualifies_an_agent_only_if_the_assigned_role_must_be_deserved_by_comparative_merit
    (humanGuilt demonicGuilt : Nat)
    (executes : Prop)
    (worse : humanGuilt < demonicGuilt)
    (moralCondition : executes → demonicGuilt ≤ humanGuilt)
    : ¬ executes := fun h => (Nat.not_le_of_lt worse) (moralCondition h)

/-- ST Suppl. 89.4, arg. 3 A comparison with the good angels. -/
theorem the_parallel_between_suggestions_of_good_and_evil_excludes_all_intermediaries_only_if_it_holds_for_every_part_of_recompense
    (mediatedReward mediatedPenalty : Prop)
    (immediacy : ¬ mediatedReward)
    (parity : mediatedPenalty → mediatedReward)
    : ¬ mediatedPenalty := fun h => immediacy (parity h)

/-- ST Suppl. 89.4, s. c. 1 One freely followed as tempter. -/
theorem the_proposed_penal_subjection_depends_on_an_analogy_between_previous_consent_and_its_consequence
    (Person : Type)
    (person : Person)
    (consent subjected fitting : Person → Prop)
    (history : consent person)
    (subjection : ∀ p, consent p → subjected p)
    (correspondence : ∀ p, subjected p → fitting p)
    : subjected person ∧ fitting person := ⟨subjection _ history,correspondence _ (subjection _ history)⟩

/-- ST Suppl. 89.4, co. Lombard’s unresolved alternatives. -/
theorem a_fitting_consequence_for_the_subject_does_not_imply_merit_in_the_agent_who_would_execute_it
    (Kind : Type)
    (caseAtIssue : Kind)
    (fittingToRecipient meritedByAgent : Kind → Prop)
    (distinction : fittingToRecipient caseAtIssue ∧ ¬ meritedByAgent caseAtIssue)
    : ¬ (∀ c, fittingToRecipient c ↔ meritedByAgent c) := fun h => distinction.2 ((h _).mp distinction.1)

/-- ST Suppl. 89.4, co. Two models of the premise cited by the Master. -/
theorem the_end_of_peer_rule_admits_both_of_the_cross_order_cases_reported_by_lombard

    : (∃ office : Bool → Bool → Prop, (∀ x, ¬ office x x) ∧ office false true) ∧ (∃ office : Bool → Bool → Prop, (∀ x, ¬ office x x) ∧ ¬ office false true) := Lombard.the_end_of_all_peer_rule_has_models_with_and_without_a_cross_order_office

/-- ST Suppl. 89.4, co. The alleged benefit to the minister. -/
theorem exercising_a_subordinate_penal_office_can_increase_an_agents_own_suffering_under_the_authors_association_rule
    (original additional : Nat)
    (burden : 0 < additional)
    : original < original + additional ∧ ¬ original + additional ≤ original := by omega

/-- ST Suppl. 89.4, ad 1 Two respects of precedence. -/
theorem the_end_of_power_directing_towards_an_end_does_not_exclude_an_order_maintaining_an_attained_end
    (Kind : Type)
    (finalState : Kind)
    (directs preserves pending : Kind → Prop)
    (attained : ¬ pending finalState)
    (direction : ∀ s, directs s → pending s)
    (stability : preserves finalState)
    : preserves finalState ∧ ¬ directs finalState := ⟨stability,fun h => attained (direction _ h)⟩

/-- ST Suppl. 89.4, ad 2 The good of demonic nature. -/
theorem loss_of_merit_does_not_erase_the_natural_good_distinguished_in_the_dionysian_account
    (Person : Type)
    (subject : Person)
    (demon hasNature orientation essentiallyEvil guilty : Person → Prop)
    (caseHere : demon subject ∧ guilty subject)
    (creation : ∀ x, demon x → hasNature x)
    (naturalGood : ∀ x, hasNature x → orientation x)
    (excluded : ∀ x, essentiallyEvil x → ¬ orientation x)
    : guilty subject ∧ ¬ essentiallyEvil subject := ⟨caseHere.2,Aquinas.Prima.a_demon_is_not_evil_by_nature Person demon hasNature orientation essentiallyEvil creation naturalGood excluded subject caseHere.1⟩

/-- ST Suppl. 89.4, ad 3 Essential recompense and secondary effects. -/
theorem immediate_essential_recompense_can_coexist_with_mediated_additional_goods_or_penalties
    (Kind : Type)
    (principal secondary : Kind)
    (immediate mediated : Kind → Prop)
    (core : immediate principal ∧ ¬ mediated principal)
    (instrument : mediated secondary)
    : principal ≠ secondary ∧ ¬ (∀ k, ¬ mediated k) := ⟨fun h => core.2 (h ▸ instrument),fun h => h _ instrument⟩

/-- ST Suppl. 89.5, arg. 1 The scope of the twelve tribes. -/
theorem an_exclusive_scope_for_the_twelve_tribes_would_leave_a_nonmember_outside_the_assembly
    (Person : Type)
    (outsider : Person)
    (tribe attends : Person → Prop)
    (outside : ¬ tribe outsider)
    (limitScope : ∀ p, attends p → tribe p)
    : ¬ (∀ p, attends p) := fun h => outside (limitScope outsider (h outsider))

/-- ST Suppl. 89.5, arg. 2 The wicked in Psalm 1.5. -/
theorem excluding_the_wicked_from_the_judgment_would_exclude_their_presence_only_if_both_expressions_had_one_sense
    (Person : Type)
    (sinner : Person)
    (impious risesInJudgment attends : Person → Prop)
    (caseHere : impious sinner)
    (psalm : ∀ p, impious p → ¬ risesInJudgment p)
    (construal : ∀ p, attends p → risesInJudgment p)
    : ¬ attends sinner := fun h => psalm _ caseHere (construal _ h)

/-- ST Suppl. 89.5, arg. 3 Children who died before mature action. -/
theorem attendance_would_be_unnecessary_for_a_child_only_if_examination_of_personal_merit_were_its_sole_end
    (Person : Type)
    (child : Person)
    (hasPersonalMerit examination needsAppearance : Person → Prop)
    (childhood : ¬ hasPersonalMerit child)
    (subjectMatter : ∀ p, examination p → hasPersonalMerit p)
    (onlyEnd : ∀ p, needsAppearance p → examination p)
    : ¬ needsAppearance child := fun h => childhood (subjectMatter _ (onlyEnd _ h))

/-- ST Suppl. 89.5, s. c. 1 Acts 10.42. -/
theorem either_exhaustive_reading_of_living_and_dead_keeps_the_whole_domain_under_the_judge
    (Person : Type)
    (living dead inJurisdiction attends : Person → Prop)
    (division : ∀ p, living p ∨ dead p)
    (firstClass : ∀ p, living p → inJurisdiction p)
    (secondClass : ∀ p, dead p → inJurisdiction p)
    (publicHearing : ∀ p, inJurisdiction p → attends p)
    : ∀ p, attends p := fun p => publicHearing p ((division p).elim (firstClass p) (secondClass p))

/-- ST Suppl. 89.5, s. c. 2 Every eye shall see him. -/
theorem universal_sight_of_the_coming_judge_requires_universal_attendance_under_the_assembly_reading
    (Person : Type)
    (sees attends : Person → Prop)
    (revelation : ∀ p, sees p)
    (occasion : ∀ p, sees p → attends p)
    : ∀ p, attends p := fun p => occasion p (revelation p)

/-- ST Suppl. 89.5, co. Sufficiency, efficacy and public exaltation. -/
theorem universal_sufficiency_of_the_passion_can_ground_universal_attendance_without_universal_reception_of_its_effect
    (Person : Type)
    (obstructed : Person)
    (sufficient impeded hasEffect attends : Person → Prop)
    (universal : ∀ p, sufficient p)
    (exampleHere : impeded obstructed)
    (obstacle : ∀ p, impeded p → ¬ hasEffect p)
    (fitting : ∀ p, sufficient p → attends p)
    : (∀ p, attends p) ∧ (∃ p, attends p ∧ ¬ hasEffect p) := ⟨fun p => fitting p (universal p),⟨obstructed,fitting _ (universal _),obstacle _ exampleHere⟩⟩

/-- ST Suppl. 89.5, ad 1 The thirteenth tribe and the Gentiles. -/
theorem a_named_set_of_twelve_need_not_exhaust_a_represented_population_that_includes_levi_and_the_nations
    (Person : Type)
    (foreigner : Person)
    (listed called represented : Person → Prop)
    (caseHere : ¬ listed foreigner ∧ called foreigner)
    (extension : ∀ p, called p → represented p)
    : represented foreigner ∧ ¬ (∀ p, represented p → listed p) := ⟨extension _ caseHere.2,fun h => caseHere.1 (h _ (extension _ caseHere.2))⟩

/-- ST Suppl. 89.5, ad 2 Three meanings of standing at judgment. -/
theorem the_two_readings_of_the_psalm_leave_presence_distinct_from_judging_and_from_fresh_examination
    (Person : Type)
    (sinner unbeliever : Person)
    (attends judges examined : Person → Prop)
    (first : attends sinner ∧ ¬ judges sinner)
    (second : attends unbeliever ∧ ¬ examined unbeliever)
    : ¬ (∀ p, attends p → judges p) ∧ ¬ (∀ p, attends p → examined p) := ⟨fun h => first.2 (h _ first.1),fun h => second.2 (h _ second.1)⟩

/-- ST Suppl. 89.5, ad 3 A reason to attend apart from examination. -/
theorem a_child_can_share_the_common_end_of_witnessing_glory_without_examination_of_personal_merits
    (Person : Type)
    (child : Person)
    (seesGlory attends hasPersonalActs examined : Person → Prop)
    (common : seesGlory child)
    (publicAssembly : ∀ p, seesGlory p → attends p)
    (childhood : ¬ hasPersonalActs child)
    (material : ∀ p, examined p → hasPersonalActs p)
    : attends child ∧ ¬ examined child := ⟨publicAssembly _ common,fun h => childhood (material _ h)⟩

end Aquinas.Supplement
