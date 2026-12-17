import Scholasticism.Lombard.ActivePowerArguments
import Scholasticism.Aquinas.UnboundedPowerAndFiniteEffects

namespace Aquinas.Prima

/-- ST I. 25.3, arg. 1 Can the first mover be moved. -/
theorem counting_being_moved_as_a_required_performance_would_make_immobility_incompatible_with_omnipotence
    (Person Kind : Type)
    (god : Person)
    (beingMoved : Kind)
    (omnipotent : Person → Prop)
    (subjectTo : Person → Kind → Prop)
    (required : Kind → Prop)
    (included : required beingMoved)
    (interpretation : ∀ p m, omnipotent p → required m → subjectTo p m)
    (immobility : ¬ subjectTo god beingMoved)
    : ¬ omnipotent god := fun h => immobility (interpretation _ _ h included)

/-- ST I. 25.3, arg. 2 The fidelity of the one who cannot deny himself. -/
theorem the_objection_from_self_denial_requires_including_every_verb_of_action_among_possible_divine_performances
    (Kind : Type)
    (selfDenial : Kind)
    (actionVerb available : Kind → Prop)
    (description : actionVerb selfDenial)
    (fidelity : ¬ available selfDenial)
    : (∃ d, actionVerb d ∧ ¬ available d) ∧ ¬ (∀ d, actionVerb d → available d) := ⟨⟨_,description,fidelity⟩,fun r => fidelity (r _ description)⟩

/-- ST I. 25.3, arg. 3 A new world and remission. -/
theorem a_prayer_about_the_greatest_manifestation_restricts_all_power_only_if_manifestness_ranks_possible_works
    (Kind : Type)
    (pardon world : Kind)
    (scale : Kind → Nat)
    (possible : Kind → Prop)
    (reading : ∀ w, possible w → scale w ≤ scale pardon)
    (greater : scale pardon < scale world)
    : ¬ possible world := fun h => Nat.not_le_of_lt greater (reading _ h)

/-- ST I. 25.3, arg. 4 The threatened loss of necessity. -/
theorem if_every_negation_were_possible_no_assertion_could_be_necessary
    (Kind : Type)
    (negate : Kind → Kind)
    (possible necessary : Kind → Prop)
    (definitionOfNecessity : ∀ d, necessary d → ¬ possible (negate d))
    (necessities : ∃ d, necessary d)
    : (¬ (∀ d, possible d)) ∧ (∃ d, ¬ possible d) := by
  obtain ⟨t,n⟩ := necessities
  have impossible := definitionOfNecessity _ n
  exact ⟨fun h => impossible (h _),⟨_,impossible⟩⟩

/-- ST I. 25.3, s. c. The angel’s word to Mary. -/
theorem the_angels_assurance_about_elizabeth_is_a_counterexample_to_limiting_divine_power_to_ordinary_expectation
    (Kind : Type)
    (conception : Kind)
    (announced possible ordinarilyExpected : Kind → Prop)
    (sign : announced conception ∧ ¬ ordinarilyExpected conception)
    (promise : ∀ w, announced w → possible w)
    : possible conception ∧ ¬ (∀ w, possible w → ordinarilyExpected w) := by
  have p := promise _ sign.1
  exact ⟨p,fun r => sign.2 (r _ p)⟩

/-- ST I. 25.3, co. A rule whose domain can be tested independently. -/
theorem the_subject_predicate_test_distinguishes_absolute_possibility_from_a_power_defined_in_terms_of_itself
    (Person Kind : Type)
    (first limited : Person)
    (omitted : Kind)
    (compatible admitsBeing : Kind → Prop)
    (achieves : Person → Kind → Prop)
    (being : ∀ d, compatible d → admitsBeing d)
    (universality : ∀ d, admitsBeing d → achieves first d)
    (actuality : ∀ a d, achieves a d → compatible d)
    (counterinstance : compatible omitted ∧ ¬ achieves limited omitted)
    : (∀ d, achieves first d ↔ compatible d) ∧ (∀ d, achieves limited d → achieves limited d) ∧ ¬ (∀ d, compatible d → achieves limited d) := by
  exact ⟨fun d => ⟨actuality _ _,fun h => universality _ (being _ h)⟩,fun _ h => h,fun r => counterinstance.2 (r _ counterinstance.1)⟩

/-- ST I. 25.3, co. Socrates sitting and contradictory predication. -/
theorem a_realizable_seated_socrates_and_a_self_contradictory_description_have_different_status_under_the_same_power
    (Kind : Type)
    (seated contradictoryCase : Kind)
    (clashes intelligible achievable : Kind → Prop)
    (openDescription : intelligible seated)
    (inconsistent : clashes contradictoryCase)
    (object : ∀ d, achievable d → intelligible d)
    (opposition : ∀ d, clashes d → ¬ intelligible d)
    (scope : ∀ d, intelligible d → achievable d)
    : achievable seated ∧ ¬ achievable contradictoryCase ∧ seated ≠ contradictoryCase := by
  have h := omnipotence_and_consistency_of_the_object Kind clashes intelligible achievable object opposition scope
  have yes := h.1 _ openDescription
  have no := h.2 _ inconsistent
  exact ⟨yes,no,fun e => no (e ▸ yes)⟩

/-- ST I. 25.3, ad 1 The domain of active omnipotence. -/
theorem an_agent_can_reach_every_active_object_without_being_a_possible_patient_of_the_corresponding_change
    (Kind : Type)
    (work : Kind)
    (possible canAct canReceive : Kind → Prop)
    (realizable : possible work)
    (power : ∀ e, possible e → canAct e)
    (purity : ∀ e, ¬ canReceive e)
    : (canAct work ∧ ¬ canReceive work) ∧ ¬ (∀ e, canAct e → canReceive e) := by
  have h := power _ realizable
  exact ⟨⟨h,purity _⟩,fun r => purity _ (r _ h)⟩

/-- ST I. 25.3, ad 2 Power and failure in acting. -/
theorem the_incapacity_for_sin_follows_from_the_exclusion_of_failed_action_while_action_itself_remains_available
    (Person Kind : Type)
    (god : Person)
    (work : Kind)
    (omnipotent : Person → Prop)
    (available sins fails : Person → Kind → Prop)
    (divine : omnipotent god)
    (fault : ∀ a d, sins a d → fails a d)
    (perfection : ∀ a d, omnipotent a → available a d → ¬ fails a d)
    (workOpen : available god work)
    : (available god work ∧ ¬ sins god work) ∧ ¬ (∃ d, available god d ∧ sins god d) := by
  have h := Lombard.a_capacity_for_a_fault_entails_the_ability_to_fail_in_acting_and_so_is_incompatible_with_omnipotence god omnipotent available sins fails divine fault perfection
  exact ⟨⟨workOpen,fun s => h.2 ⟨_,workOpen,s⟩⟩,h.2⟩

/-- ST I. 25.3, ad 2 The first reading of Aristotle’s example. -/
theorem an_impossible_antecedent_sustains_a_conditional_without_making_its_consequent_possible
    (Kind : Type)
    (admissible willsWrong doesWrong : Kind → Prop)
    (impeccability : ∀ c, admissible c → ¬ willsWrong c)
    (volition : ∀ c, doesWrong c → willsWrong c)
    : (∀ c, admissible c → willsWrong c → doesWrong c) ∧ ¬ (∃ c, admissible c ∧ doesWrong c) := by
  exact ⟨fun c h w => (impeccability c h w).elim,fun ex => by obtain ⟨c,h,w⟩ := ex; exact impeccability c h (volition c w)⟩

/-- ST I. 25.3, ad 2 The other readings of the Topics. -/
theorem appearance_of_wrongdoing_and_the_pagan_use_of_the_word_god_allow_two_different_qualified_readings
    (Person Kind : Type)
    (god jupiter : Person)
    (deed : Kind)
    (appearsWrong fitting : Kind → Prop)
    (titledGod isDivine : Person → Prop)
    (appearance : appearsWrong deed ∧ fitting deed)
    (report : titledGod jupiter ∧ ¬ isDivine jupiter)
    (confession : isDivine god)
    : (¬ (∀ d, appearsWrong d → ¬ fitting d)) ∧ ¬ (∀ p, titledGod p → isDivine p) ∧ jupiter ≠ god := ⟨fun r => r _ appearance.1 appearance.2,fun r => report.2 (r _ report.1),fun e => report.2 (e.symm ▸ confession)⟩

/-- ST I. 25.3, ad 3 Two ways pardon manifests supreme power. -/
theorem free_pardon_excludes_subjection_to_a_superior_law_and_can_order_a_recipient_to_the_infinite_good
    (Person Kind : Type)
    (god : Person)
    (beneficiary : Kind)
    (freelyPardons underLaw : Person → Prop)
    (healed sharesEnd : Kind → Prop)
    (pardon : freelyPardons god)
    (authority : ∀ a, underLaw a → ¬ freelyPardons a)
    (effect : healed beneficiary)
    (destination : ∀ x, healed x → sharesEnd x)
    : ¬ underLaw god ∧ (∃ x, healed x ∧ sharesEnd x) := ⟨fun h => authority _ h pardon,⟨_,effect,destination _ effect⟩⟩

/-- ST I. 25.3, ad 3 A third explanation from the first gift. -/
theorem mercy_at_the_origin_of_a_series_of_debts_can_manifest_the_institution_of_good_as_such
    (Kind : Type)
    (claim : Kind)
    (prior : Kind → Kind → Prop)
    (gratuitous mercy originated : Kind → Prop)
    (termination : WellFounded prior)
    (first : ∀ x, (¬ (∃ p, prior p x)) → gratuitous x)
    (source : ∀ x, gratuitous x → mercy x)
    (institution : ∀ x, gratuitous x → originated x)
    : ∃ r, InSeries prior r claim ∧ mercy r ∧ originated r := by
  obtain ⟨r,chain,free,m⟩ := a_claim_to_a_human_perfection_requires_an_unowed_ground_if_the_order_of_debts_is_well_founded Kind claim prior gratuitous mercy termination first source
  exact ⟨r,chain,m,institution _ free⟩

/-- ST I. 25.3, ad 4 What the nearest cause can produce. -/
theorem a_created_cause_can_lack_an_effect_that_is_absolutely_possible_while_a_contradiction_remains_impossible
    (Kind : Type)
    (extraordinary contradiction : Kind)
    (natural divine absolute : Kind → Prop)
    (exceptional : ¬ natural extraordinary ∧ divine extraordinary)
    (realEffect : ∀ d, divine d → absolute d)
    (naturalEffect : ∀ d, natural d → absolute d)
    (impossibility : ¬ absolute contradiction)
    : (absolute extraordinary ∧ ¬ natural extraordinary) ∧ (¬ divine contradiction ∧ ¬ natural contradiction) ∧ ¬ (∀ d, (¬ natural d) → ¬ divine d) := by
  exact ⟨⟨realEffect _ exceptional.2,exceptional.1⟩,⟨fun h => impossibility (realEffect _ h),fun h => impossibility (naturalEffect _ h)⟩,fun r => r _ exceptional.1 exceptional.2⟩

end Aquinas.Prima
