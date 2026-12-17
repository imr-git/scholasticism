import Scholasticism.Aquinas.SupplementPurposeAndConsent

import Scholasticism.Aquinas.MartyrdomAndWitness

namespace Aquinas.Supplement

/-- ST Suppl. 96.6, arg. 1 Obligation and counsel. -/
theorem requiring_supererogation_would_exclude_any_confession_required_in_its_circumstances
    (Kind : Type)
    (confession : Kind)
    (required beyond crowned : Kind → Prop)
    (romans : required confession)
    (exclusion : ∀ k, required k → ¬ beyond k)
    (gloss : ∀ k, crowned k → beyond k)
    : ¬ crowned confession := fun h => exclusion _ romans (gloss _ h)

/-- ST Suppl. 96.6, arg. 2 What the persecuted person chooses. -/
theorem the_external_origin_of_a_trial_would_exclude_merit_only_if_it_excluded_free_endurance
    (imposed freelyBorne rewarded : Prop)
    (external : imposed)
    (blocks : imposed → ¬ freelyBorne)
    (liberty : rewarded → freelyBorne)
    : ¬ rewarded := fun h => blocks external (liberty h)

/-- ST Suppl. 96.6, arg. 3 John, Stephen and the Innocents. -/
theorem bernards_three_cases_distinguish_will_from_the_completed_exterior_event
    (Person : Type)
    (john stephen innocents : Person)
    (intends dies : Person → Prop)
    (first : intends john ∧ ¬ dies john)
    (both : intends stephen ∧ dies stephen)
    (last : dies innocents ∧ ¬ intends innocents)
    : (∃ p, intends p ∧ dies p) ∧ ¬ (∀ p, intends p → dies p) ∧ ¬ (∀ p, dies p → intends p) := ⟨⟨stephen,both⟩,fun h => first.2 (h _ first.1),fun h => last.2 (h _ last.1)⟩

/-- ST Suppl. 96.6, arg. 4 Simeon’s sword and inward grief. -/
theorem ranking_every_title_by_subjective_grief_would_transfer_the_mothers_case_to_exterior_suffering
    (outward inward : Nat)
    (titled : Nat → Prop)
    (comparison : outward ≤ inward)
    (transfers : ∀ x y, x ≤ y → titled x → titled y)
    (excludedCase : ¬ titled inward)
    : ¬ titled outward := fun h => excludedCase (transfers _ _ comparison h)

/-- ST Suppl. 96.6, arg. 5 Gregory’s metaphor of peacetime martyrdom. -/
theorem identifying_every_analogical_martyrdom_with_the_technical_kind_would_include_penance
    (Kind : Type)
    (penance : Kind)
    (calledMartyrdom titled : Kind → Prop)
    (saying : calledMartyrdom penance)
    (scope : ¬ titled penance)
    : ¬ (∀ k, calledMartyrdom k → titled k) := fun h => scope (h _ saying)

/-- ST Suppl. 96.6, arg. 6 The argument from a historical commemoration. -/
theorem a_commemorated_case_classified_as_unlawful_creates_a_conflict_for_an_unqualified_award_rule
    (Kind : Type)
    (reportedCase : Kind)
    (commemorated lawful titled : Kind → Prop)
    (report : commemorated reportedCase ∧ ¬ lawful reportedCase)
    (requirement : ∀ k, titled k → lawful k)
    : ¬ (∀ k, commemorated k → titled k) := fun h => report.2 (requirement _ (h _ report.1))

/-- ST Suppl. 96.6, arg. 7 Surviving the initial wound. -/
theorem survival_for_an_interval_poses_an_objection_only_if_it_marks_the_end_of_the_trial
    (survives ceased untilDeath crown : Prop)
    (interval : survives)
    (inference : survives → ceased)
    (limits : ceased → ¬ untilDeath)
    (required : crown → untilDeath)
    : ¬ crown := fun h => limits (inference interval) (required h)

/-- ST Suppl. 96.6, arg. 8 Loss of possessions. -/
theorem a_subjective_preference_for_property_could_transfer_the_reward_only_if_the_rule_tracks_that_preference
    (property body : Nat)
    (sufficient : Nat → Prop)
    (value : body ≤ property)
    (transfer : ∀ x y, x ≤ y → sufficient x → sufficient y)
    (boundary : ¬ sufficient property)
    : ¬ sufficient body := fun h => boundary (transfer _ _ value h)

/-- ST Suppl. 96.6, arg. 9 Faith, justice and charity. -/
theorem a_comparison_between_virtues_cannot_by_itself_determine_which_act_counts_as_witness
    (faith justice : Nat)
    (titled : Nat → Prop)
    (ranking : faith < justice)
    (transfers : ∀ x y, x < y → titled x → titled y)
    (other : ¬ titled justice)
    : ¬ titled faith := fun h => other (transfers _ _ ranking h)

/-- ST Suppl. 96.6, arg. 10 Where truth comes from. -/
theorem a_common_divine_origin_for_truth_would_be_sufficient_only_if_origin_determined_the_end_of_testimony
    (Kind : Type)
    (divineOrigin orderedToChrist sufficient : Kind → Prop)
    (origin : ∀ k, divineOrigin k)
    (changesRelation : ∀ k, divineOrigin k → orderedToChrist k)
    (sufficientRule : ∀ k, orderedToChrist k → sufficient k)
    : ∀ k, sufficient k := fun k => sufficientRule _ (changesRelation _ (origin _))

/-- ST Suppl. 96.6, arg. 11 Public and private goods. -/
theorem transferring_a_title_by_community_of_the_good_requires_one_unchanged_order_of_ends
    (publicGood privateGood : Nat)
    (crowned : Nat → Prop)
    (rank : privateGood < publicGood)
    (monotone : ∀ x y, x < y → crowned x → crowned y)
    (limit : ¬ crowned publicGood)
    : ¬ crowned privateGood := fun h => limit (monotone _ _ rank h)

/-- ST Suppl. 96.6, arg. 12 The Holy Innocents. -/
theorem commemoration_in_the_absence_of_free_choice_defeats_a_universal_claim_about_personal_merit
    (Person : Type)
    (child : Person)
    (commemorated free merited : Person → Prop)
    (caseGiven : commemorated child ∧ ¬ free child)
    (criterion : ∀ p, merited p → free p)
    : ¬ (∀ p, commemorated p → merited p) := fun h => caseGiven.2 (criterion _ (h _ caseGiven.1))

/-- ST Suppl. 96.6, s. c. 1 Augustine’s comparison of states. -/
theorem augustines_comparison_supports_the_crown_only_with_a_rule_preserving_eligibility_for_it
    (virginity martyrdom : Nat)
    (eligible : Nat → Prop)
    (order : virginity ≤ martyrdom)
    (priorTitle : eligible virginity)
    (transfer : ∀ x y, x ≤ y → eligible x → eligible y)
    : eligible martyrdom := transfer _ _ order priorTitle

/-- ST Suppl. 96.6, s. c. 2 The special difficulty of the trial. -/
theorem special_recognition_requires_a_distinctive_kind_of_endurance_in_the_contest_analogy
    (Kind : Type)
    (witness : Kind)
    (endured exceptional honored : Kind → Prop)
    (trial : endured witness ∧ exceptional witness)
    (analogy : ∀ k, endured k → exceptional k → honored k)
    : honored witness := analogy _ trial.1 trial.2

/-- ST Suppl. 96.6, co. The cause of a martyr. -/
theorem the_endured_trial_and_its_cause_are_distinct_conditions_of_the_witness
    (Kind : Type)
    (witness other : Kind)
    (faithful mortal fortitude qualifies : Kind → Prop)
    (cause : faithful witness)
    (trial : mortal witness)
    (courage : ∀ a, faithful a → mortal a → fortitude a)
    (otherCase : mortal other ∧ ¬ faithful other)
    (necessary : ∀ a, qualifies a → faithful a)
    : fortitude witness ∧ ¬ (∀ a, mortal a → qualifies a) := ⟨Aquinas.MartyrdomAndWitness.remaining_faithful_under_mortal_persecution_fits_the_proper_matter_of_fortitude faithful mortal fortitude witness cause trial courage,fun h => otherCase.2 (necessary _ (h _ otherCase.1))⟩

/-- ST Suppl. 96.6, ad 1 An obligation in a particular case. -/
theorem a_required_act_can_retain_the_perfection_on_which_its_special_title_depends
    (Kind : Type)
    (confession : Kind)
    (obligatory excellent crowned : Kind → Prop)
    (caseGiven : obligatory confession ∧ excellent confession)
    (cause : ∀ k, excellent k → crowned k)
    : ∃ k, obligatory k ∧ crowned k := ⟨confession,caseGiven.1,cause _ caseGiven.2⟩

/-- ST Suppl. 96.6, ad 2 The person’s voluntary endurance. -/
theorem an_imposed_trial_can_express_a_voluntary_fidelity_understood_as_a_sign_of_charity
    (Kind : Type)
    (testimony : Kind)
    (imposed endured expressesCharity excellentSign : Kind → Prop)
    (external : imposed testimony)
    (endurance : endured testimony)
    (love : expressesCharity testimony)
    (signRule : ∀ k, expressesCharity k → excellentSign k)
    : imposed testimony ∧ (∃ k, endured k ∧ excellentSign k) := ⟨external,Aquinas.MartyrdomAndWitness.the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses endured expressesCharity excellentSign testimony endurance love signRule⟩

/-- ST Suppl. 96.6, ad 3 Intention and the completed act. -/
theorem a_greater_root_of_charity_and_absence_of_the_completed_trial_can_coexist
    (Person : Type)
    (intending enduring : Person)
    (charity : Person → Nat)
    (completed aureole : Person → Prop)
    (love : charity enduring < charity intending)
    (casesGiven : ¬ completed intending ∧ aureole enduring)
    (title : ∀ p, aureole p → completed p)
    : charity enduring < charity intending ∧ ¬ aureole intending ∧ aureole enduring := ⟨love,fun h => casesGiven.1 (title _ h),casesGiven.2⟩

/-- ST Suppl. 96.6, ad 4 Two uses of martyr. -/
theorem the_metaphorical_use_for_marys_grief_need_not_meet_the_technical_bodily_criterion
    (Person : Type)
    (mary : Person)
    (calledMartyr bodilyTrial technical : Person → Prop)
    (mothersGrief : calledMartyr mary ∧ ¬ bodilyTrial mary)
    (requirement : ∀ p, technical p → bodilyTrial p)
    : ∃ p, calledMartyr p ∧ ¬ technical p := ⟨mary,mothersGrief.1,fun h => mothersGrief.2 (requirement _ h)⟩

/-- ST Suppl. 96.6, ad 5 Duration, intensity and purpose. -/
theorem greater_duration_of_penance_does_not_imply_greater_intensity_or_the_same_end
    (Kind : Type)
    (penance trial : Kind)
    (duration intensity : Kind → Nat)
    (longer : duration trial < duration penance)
    (sharper : intensity penance < intensity trial)
    : ¬ (∀ x y, duration x < duration y → intensity x < intensity y) := fun h => (Nat.lt_asymm sharper) (h _ _ longer)

/-- ST Suppl. 96.6, ad 6 The limits of the historical report. -/
theorem belief_about_one_commemorated_episode_does_not_yield_a_general_permission
    (Kind : Type)
    (episode other : Kind)
    (reportedException : Kind → Prop)
    (specific : reportedException episode)
    (outside : ¬ reportedException other)
    : (∃ k, reportedException k) ∧ ¬ (∀ k, reportedException k) := ⟨⟨episode,specific⟩,fun h => outside (h _)⟩

/-- ST Suppl. 96.6, ad 7 Cecilia, Marcellus and Sylvester. -/
theorem the_continuity_of_the_trial_to_death_and_the_immediate_physical_cause_are_independent
    (Person : Type)
    (prisoner released : Person)
    (continues directWound crown : Person → Prop)
    (inPrison : continues prisoner ∧ ¬ directWound prisoner)
    (atPeace : ¬ continues released)
    (criterion : ∀ p, crown p ↔ continues p)
    : (∃ p, crown p ∧ ¬ directWound p) ∧ ¬ crown released := ⟨⟨prisoner,(criterion _).mpr inPrison.1,inPrison.2⟩,fun h => atPeace ((criterion _).mp h)⟩

/-- ST Suppl. 96.6, ad 8 Material deprivation and fortitude. -/
theorem the_loss_of_property_alone_lacks_the_bodily_danger_required_by_the_technical_title
    (Person : Type)
    (dispossessed : Person)
    (loss bodilyPeril crown : Person → Prop)
    (caseGiven : loss dispossessed ∧ ¬ bodilyPeril dispossessed)
    (title : ∀ p, crown p → bodilyPeril p)
    : ∃ p, loss p ∧ ¬ crown p := ⟨dispossessed,caseGiven.1,fun h => caseGiven.2 (title _ h)⟩

/-- ST Suppl. 96.6, ad 9 The case of Agnes. -/
theorem a_public_work_directed_to_christ_can_bear_witness_in_the_absence_of_a_demand_for_verbal_profession
    (Kind : Type)
    (act : Kind)
    (standsForVirtue expressesFaith verbalDemand : Kind → Prop)
    (virtue : standsForVirtue act)
    (relation : ∀ k, standsForVirtue k → expressesFaith k)
    (circumstances : ¬ verbalDemand act)
    : ∃ k, expressesFaith k ∧ ¬ verbalDemand k := Aquinas.MartyrdomAndWitness.witness_by_a_just_deed_can_express_faith_without_a_verbal_denial_being_demanded standsForVirtue expressesFaith verbalDemand act virtue relation circumstances

/-- ST Suppl. 96.6, ad 10 The object and end of speaking truly. -/
theorem a_truth_outside_the_articles_of_faith_can_be_confessed_for_the_same_end_under_an_additional_intention
    (Kind : Type)
    (otherTruth : Kind)
    (article relatedEnd witnesses : Kind → Prop)
    (caseGiven : ¬ article otherTruth ∧ relatedEnd otherTruth)
    (throughEnd : ∀ k, relatedEnd k → witnesses k)
    : ∃ k, witnesses k ∧ ¬ article k := ⟨otherTruth,throughEnd _ caseGiven.2,caseGiven.1⟩

/-- ST Suppl. 96.6, ad 11 The end of a public service. -/
theorem the_public_character_of_a_created_good_does_not_determine_its_relation_to_the_uncreated_end
    (Kind : Type)
    (one two : Kind)
    (publicService christEnd title : Kind → Prop)
    (publicCases : publicService one ∧ publicService two)
    (ends : christEnd one ∧ ¬ christEnd two)
    (criterion : ∀ k, title k ↔ christEnd k)
    : publicService one ∧ publicService two ∧ title one ∧ ¬ title two := ⟨publicCases.1,publicCases.2,(criterion _).mpr ends.1,fun h => ends.2 ((criterion _).mp h)⟩

/-- ST Suppl. 96.6, ad 12 Two accounts of the children’s reward. -/
theorem the_two_reported_accounts_of_the_innocents_support_either_full_voluntary_merit_or_a_participated_joy
    (free full participated joy : Prop)
    (accounts : free ∨ ¬ free)
    (first : free → full)
    (second : ¬ free → participated)
    (fullJoy : full → joy)
    (sharedJoy : participated → joy)
    : (full ∨ participated) ∧ joy := by
  rcases accounts with h | h
  · exact ⟨Or.inl (first h),fullJoy (first h)⟩
  · exact ⟨Or.inr (second h),sharedJoy (second h)⟩

end Aquinas.Supplement
