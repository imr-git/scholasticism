import Scholasticism.Lombard.GrowthAndTemptationArguments
import Scholasticism.Aquinas.SupportOwnershipAndTheScopeOfObservance

namespace Aquinas.ExternalSuggestionAndFaithFromHearing

/-- III.41.1, arg. 1. The objection quotes Luke 4 about demonic recognition of Christ and construes testing as inquiry about an unknown. The relevant condition is settled knowledge of the very matter being tried. -/
theorem testing_an_unknown_power_is_inconsistent_with_prior_knowledge_only_if_that_knowledge_is_already_certain
    {K : Type}
    (sonship : K)
    (recognized certain tested : K → Prop)
    (luke : recognized sonship)
    (construed : ∀ k, recognized k → certain k)
    (inquiry : ∀ k, tested k → ¬ certain k) :
    ¬ tested sonship := fun tried => inquiry _ tried (construed _ luke)

/-- III.41.1, ad 1. Augustine, City of God IX.21, distinguishes what Christ chose to disclose through temporal effects from knowledge of eternal life. Aquinas joins the signs of power to perceived human weakness and reads the conditional address as consistent with recognition by conjecture. -/
theorem conjecture_from_temporal_works_can_coexist_with_uncertainty_about_the_identity_of_the_hungry_man
    {P : Type}
    (christ : P)
    (showsPower showsWeakness suspected certainlyKnown : P → Prop)
    (signs : showsPower christ ∧ showsWeakness christ)
    (evidence : ∀ p, showsPower p → suspected p)
    (unresolved : ∀ p, showsWeakness p → ¬ certainlyKnown p) :
    (suspected christ ∧ ¬ certainlyKnown christ) ∧ ¬ (∀ p, suspected p → certainlyKnown p) := by
  have conjecture := evidence christ signs.1
  have limit := unresolved christ signs.2
  exact ⟨⟨conjecture,limit⟩,fun all => limit (all christ conjecture)⟩

/-- III.41.1, arg. 2. First John 3:8 supplies the end of undoing the adversary’s works. The objection excludes undergoing temptation through a separate principle opposing victory and suffering. -/
theorem the_mission_to_undo_an_adversarys_works_would_exclude_suffering_them_if_passivity_were_incompatible_with_that_mission
    {P : Type}
    (christ : P)
    (overcomes undergoes : P → Prop)
    (mission : overcomes christ)
    (incompatible : ∀ p, overcomes p → ¬ undergoes p) :
    ¬ undergoes christ := incompatible _ mission

/-- III.41.1, ad 2. Following Augustine, On the Trinity XIII, Aquinas distinguishes overcoming by justice and overcoming by force. Christ wills the encounter and is also the one to whom the trial happens. The Spirit leading him and the adversary making the suggestion occupy separate roles. -/
theorem a_freely_accepted_encounter_can_be_undergone_in_justice_without_coercion_or_an_appeal_to_superior_power
    {P : Type}
    (christ : P)
    (willinglyFaces undergoes coerced actsJustly : P → Prop)
    (offers : willinglyFaces christ)
    (endured : undergoes christ)
    (justice : actsJustly christ)
    (free : ∀ p, willinglyFaces p → ¬ coerced p) :
    (undergoes christ ∧ actsJustly christ ∧ ¬ coerced christ) ∧ ¬ (∀ p, undergoes p → coerced p) := by
  have voluntary := free christ offers
  exact ⟨⟨endured,justice,voluntary⟩,fun all => voluntary (all christ endured)⟩

/-- III.41.1, arg. 3. The objection passes from the absence of temptation by the flesh and world to the absence of an external adversary. The inference depends on requiring at least one of the former whenever an external suggestion arises. -/
theorem exclusion_of_one_source_of_temptation_excludes_a_second_only_if_the_sources_are_inseparable
    {P : Type}
    (christ : P)
    (flesh world enemy : P → Prop)
    (absence : ¬ flesh christ ∧ ¬ world christ)
    (combination : ∀ p, enemy p → flesh p ∨ world p) :
    ¬ enemy christ := fun e => (combination _ e).elim absence.1 absence.2

/-- III.41.1, ad 3. Aquinas limits the comparison with other human beings by Hebrews 4:15. The earlier distinction between suggestion and consent in Lombard II.21 supplies the proof about the external trial. The further exclusion of interior disordered desire is stated separately as Christological teaching. -/
theorem an_unconsented_external_suggestion_can_befall_christ_without_the_interior_disorder_denied_of_him
    {P : Type}
    (christ : P)
    (suggested consents guilty disorder : P → Prop)
    (outside : suggested christ)
    (resists : ¬ consents christ)
    (assent : ∀ p, guilty p → consents p)
    (innocence : ¬ disorder christ) :
    ((¬ guilty christ ∧ ¬ (∀ p, suggested p → guilty p)) ∧ suggested christ) ∧ ¬ disorder christ := ⟨⟨Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted christ suggested consents guilty outside resists assent,outside⟩,innocence⟩

/-- III.41.1, s. c.. Matthew 4:1 assigns leading into the desert to the Spirit and testing there to the adversary. The lead and trial can coincide in one narrative without identifying their agents. -/
theorem matthew_distinguishes_the_one_who_leads_from_the_one_who_tests_in_one_narrated_event
    {A E : Type}
    (spirit adversary : A)
    (desert : E)
    (leads tests : A → E → Prop)
    (matthew : leads spirit desert ∧ tests adversary desert)
    (persons : spirit ≠ adversary) :
    ∃ a b e, leads a e ∧ tests b e ∧ a ≠ b := ⟨spirit,adversary,desert,matthew.1,matthew.2,persons⟩

/-- III.41.2, arg. 1. The first objector holds an example must be displayed to the people it is to form. A further identification of such display with direct sight would rule out a narrated private trial. -/
theorem an_unobserved_encounter_cannot_be_exemplary_if_direct_observation_is_required_of_every_learner
    {P : Type}
    (learner : P)
    (sees formed : P → Prop)
    (absent : ¬ sees learner)
    (condition : ∀ p, formed p → sees p) :
    ¬ formed learner := fun h => absent (condition _ h)

/-- III.41.2, ad 1. Hebrews 12 and Romans 10 underwrite the possibility of an example known by faith through hearing. The proof reapplies III.36.2’s distinction of the hearer from the source of testimony. It is conditional on trusted testimony and does not identify an independent human eyewitness of the desert event. -/
theorem a_report_can_form_a_hearer_who_did_not_see_the_temptation
    {P K : Type}
    (source hearer : P)
    (trial : K)
    (sees assents knows formed : P → K → Prop)
    (trusts : P → P → Prop)
    (witness : sees source trial ∧ trusts hearer source)
    (testimony : ∀ p q k, trusts p q → sees q k → assents p k)
    (unseen : ¬ sees hearer trial)
    (direct : ∀ p k, knows p k → sees p k)
    (exampleRule : ∀ p, assents p trial → formed p trial) :
    (formed hearer trial ∧ ¬ sees hearer trial) ∧ ¬ (∀ p, formed p trial → sees p trial) := by
  have evidence := Aquinas.TheTwoAdventsAndTheExtentOfTheFirstWitness.the_witnesses_knowledge_and_the_hearers_faith_exclude_both_total_secrecy_and_universal_direct_sight source hearer trial sees assents knows trusts witness testimony unseen direct
  have learns := exampleRule hearer evidence.1.1
  exact ⟨⟨learns,unseen⟩,fun all => unseen (all hearer learns)⟩

/-- III.41.2, arg. 2. The objector asks whether imitation of a voluntary withdrawal would require everyone to seek danger. The contradiction requires applying such a general duty to an occasion one should avoid. -/
theorem treating_every_occasion_of_temptation_as_one_to_seek_produces_a_conflict_with_the_duty_to_avoid_an_occasion_of_sin
    {A : Type}
    (harmful : A)
    (occasion shouldSeek shouldAvoid : A → Prop)
    (danger : occasion harmful ∧ shouldAvoid harmful)
    (contrary : ∀ a, shouldAvoid a → ¬ shouldSeek a) :
    ¬ (∀ a, occasion a → shouldSeek a) := fun indiscriminate => contrary _ danger.2 (indiscriminate _ danger.1)

/-- III.41.2, ad 2. Aquinas distinguishes placing oneself near sin from opposition prompted by an adversary’s envy of a good work. The same word occasion ranges over both. In the second case the person is undertaking something good and ought not to abandon it for that reason. -/
theorem the_envy_aroused_by_a_good_work_does_not_turn_it_into_an_evil_occasion_one_is_obliged_to_avoid
    {A : Type}
    (goodWork peril : A)
    (opposed nearSin avoid : A → Prop)
    (work : opposed goodWork ∧ ¬ nearSin goodWork)
    (exposure : nearSin peril)
    (judgmentOfCase : ∀ a, avoid a ↔ nearSin a) :
    (avoid peril ∧ ¬ avoid goodWork) ∧ ¬ (∀ a, opposed a → avoid a) := by
  have pursue : ¬ avoid goodWork := fun h => work.2 ((judgmentOfCase _).mp h)
  exact ⟨⟨(judgmentOfCase _).mpr exposure,pursue⟩,fun all => pursue (all goodWork work.1)⟩

/-- III.41.2, arg. 3. The objection takes Matthew 4’s temple episode literally and differentiates its location from the desert. The resulting counterexample concerns exclusivity of place. -/
theorem the_temple_episode_excludes_the_claim_that_every_trial_took_place_in_the_desert
    {E : Type}
    (temple : E)
    (trial inDesert : E → Prop)
    (matthew : trial temple ∧ ¬ inDesert temple) :
    ¬ (∀ e, trial e → inDesert e) := fun all => matthew.2 (all _ matthew.1)

/-- III.41.2, ad 3. Aquinas need not choose a vision or call Jerusalem a desert. Mark asserts a desert temptation without restricting every trial to the desert. The two named scenes witness the positive and negative existential claims. -/
theorem marks_desert_scene_and_matthews_temple_scene_are_consistent_when_marks_location_is_nonexclusive
    {E : Type}
    (desert temple : E)
    (trial inDesert : E → Prop)
    (mark : trial desert ∧ inDesert desert)
    (matthew : trial temple ∧ ¬ inDesert temple) :
    (∃ e, trial e ∧ inDesert e) ∧ (∃ e, trial e ∧ ¬ inDesert e) ∧ ¬ (∀ e, trial e → inDesert e) := ⟨⟨desert,mark⟩,⟨temple,matthew⟩,fun all => matthew.2 (all _ matthew.1)⟩

/-- III.41.2, s. c.. Aquinas’s Latin of Mark 1:13 specifies forty days and forty nights. The Greek and the Nova Vulgata specify the days. The proof takes the shared items, the desert, forty days, and temptation, without requiring a judgment about other sites. -/
theorem marks_report_supplies_a_desert_trial_and_a_duration_while_leaving_open_events_in_other_places
    {E : Type}
    (desert : E)
    (atDesert tried : E → Prop)
    (days : E → Nat)
    (mark : atDesert desert ∧ tried desert ∧ days desert = 40) :
    ∃ e, atDesert e ∧ tried e ∧ days e = 40 := ⟨desert,mark⟩

end Aquinas.ExternalSuggestionAndFaithFromHearing
