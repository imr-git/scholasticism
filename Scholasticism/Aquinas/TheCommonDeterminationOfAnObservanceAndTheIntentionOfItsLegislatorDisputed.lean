import Scholasticism.Aquinas.TheFastsOfIsaiahDanielAndJoelAndTheirProximateMatterDisputed

namespace Aquinas.TheCommonDeterminationOfAnObservanceAndTheIntentionOfItsLegislatorDisputed

/-- II-II.147.3, arg. 1. The objection infers supererogation from the fact that the practice is not identical everywhere and always. The earlier account of determination shows how two means can meet a general requirement though only one local specification is selected. -/
theorem variation_of_observance_by_time_and_place_refutes_only_a_requirement_of_identical_particular_observance
    {D : Type}
    (admissible selected : D → Prop)
    (first second : D)
    (fitness : admissible first ∧ admissible second)
    (determinate : selected first ∧ ¬ selected second) :
    first ≠ second ∧ ¬ (∀ d, admissible d → selected d) := Aquinas.MoralHumanLegislation.a_general_requirement_can_leave_several_determinations_open admissible selected first second fitness determinate

/-- II-II.147.3, arg. 2. The objection fears a snare if a common precept were to bind every person in precisely the same way. Its conclusion needs both the unrestricted scope of transgression and a rule assigning gravity to it. -/
theorem the_objection_about_universal_mortal_fault_requires_every_outward_omission_to_be_a_culpable_transgression
    {P : Type}
    (omits culpablyTransgresses incursGraveFault : P → Prop)
    (scope : ∀ p, omits p → culpablyTransgresses p)
    (gravity : ∀ p, culpablyTransgresses p → incursGraveFault p) :
    ∀ p, omits p → incursGraveFault p := fun p h => gravity p (scope p h)

/-- II-II.147.3, arg. 3. The objector applies Augustine’s warnings concerning unnecessary burdens to imposed observance. The inference needs a premise locating the specific observance among the burdens inconsistent with Christian freedom. -/
theorem augustines_warning_against_burdens_excludes_an_observance_only_if_it_falls_within_his_target_class
    {L : Type}
    (servileBurden consistentWithFreedom : L → Prop)
    (observance : L)
    (analogy : servileBurden observance)
    (augustine : ∀ l, servileBurden l → ¬ consistentWithFreedom l) :
    ¬ consistentWithFreedom observance := augustine observance analogy

/-- II-II.147.3, s. c.. The contrary invokes Jerome’s letter to Lucinus on treating regional rules received from predecessors as binding. A locally binding determination is consistent with a different determination elsewhere. -/
theorem jeromes_acceptance_of_different_provincial_practices_can_ground_a_local_obligation
    {L P : Type}
    (binds : L → P → Prop)
    (received : L → P → Prop)
    (rule : L)
    (region other : P)
    (jerome : received rule region)
    (norm : ∀ l p, received l p → binds l p)
    (elsewhere : ¬ binds rule other) :
    binds rule region ∧ region ≠ other := ⟨norm rule region jerome,fun h => elsewhere (h ▸ norm rule region jerome)⟩

/-- II-II.147.3, ad 1. The reply invokes James 3 and Galatians 5 for widespread human need, then treats ecclesiastical establishment as specification of an already intelligible general aim. Other means may be fit without being selected. -/
theorem need_for_a_general_remedy_and_a_positive_determination_for_common_observance_answer_different_questions
    {D : Type}
    (meetsAim fixedInCommunity : D → Prop)
    (observed alternative : D)
    (fitness : meetsAim observed ∧ meetsAim alternative)
    (determination : fixedInCommunity observed ∧ ¬ fixedInCommunity alternative) :
    (∃ d, meetsAim d ∧ fixedInCommunity d) ∧ (∃ d, meetsAim d ∧ ¬ fixedInCommunity d) := Aquinas.FastingAndItsEnds.a_general_reason_for_fasting_does_not_fix_all_its_observances meetsAim fixedInCommunity observed alternative fitness determination

/-- II-II.147.3, ad 2. Aquinas names contempt for authority and obstruction of the intended end as grounds for grave fault. The case outside the legislator’s intended scope defeats the application of that inference to every external omission. -/
theorem a_reasonable_omission_outside_the_intended_scope_does_not_incur_the_gravity_ascribed_to_contempt_or_frustration_of_the_law
    {P : Type}
    (omits outsideScope contempt frustratesEnd graveForBreach : P → Prop)
    (excused : P)
    (omission : omits excused ∧ outsideScope excused)
    (grounds : ∀ p, graveForBreach p → contempt p ∨ frustratesEnd p)
    (goodCause : ∀ p, outsideScope p → ¬ contempt p ∧ ¬ frustratesEnd p) :
    ¬ (∀ p, omits p → graveForBreach p) := fun h => (grounds excused (h excused omission.1)).elim (goodCause excused omission.2).1 (goodCause excused omission.2).2

/-- II-II.147.3, ad 3. Aquinas restricts Augustine’s objection to additions lacking scriptural, conciliar and universal customary warrant. He takes the historical practice in question to have both of the last two grounds and also interprets Galatians 5 by the aim of spiritual freedom. -/
theorem an_observance_with_conciliar_and_customary_support_is_outside_the_class_augustines_warning_describes
    {L : Type}
    (unwarranted conciliar customary : L → Prop)
    (fast : L)
    (history : conciliar fast ∧ customary fast)
    (scope : ∀ l, unwarranted l → ¬ conciliar l ∧ ¬ customary l) :
    ¬ unwarranted fast := fun h => (scope fast h).1 history.1

/-- II-II.147.4, arg. 1. The objection appeals to Luke 10 to establish the authority of an ecclesiastical precept. The inference to an obligation for every person also needs a premise including everyone in the application of that particular precept. -/
theorem deriving_ecclesiastical_authority_from_luke_ten_does_not_fix_the_personal_scope_of_every_determinate_rule
    {L P : Type}
    (authoritative : L → Prop)
    (within binds : L → P → Prop)
    (rule : L)
    (authority : authoritative rule)
    (scope : ∀ p, within rule p)
    (principle : ∀ l p, authoritative l → within l p → binds l p) :
    ∀ p, binds rule p := fun p => principle rule p authority (scope p)

/-- II-II.147.4, arg. 2. The objector reads Joel 2 on children and infants assembled during a crisis. Requiring an assembly’s entire audience to bear every form of communal observance adds a scope premise to the prophetic text. -/
theorem joels_inclusion_of_children_in_the_assembly_gives_a_fasting_obligation_only_if_assembly_and_observance_are_identified
    {P : Type}
    (includedInAssembly subjectToObservance : P → Prop)
    (child : P)
    (joel : includedInAssembly child)
    (transfer : ∀ p, includedInAssembly p → subjectToObservance p) :
    subjectToObservance child := transfer child joel

/-- II-II.147.4, arg. 3. The objection classifies labor as serving temporal profit and pilgrimage as optional. That ranking does not decide cases where an immediate activity is required to sustain the agent or discharge another duty. -/
theorem the_priority_of_spiritual_duties_excludes_a_claim_for_labor_only_if_the_labor_is_merely_optional_or_temporal_in_the_relevant_sense
    {A : Type}
    (externalWork necessaryForHigherDuty merelyOptional : A → Prop)
    (labor : A)
    (occupation : externalWork labor)
    (duty : necessaryForHigherDuty labor)
    (distinction : ∀ a, necessaryForHigherDuty a → ¬ merelyOptional a) :
    ∃ a, externalWork a ∧ ¬ merelyOptional a := ⟨labor,occupation,distinction labor duty⟩

/-- II-II.147.4, arg. 4. The objection compares voluntary action and acting from necessity using 2 Corinthians 9. The previously established distinction between not having eaten and intending an observance prevents a move from involuntary deprivation alone to a voluntary act. -/
theorem privation_by_necessity_does_not_establish_a_voluntary_intention_to_undertake_that_privation
    {P : Type}
    (hasNotEaten deliberatelyFasts : P → Prop)
    (person : P)
    (privation : hasNotEaten person)
    (necessity : ¬ deliberatelyFasts person) :
    ¬ (∀ p, hasNotEaten p → deliberatelyFasts p) := Aquinas.TheFastsOfIsaiahDanielAndJoelAndTheirProximateMatterDisputed.a_persons_merely_not_having_eaten_before_a_meal_is_insufficient_to_attribute_a_deliberate_act_of_virtue hasNotEaten deliberatelyFasts person privation necessity

/-- II-II.147.4, s. c.. The contrary argues that Christ is with the just, invoking Matthew 28, and infers from Luke 5 that no just person is obliged. The argument depends on matching spiritual indwelling to the sense of presence that qualifies the saying. -/
theorem the_argument_from_the_bridegroom_in_luke_five_requires_the_promised_presence_to_be_the_sense_relevant_to_the_prohibition
    {P : Type}
    (just spirituallyAccompanied accompaniedInTheSaying obliged : P → Prop)
    (promise : ∀ p, just p → spirituallyAccompanied p)
    (reading : ∀ p, spirituallyAccompanied p → accompaniedInTheSaying p)
    (luke : ∀ p, accompaniedInTheSaying p → ¬ obliged p) :
    ∀ p, just p → ¬ obliged p := fun p h => luke p (reading p (promise p h))

/-- II-II.147.4, ad 1. The first reply distinguishes a positive ecclesiastical institution from what is necessary for salvation of itself. Its limited application follows from the prior reasoning about an evident impediment outside the intention of the legislator. -/
theorem a_rule_binding_under_positive_institution_can_exclude_a_case_with_an_evident_impediment
    {P : Type}
    (impediment intended obliged : P → Prop)
    (person : P)
    (fact : impediment person)
    (scope : ∀ p, impediment p → ¬ intended p)
    (authority : ∀ p, obliged p → intended p) :
    ¬ obliged person := Aquinas.FastingAndItsEnds.an_evident_exception_to_a_common_fast_can_fall_outside_the_lawgivers_intention impediment intended obliged person fact scope authority

/-- II-II.147.4, ad 2. The reply treats the needs of children as an evident impediment to the ordinary law and distinguishes Joel and Jonah as exceptional communal signs. The proof represents the difference of occasions and the ordinary exemption. -/
theorem a_call_to_a_whole_community_on_an_exceptional_occasion_does_not_establish_an_ordinary_individual_obligation_for_children
    {S : Type}
    (communityCalled childOrdinarilyObliged : S → Prop)
    (crisis ordinary : S)
    (prophetic : communityCalled crisis)
    (scope : ¬ childOrdinarilyObliged ordinary)
    (other : crisis ≠ ordinary) :
    ∃ a b, a ≠ b ∧ communityCalled a ∧ ¬ childOrdinarilyObliged b := ⟨crisis,ordinary,other,prophetic,scope⟩

/-- II-II.147.4, ad 3. Aquinas distinguishes optional travel or work from tasks immediately necessary for a bodily or spiritual good. His general account of equity implies a literal exception where observance frustrates the common end and timely consultation is unavailable. He also records the ordinary recourse or customary consent in other cases. -/
theorem necessity_and_a_conflict_with_a_more_urgent_duty_can_take_a_case_outside_literal_observance
    {A : Type}
    (harmsEnd urgent cannotConsult exempt : A → Prop)
    (occasion : A)
    (conflict : harmsEnd occasion)
    (duty : urgent occasion)
    (time : ∀ a, urgent a → cannotConsult a)
    (equity : ∀ a, harmsEnd a → cannotConsult a → exempt a) :
    exempt occasion := Aquinas.MoralForceOfLaw.urgent_exception_follows_the_purpose_of_the_common_rule harmsEnd urgent cannotConsult exempt occasion conflict duty time equity

/-- II-II.147.4, ad 4. Aquinas distinguishes resources genuinely accessible for sustenance from a person’s dependence on scattered alms. The latter can supply an impediment. Both cases may involve poverty while their practical capacities differ. -/
theorem material_poverty_does_not_alone_decide_the_scope_of_the_historical_observance
    {P : Type}
    (poor hasAccessWhenRequired : P → Prop)
    (first second : P)
    (one : poor first ∧ hasAccessWhenRequired first)
    (other : poor second ∧ ¬ hasAccessWhenRequired second) :
    (∃ p, poor p ∧ hasAccessWhenRequired p) ∧ (∃ p, poor p ∧ ¬ hasAccessWhenRequired p) := ⟨⟨first,one⟩,⟨second,other⟩⟩

/-- II-II.147.4, ad 5. The reply answers the contrary separately. Chrysostom reads the disciples’ immaturity and Christ’s bodily presence. Jerome reads the passing of earlier observances. Augustine distinguishes mourning and spiritually joyful attention. The last reading supplies a case that survives an exclusion of mournful fasting. -/
theorem the_three_readings_of_the_bridegroom_saying_do_not_all_exclude_every_spiritually_joyful_observance
    {A : Type}
    (mournful joyous fittingForPerfect : A → Prop)
    (contemplative : A)
    (augustine : joyous contemplative ∧ fittingForPerfect contemplative)
    (distinction : ∀ a, joyous a → ¬ mournful a) :
    ∃ a, fittingForPerfect a ∧ ¬ mournful a := ⟨contemplative,augustine.2,distinction contemplative augustine.1⟩

end Aquinas.TheCommonDeterminationOfAnObservanceAndTheIntentionOfItsLegislatorDisputed
