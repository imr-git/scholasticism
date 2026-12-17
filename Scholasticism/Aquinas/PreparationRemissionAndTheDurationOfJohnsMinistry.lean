import Scholasticism.Aquinas.ThePrecursorsCommissionAndTheNameOfHisBaptism

namespace Aquinas.PreparationRemissionAndTheDurationOfJohnsMinistry

/-- III.38.3, arg. 1. The objection reads Mark 1:4 as assigning the remission aimed at to the water rite’s own action. A second premise connects remission with conferring grace. -/
theorem marks_phrase_for_remission_entails_conferral_by_john_only_if_a_rites_end_is_its_immediate_effect
    {R : Type}
    (john : R)
    (aimsAtRemission remits confersGrace : R → Prop)
    (mark : aimsAtRemission john)
    (immediate : ∀ r, aimsAtRemission r → remits r)
    (grace : ∀ r, remits r → confersGrace r) :
    confersGrace john := grace _ (immediate _ mark)

/-- III.38.3, ad 1. Bede’s first reading distinguishes the rite John gives from the baptism he preaches. John’s promise of another baptizer allows him to proclaim what he does not effect by his own rite. Aquinas also allows an ordered sequence through repentance to remission. -/
theorem the_one_who_preaches_a_later_baptism_need_not_be_its_giver_and_the_baptism_he_gives_can_have_a_preparatory_purpose
    {R : Type}
    (johns christs : R)
    (givenByJohn preachedByJohn confersRemission : R → Prop)
    (presentRite : givenByJohn johns ∧ ¬ confersRemission johns)
    (futureRite : preachedByJohn christs ∧ confersRemission christs)
    (limit : ¬ givenByJohn christs) :
    (johns ≠ christs ∧ preachedByJohn christs) ∧ ¬ (∀ r, preachedByJohn r → givenByJohn r) := ⟨⟨fun eq => presentRite.2 (eq ▸ futureRite.2),futureRite.1⟩,fun rule => limit (rule _ futureRite.1)⟩

/-- III.38.3, arg. 2. The objection cites Matthew and Mark on confession accompanying John’s washing. A confession aimed at remission is treated as a guarantee that the accompanying water rite itself confers grace. -/
theorem confession_aiming_at_remission_would_identify_the_water_rite_as_the_source_of_grace_only_if_the_two_effects_were_immediate_and_inseparable
    {R : Type}
    (john : R)
    (accompaniedByConfession aimedAtRemission confersGrace : R → Prop)
    (gospels : accompaniedByConfession john)
    (goal : ∀ r, accompaniedByConfession r → aimedAtRemission r)
    (transfer : ∀ r, aimedAtRemission r → confersGrace r) :
    confersGrace john := transfer _ (goal _ gospels)

/-- III.38.3, ad 2. Aquinas locates the remission sought through subsequent repentance and Christ’s baptism. A recipient who confesses at the earlier occasion and expects the effect at a different occasion separates final orientation from immediate acquisition. -/
theorem a_confession_ordered_to_later_remission_does_not_assign_its_effect_to_the_preceding_water_rite
    {T : Type}
    (jordan later : T)
    (confession remission : T → Prop)
    (earlierAct : confession jordan)
    (temporal : ¬ remission jordan)
    (endOfPreparation : remission later) :
    (confession jordan ∧ remission later) ∧ jordan ≠ later := ⟨⟨earlierAct,endOfPreparation⟩,fun e => temporal (e ▸ endOfPreparation)⟩

/-- III.38.3, arg. 3. The objection uses Bede on circumcision and the greater proximity of John’s washing to Christian baptism. Transferring restorative efficacy needs the rule that greater proximity also transfers the earlier rite’s particular effect. -/
theorem a_fortiori_from_circumcision_requires_remission_to_increase_with_a_rites_likeness_to_christian_baptism
    {R : Type}
    (circumcision john : R)
    (nearer : R → R → Prop)
    (remits : R → Prop)
    (comparison : nearer john circumcision)
    (bede : remits circumcision)
    (monotone : ∀ r s, nearer r s → remits s → remits r) :
    remits john := monotone _ _ comparison bede

/-- III.38.3, ad 3. Aquinas distinguishes a rite instituted as a remedy for original sin and John’s rite instituted as preparation. A resemblance of external practice between rites need not determine the effect assigned to each by its institution. -/
theorem distinguishing_the_instituted_ends_of_circumcision_and_johns_rite_blocks_an_inference_from_resemblance_to_a_common_effect
    {R : Type}
    (law john : R)
    (institutedAsRemedy solelyPreparatory : R → Prop)
    (similar : R → R → Prop)
    (old : institutedAsRemedy law)
    (precursor : solelyPreparatory john)
    (difference : ∀ r, solelyPreparatory r → ¬ institutedAsRemedy r)
    (resemblance : similar john law) :
    (institutedAsRemedy law ∧ ¬ institutedAsRemedy john) ∧ ¬ (∀ r s, similar r s → institutedAsRemedy s → institutedAsRemedy r) := ⟨⟨old,difference _ precursor⟩,fun all => difference _ precursor (all _ _ resemblance old)⟩

/-- III.38.3, s. c.. Gregory’s reading of Matthew 3:11 denies the power to remit sins to John’s water rite. Since conferral of the grace in question brings remission, that grace is excluded as an effect produced by the rite. -/
theorem gregorys_water_and_spirit_distinction_excludes_conferral_of_grace_by_a_rite_that_cannot_release_sins
    {R : Type}
    (john : R)
    (inWater releasesSin givesGrace : R → Prop)
    (matthew : inWater john)
    (gregory : ¬ releasesSin john)
    (grace : ∀ r, givesGrace r → releasesSin r) :
    inWater john ∧ ¬ givesGrace john := ⟨matthew,fun effect => gregory (grace _ effect)⟩

/-- III.38.4, arg. 1. The objection argues from one reason for John’s baptism to the exclusion of every other person. It must assume every recipient has this very role, and only Christ does. -/
theorem the_purpose_of_baptizing_christ_excludes_other_recipients_only_if_it_exhausts_the_rites_recipient_conditions
    {P : Type}
    (christ : P)
    (receives uniqueRole : P → Prop)
    (exhaustion : ∀ p, receives p → uniqueRole p)
    (christOnly : ∀ p, uniqueRole p → p = christ) :
    ∀ p, receives p → p = christ := fun p reception => christOnly p (exhaustion p reception)

/-- III.38.4, ad 1. The reply refers to the several purposes already given and adds avoiding an erroneous estimate of John’s rite. A second recipient reached under its preparatory purpose suffices to disprove an exclusive reading of the first aim. -/
theorem one_rite_can_be_fitting_for_christs_baptism_and_for_a_different_recipient_being_prepared
    {P : Type}
    (christ other : P)
    (receives prepared : P → Prop)
    (distinct : other ≠ christ)
    (first : receives christ)
    (disposition : prepared other)
    (purpose : ∀ p, prepared p → receives p) :
    (receives christ ∧ receives other) ∧ ¬ (∀ p, receives p → p = christ) := ⟨⟨first,purpose _ disposition⟩,fun exclusive => distinct (exclusive _ (purpose _ disposition))⟩

/-- III.38.4, arg. 2. The objector counts conferring sanctity upon the water and receiving grace as the only possibilities. A recipient who does neither is excluded if that pair exhausts the alternatives. -/
theorem the_dilemma_about_giving_to_or_receiving_from_the_rite_excludes_other_recipients_only_after_restricting_what_they_might_receive
    {P : Type}
    (other : P)
    (receives receivesGrace givesSanctity : P → Prop)
    (dilemma : ∀ p, receives p → receivesGrace p ∨ givesSanctity p)
    (first : ¬ receivesGrace other)
    (second : ¬ givesSanctity other) :
    ¬ receives other := fun act => (dilemma _ act).elim first second

/-- III.38.4, ad 2. Aquinas identifies the thing received by other persons as a sign of repentance. An actual recipient receiving that sign while satisfying neither term of the objection’s dilemma refutes its exhaustiveness. -/
theorem receiving_a_sign_of_repentance_supplies_a_third_case_beyond_conferring_sanctity_and_receiving_grace_from_johns_rite
    {P : Type}
    (other : P)
    (receives receivesSign givenGrace givesSanctity : P → Prop)
    (preparation : receives other ∧ receivesSign other)
    (limit : ¬ givenGrace other ∧ ¬ givesSanctity other) :
    receivesSign other ∧ ¬ (∀ p, receives p → givenGrace p ∨ givesSanctity p) := ⟨preparation.2,fun all => (all _ preparation.1).elim limit.1 limit.2⟩

/-- III.38.4, arg. 3. The objection argues from the broader recipients of Christ’s baptism to a similar distribution under John. An individual outside the reported scope of John’s rite but within that of Christ’s excludes equality of the two recipient conditions. -/
theorem the_preparatory_and_completed_rites_have_the_same_recipients_only_if_their_requirements_coincide
    {P : Type}
    (child : P)
    (christsScope johnsScope : P → Prop)
    (receivable : christsScope child)
    (report : ¬ johnsScope child) :
    ¬ (∀ p, christsScope p ↔ johnsScope p) := fun same => report ((same _).mp receivable)

/-- III.38.4, ad 3. Aquinas distinguishes the capacity for repentance that he attributes to John’s recipients and the wider scope he attributes to Christian baptism. The child supplies a counterinstance to requiring the two recipient groups to coincide. The separate discussion of the historical mission to Gentiles is not required here. -/
theorem a_preparatory_rite_requiring_the_recipients_own_repentance_can_have_narrower_scope_than_the_later_baptism
    {P : Type}
    (child : P)
    (johns christs personalRepentance : P → Prop)
    (condition : ∀ p, johns p → personalRepentance p)
    (age : ¬ personalRepentance child)
    (newRite : christs child) :
    (christs child ∧ ¬ johns child) ∧ ¬ (∀ p, christs p → johns p) := ⟨⟨newRite,fun act => age (condition _ act)⟩,fun same => age (condition _ (same _ newRite))⟩

/-- III.38.4, s. c.. Luke 3:21 puts the people receiving baptism and Jesus receiving it in the same scene. With another person among the people one obtains a witness against the exclusive assertion that only Jesus received it. -/
theorem luke_names_the_people_and_jesus_in_one_baptismal_scene
    {P : Type}
    (jesus other : P)
    (received : P → Prop)
    (christ : received jesus)
    (people : received other)
    (distinction : other ≠ jesus) :
    received jesus ∧ ¬ (∀ p, received p → p = jesus) := ⟨christ,fun lone => distinction (lone _ people)⟩

/-- III.38.5, arg. 1. The objector invokes the descent of the dove, the Father’s voice and John’s witness. It takes these as sufficient fulfillment of the whole office in John 1:31. A conclusion ending the task depends on this exhaustion assumption. -/
theorem the_testimonies_at_christs_baptism_exhaust_johns_task_only_if_manifestation_at_that_event_is_already_complete_for_all_relevant_hearers
    {T : Type}
    (atJordan : T)
    (signsGiven complete noFurtherTask : T → Prop)
    (witnesses : signsGiven atJordan)
    (sufficiency : ∀ t, signsGiven t → complete t)
    (conclusionRule : ∀ t, complete t → noFurtherTask t) :
    noFurtherTask atJordan := conclusionRule _ (sufficiency _ witnesses)

/-- III.38.5, ad 1. The reply says that Christ had not yet been fully manifested. In the case of an uninformed hearer needing the message, a single manifestation cannot be equated with completion of the work for every hearer. -/
theorem one_genuine_manifestation_does_not_complete_an_office_while_some_hearers_still_require_its_testimony
    {P : Type}
    (hearer : P)
    (informed : P → Prop)
    (witnessedAtJordan complete : Prop)
    (event : witnessedAtJordan)
    (remaining : ¬ informed hearer)
    (all : complete → ∀ p, informed p) :
    witnessedAtJordan ∧ ¬ complete := ⟨event,fun finished => remaining (all finished hearer)⟩

/-- III.38.5, arg. 2. Augustine’s sequence reports Christ’s baptism and cessation of John’s. The objection draws the stronger claim that the dates coincide, which needs a premise collapsing every allowed subsequent time to the same date. -/
theorem the_statement_that_johns_baptism_ceased_after_christs_baptism_fixes_no_equal_date_without_a_further_reading_of_immediacy
    {T : Type}
    (jordan cessation : T)
    (atOrAfter : T → T → Prop)
    (order : atOrAfter cessation jordan)
    (immediate : ∀ t, atOrAfter t jordan → t = jordan) :
    cessation = jordan := immediate _ order

/-- III.38.5, ad 2. Aquinas names John’s imprisonment as the time of cessation, preserving the sequence in Augustine. A date strictly later than Christ’s baptism cannot coincide with that baptism’s date. -/
theorem johns_baptism_can_cease_at_his_imprisonment_while_continuing_for_a_time_after_christs_baptism
    (jordan custody cessation : Nat)
    (later : jordan < custody)
    (ceases : cessation = custody) :
    jordan < cessation ∧ cessation ≠ jordan := by omega

/-- III.38.5, arg. 3. The objection takes Christ’s baptism as the onset of the regenerative power of the water. Its conclusion requires a rule excluding every overlap between the new rite and John’s preparatory office. -/
theorem the_beginning_of_christs_baptism_would_end_johns_immediately_only_if_one_preparatory_rite_and_the_other_rites_start_could_not_overlap
    {T : Type}
    (jordan : T)
    (newRiteReady johnContinues : T → Prop)
    (beginning : newRiteReady jordan)
    (exclusion : ∀ t, newRiteReady t → ¬ johnContinues t) :
    ¬ johnContinues jordan := exclusion _ beginning

/-- III.38.5, ad 3. Aquinas distinguishes two recipients and two ends. The completed event involving Christ does not exhaust John’s remaining task of directing others. The previous article-body distinction supplies that remaining purpose. -/
theorem the_completed_baptism_of_christ_and_the_unfinished_preparation_of_other_people_can_belong_to_the_same_later_stage
    {T : Type}
    (afterJordan : T)
    (christAlreadyBaptized directsOthers purpose : T → Prop)
    (event : christAlreadyBaptized afterJordan)
    (hearers : directsOthers afterJordan)
    (mission : ∀ t, directsOthers t → purpose t) :
    (christAlreadyBaptized afterJordan ∧ purpose afterJordan) ∧ ¬ (∀ t, christAlreadyBaptized t → ¬ purpose t) := by
  have task := Aquinas.Tertia.a_precursors_remaining_task_can_survive_a_single_event T afterJordan directsOthers purpose hearers mission
  exact ⟨⟨event,task⟩,fun all => all _ event task⟩

/-- III.38.5, s. c.. John 3:22–23 describes both activities together. On the premise that Jesus’s baptismal ministry followed his own baptism, the scene supplies a later time when John’s work still proceeded. -/
theorem johns_gospel_reports_a_stage_of_overlapping_activities_after_jesus_had_been_baptized
    {T : Type}
    (commonTime : T)
    (christsMinistry johnsMinistry afterJordan : T → Prop)
    (john : christsMinistry commonTime ∧ johnsMinistry commonTime)
    (timing : ∀ t, christsMinistry t → afterJordan t) :
    ∃ t, afterJordan t ∧ christsMinistry t ∧ johnsMinistry t := ⟨commonTime,timing _ john.1,john⟩

end Aquinas.PreparationRemissionAndTheDurationOfJohnsMinistry
