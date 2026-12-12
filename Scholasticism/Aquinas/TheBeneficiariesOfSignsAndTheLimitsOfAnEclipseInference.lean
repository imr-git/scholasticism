import Scholasticism.Aquinas.CanaTheWorksOfOthersAndTheGroundOfInference

namespace Aquinas.TheBeneficiariesOfSignsAndTheLimitsOfAnEclipseInference

/-- III.44.1, arg. 1. The objection cites Augustine on good spirits governing fallen spirits. It infers from the apparent absence of such works concerning the higher to their unsuitability concerning the lower under a rank-based rule. -/
theorem greater_dignity_of_angels_requires_an_identical_visible_work_only_if_the_sign_is_distributed_by_rank
    {P : Type}
    (angel demon : P)
    (fitsSameWork : P → Prop)
    (higher : P → P → Prop)
    (rank : higher angel demon)
    (absent : ¬ fitsSameWork angel)
    (rule : ∀ p q, higher p q → fitsSameWork q → fitsSameWork p) :
    ¬ fitsSameWork demon := fun h => absent (rule _ _ rank h)

/-- III.44.1, ad 1. Colossians 1 supplies the end of association with the angels, whereas release from hostile spiritual powers is another end. The appearances at the Nativity, Resurrection and Ascension can signify fellowship without a work of expulsion being assigned to those same angels. -/
theorem reconciliation_with_good_angels_and_release_from_hostile_spirits_call_for_different_signs
    {E : Type}
    (appearance release : E)
    (signifiesFellowship removesDominion : E → Prop)
    (angels : signifiesFellowship appearance ∧ ¬ removesDominion appearance)
    (liberation : removesDominion release) :
    (signifiesFellowship appearance ∧ removesDominion release) ∧ appearance ≠ release := ⟨⟨angels.1,liberation⟩,fun eq => angels.2 (eq ▸ liberation)⟩

/-- III.44.1, arg. 2. First Corinthians 2:8 rules out the rulers’ foreknowledge in the relevant respect. For it to forbid every sign involving a demon, seeing the effect must entail knowing what Christ’s death would accomplish. -/
theorem a_sign_would_frustrate_the_passion_only_if_recognition_of_the_power_revealed_the_hidden_result_of_the_passion
    {E : Type}
    (liberation : E)
    (effectShown knowsOutcome : E → Prop)
    (ignorance : ¬ knowsOutcome liberation)
    (completeDisclosure : ∀ e, effectShown e → knowsOutcome e) :
    ¬ effectShown liberation := fun h => ignorance (completeDisclosure _ h)

/-- III.44.1, ad 2. Aquinas returns to Augustine, City of God IX.21, and the hunger discussed at III.41.1. Recognizing the promised Christ and suspecting divine filiation do not establish certain knowledge of the mystery of the cross. The proof adds the separate limitation about that outcome. -/
theorem conjecture_about_sonship_from_temporal_works_does_not_amount_to_foreknowledge_of_the_effect_of_the_passion
    {P : Type}
    (christ : P)
    (showsPower showsWeakness suspected certainlyKnown outcomeForeseen : P → Prop)
    (signs : showsPower christ ∧ showsWeakness christ)
    (evidence : ∀ p, showsPower p → suspected p)
    (unresolved : ∀ p, showsWeakness p → ¬ certainlyKnown p)
    (hidden : ¬ outcomeForeseen christ) :
    (suspected christ ∧ ¬ certainlyKnown christ) ∧ ¬ (∀ p, suspected p → outcomeForeseen p) := by
  have distinct := Aquinas.ExternalSuggestionAndFaithFromHearing.conjecture_from_temporal_works_can_coexist_with_uncertainty_about_the_identity_of_the_hungry_man christ showsPower showsWeakness suspected certainlyKnown signs evidence unresolved
  exact ⟨distinct.1,fun all => hidden (all christ distinct.1.1)⟩

/-- III.44.1, arg. 3. The objection invokes the public glorification of God and Christ’s refusal to let demons speak. The premise linking the two supposes that the sign must receive its proper expression of praise from the spirit it concerns. -/
theorem excluding_a_spirit_as_an_authorized_witness_excludes_the_sign_only_if_its_subject_must_also_be_its_beneficiary
    {P : Type}
    (demon : P)
    (appropriateRecipient authorizedPraise : P → Prop)
    (silence : ¬ authorizedPraise demon)
    (requirement : ∀ p, appropriateRecipient p → authorizedPraise p) :
    ¬ appropriateRecipient demon := fun h => silence (requirement _ h)

/-- III.44.1, ad 3. Aquinas distinguishes the human beneficiaries who may give thanks from spirits forbidden to act as teachers. In the citation ascribed to Athanasius the mixing of true and false explains why occasional truth is no guarantee of a trustworthy source. -/
theorem the_truth_of_a_particular_utterance_does_not_make_its_source_an_authorized_teacher
    {P C : Type}
    (speaker : P)
    (trueClaim falseClaim : C)
    (utters : P → C → Prop)
    (trueContent trusted : C → Prop)
    (mixed : utters speaker trueClaim ∧ utters speaker falseClaim)
    (content : trueContent trueClaim ∧ ¬ trueContent falseClaim)
    (warrant : ∀ c, trusted c → trueContent c) :
    (∃ c, utters speaker c ∧ trueContent c) ∧ ¬ (∀ c, utters speaker c → trusted c) := ⟨⟨trueClaim,mixed.1,content.1⟩,fun uniform => content.2 (warrant _ (uniform _ mixed.2))⟩

/-- III.44.1, arg. 4. The objection cites immediate bodily distress in Mark 9 and the loss of property in Matthew 8. Either would defeat the fittingness of a work only under a rule that its intended human benefit excludes every such intermediate loss. -/
theorem a_cure_accompanied_by_a_temporary_loss_is_excluded_only_if_benefit_requires_the_absence_of_all_loss
    {E : Type}
    (event : E)
    (temporaryLoss fitting : E → Prop)
    (gospel : temporaryLoss event)
    (noLoss : ∀ e, fitting e → ¬ temporaryLoss e) :
    ¬ fitting event := fun h => noLoss _ h gospel

/-- III.44.1, ad 4. Aquinas distinguishes what was permitted in the course of the event from the restoration he takes as its end. Mark reports that the person looked dead and was then raised. The proof uses the two stages and does not infer death from the observers’ impression. -/
theorem a_temporary_affliction_in_the_reported_cure_does_not_entail_the_failure_of_its_later_restoration
    {T : Type}
    (during later : T)
    (seemsDead restored : T → Prop)
    (observers : seemsDead during ∧ ¬ restored during)
    (outcome : restored later) :
    (seemsDead during ∧ restored later) ∧ during ≠ later := ⟨⟨observers.1,outcome⟩,fun eq => observers.2 (eq ▸ outcome)⟩

/-- III.44.1, s. c.. Zechariah 13:2 speaks of removal of the unclean spirit from the land. Within Aquinas’s interpretation the prophecy supplies a description of the wider work to which a particular liberation can point. -/
theorem the_promise_in_zechariah_supplies_a_scriptural_description_of_the_removal_taken_as_the_end_of_the_sign
    {E : Type}
    (promisedWork : E)
    (removal promised : E → Prop)
    (zechariah : removal promisedWork ∧ promised promisedWork) :
    ∃ e, removal e ∧ promised e := ⟨promisedWork,zechariah⟩

/-- III.44.2, arg. 1. The objection joins Dionysius’s account of providence with the source’s Aristotelian premise about celestial bodies. Its conclusion treats the proposed change of motion as corruption of their nature. -/
theorem the_aristotelian_premise_of_inalterability_excludes_a_heavenly_sign_if_every_change_of_course_is_corruption
    {E : Type}
    (sign : E)
    (changeCourse corrupts fitting : E → Prop)
    (heavens : changeCourse sign)
    (identification : ∀ e, changeCourse e → corrupts e)
    (providence : ∀ e, fitting e → ¬ corrupts e) :
    ¬ fitting sign := fun fit => providence _ fit (identification _ heavens)

/-- III.44.2, ad 1. Augustine, Against Faustus XXVI, and the gloss on Romans 11 distinguish the usual causal order from the creature’s dependence on its creator. The selected deduction distinguishes variation in course from destruction of the thing changed. -/
theorem a_change_in_the_course_of_a_created_thing_does_not_amount_to_annihilating_its_nature_if_its_created_dependence_is_preserved
    {E : Type}
    (event : E)
    (changesCourse retainsNature corrupts : E → Prop)
    (change : changesCourse event)
    (dependence : retainsNature event)
    (corruption : ∀ e, corrupts e → ¬ retainsNature e) :
    (changesCourse event ∧ ¬ corrupts event) ∧ ¬ (∀ e, changesCourse e → corrupts e) := by
  have preserved : ¬ corrupts event := fun h => corruption _ h dependence
  exact ⟨⟨change,preserved⟩,fun all => preserved (all _ change)⟩

/-- III.44.2, arg. 2. The objection invokes the lights as measures of time in Genesis 1 and the lack of a reported calendrical disruption. Its negative conclusion needs a completeness assumption for observation and preservation of the report. -/
theorem absence_of_an_astronomical_report_disproves_an_event_only_if_detection_and_reporting_were_guaranteed
    {E : Type}
    (darkness : E)
    (motionDisturbed observed reported : E → Prop)
    (silence : ¬ reported darkness)
    (visible : ∀ e, motionDisturbed e → observed e)
    (record : ∀ e, observed e → reported e) :
    ¬ motionDisturbed darkness := fun changed => silence (record _ (visible _ changed))

/-- III.44.2, ad 2. Aquinas distinguishes the Gospel’s report of darkness from explanatory hypotheses. An ordinary solar eclipse requires conjunction, whereas the assumed paschal date places the moon at opposition. This excludes an ordinary eclipse under those premises. It supplies neither a physical cause of the darkness nor independent historical testimony for it. -/
theorem an_obscuration_at_lunar_opposition_cannot_be_an_ordinary_solar_eclipse
    {E : Type}
    (passion : E)
    (darkness opposition conjunction ordinarySolarEclipse : E → Prop)
    (gospel : darkness passion)
    (feast : opposition passion)
    (geometry : ∀ e, ordinarySolarEclipse e → conjunction e)
    (phases : ∀ e, opposition e → ¬ conjunction e) :
    (darkness passion ∧ ¬ ordinarySolarEclipse passion) ∧ ¬ (∀ e, darkness e → ordinarySolarEclipse e) := by
  have different : ¬ ordinarySolarEclipse passion := fun eclipse => phases _ feast (geometry _ eclipse)
  exact ⟨⟨gospel,different⟩,fun all => different (all _ gospel)⟩

/-- III.44.2, arg. 3. The objector reasons that signs are more appropriate while teaching than at death and cites a refusal during the ministry. A restriction on the earlier demand would have to apply without change to the later occasion. -/
theorem a_refusal_during_teaching_would_exclude_a_sign_at_death_only_with_an_order_of_fittingness_carrying_the_refusal_over
    {T : Type}
    (ministry passion : T)
    (granted : T → Prop)
    (refusal : ¬ granted ministry)
    (comparison : granted passion → granted ministry) :
    ¬ granted passion := fun later => refusal (comparison later)

/-- III.44.2, ad 3. Aquinas connects the signs of weakness at birth and death with the different circumstances of divine manifestation. The earlier reading of Matthew’s refusal in III.43.1 allows the denial of one request together with a sign given on another occasion. -/
theorem a_sign_at_the_passion_can_serve_a_distinct_manifestation_from_the_heavenly_sign_previously_demanded
    {S : Type}
    (demanded passion : S)
    (granted manifestsInWeakness : S → Prop)
    (refusal : ¬ granted demanded)
    (happening : granted passion)
    (manifestation : manifestsInWeakness passion) :
    (demanded ≠ passion ∧ (∃ s, granted s)) ∧ manifestsInWeakness passion := ⟨(Aquinas.MiraclesAsSignsAndTheScopeOfCreatedPower.refusing_the_requested_heavenly_sign_is_compatible_with_granting_a_different_sign demanded passion granted refusal happening).1,manifestation⟩

/-- III.44.2, s. c.. The received Latin of Luke 23:44–45 reports darkness until the ninth hour and the darkening of the sun. The proposition extracts the narrated interval. It does not assume an astronomical cause. -/
theorem lukes_duration_and_report_of_darkness_do_not_determine_the_physical_explanation
    {E : Type}
    (event : E)
    (dark : E → Prop)
    (endsAtHour : E → Nat)
    (luke : dark event ∧ endsAtHour event = 9) :
    ∃ e, dark e ∧ endsAtHour e = 9 := ⟨event,luke⟩

end Aquinas.TheBeneficiariesOfSignsAndTheLimitsOfAnEclipseInference
