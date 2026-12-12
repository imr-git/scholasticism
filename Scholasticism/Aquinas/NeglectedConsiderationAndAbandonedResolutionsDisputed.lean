import Scholasticism.Aquinas.PrivationAndTheKindsOfImprudenceDisputed

namespace Aquinas.NeglectedConsiderationAndAbandonedResolutionsDisputed

/-- II-II.53.4, arg. 1. The objector joins Matthew 10 to the Psalm’s affirmation of the divine law’s integrity and takes the instruction about speech without anxiety as a precept of nonconsideration. -/
theorem an_unrestricted_reading_of_matthews_instruction_would_treat_omitting_consideration_as_divinely_prescribed
    {A : Type}
    (prescribed fault : A → Prop)
    (omission : A)
    (matthewReading : prescribed omission)
    (psalm : ∀ a, prescribed a → ¬ fault a) :
    ¬ fault omission := psalm omission matthewReading

/-- II-II.53.4, arg. 2. The objection makes an omitted consideration in hasty counsel sufficient to classify it under inconsideration in the special sense. -/
theorem the_objection_assimilates_haste_to_inconsideration_because_inquiry_involves_attending_to_particulars
    {A : Type}
    (rash omitsConsideration inconsiderate : A → Prop)
    (inquiry : ∀ a, rash a → omitsConsideration a)
    (classification : ∀ a, omitsConsideration a → inconsiderate a) :
    ∀ a, rash a → inconsiderate a := fun a h => classification a (inquiry a h)

/-- II-II.53.4, arg. 3. The objection uses the wider range of the term consideration to resist identifying a special practical fault by that word. -/
theorem the_presence_of_consideration_in_speculative_thought_refutes_an_exclusively_practical_reading_of_the_word
    {A : Type}
    (considers speculative practical : A → Prop)
    (act : A)
    (theoreticalCase : considers act ∧ speculative act)
    (distinction : ∀ a, speculative a → ¬ practical a) :
    ¬ (∀ a, considers a → practical a) := fun h => distinction act theoreticalCase.2 (h act theoreticalCase.1)

/-- II-II.53.4, s. c.. The contrary construes Proverbs 4 as requiring attention in practical judgment and so places deliberate neglect in opposition to that instruction. -/
theorem the_proverbial_direction_to_look_before_stepping_supplies_a_practical_reading_of_attention
    {A : Type}
    (requiresAttention disregardsRequired opposedToPrecept : A → Prop)
    (judgmentCase : A)
    (proverb : requiresAttention judgmentCase)
    (omission : disregardsRequired judgmentCase)
    (opposition : ∀ a, requiresAttention a → disregardsRequired a → opposedToPrecept a) :
    opposedToPrecept judgmentCase := opposition judgmentCase proverb omission

/-- II-II.53.4, ad 1. The reply limits the instruction to disciples surprised or unable to prepare. A distinct case with available opportunity is still governed by the duty of consideration. -/
theorem reassurance_when_there_is_no_opportunity_to_prepare_does_not_release_a_person_who_has_that_opportunity
    {A : Type}
    (opportunity owesConsideration : A → Prop)
    (surprising ordinary : A)
    (circumstances : ¬ opportunity surprising ∧ opportunity ordinary)
    (duty : ∀ a, opportunity a → owesConsideration a) :
    owesConsideration ordinary ∧ surprising ≠ ordinary := ⟨duty ordinary circumstances.2, fun h => circumstances.1 (h ▸ circumstances.2)⟩

/-- II-II.53.4, ad 2. Aquinas orders the consideration in counsel toward judgment, where its work is completed. The prior result shows that inquiry alone does not prevent the defect. -/
theorem the_judgment_can_be_defective_through_inattention_even_when_the_search_for_options_has_occurred
    {A : Type}
    (inquiryOccurred attendsToFact wellGrounded : A → Prop)
    (act : A)
    (counsel : inquiryOccurred act)
    (neglect : ¬ attendsToFact act)
    (assessment : ∀ a, wellGrounded a → attendsToFact a) :
    inquiryOccurred act ∧ ¬ wellGrounded act := Aquinas.PrudenceAndImprudence.disregarding_a_required_fact_can_spoil_judgment_even_after_inquiry inquiryOccurred attendsToFact wellGrounded act counsel neglect assessment

/-- II-II.53.4, ad 3. The reply restricts the subject here to particular human actions without denying the broader use of the intellectual operation. -/
theorem a_general_term_for_consideration_can_be_restricted_to_its_practical_matter_without_claiming_every_exercise_is_practical
    {A : Type}
    (considers practical specifiedCase : A → Prop)
    (act : A)
    (specified : specifiedCase act)
    (restriction : ∀ a, specifiedCase a → considers a ∧ practical a) :
    ∃ a, considers a ∧ practical a := ⟨act, restriction act specified⟩

/-- II-II.53.5, arg. 1. The objector stresses the endurance of difficulty and infers exclusion of a failure in prudential direction. -/
theorem the_objection_from_difficulty_assigns_failure_to_persist_to_fortitude_and_assumes_exclusive_classification
    {A : Type}
    (failsToPersist opposesFortitude opposesPrudence : A → Prop)
    (act : A)
    (abandonment : failsToPersist act)
    (endurance : ∀ a, failsToPersist a → opposesFortitude a)
    (exclusive : ∀ a, opposesFortitude a → ¬ opposesPrudence a) :
    ¬ opposesPrudence act := exclusive act (endurance act abandonment)

/-- II-II.53.5, arg. 2. James 3 associates jealousy and contention with inconstancy. The objection takes that association as ruling out its relation to imprudence. -/
theorem the_objection_from_james_confuses_an_appetitive_source_of_inconstancy_with_its_whole_formal_classification
    {A : Type}
    (originatesInJealousy underImprudence : A → Prop)
    (lapse : A)
    (jamesReading : originatesInJealousy lapse)
    (exclusivity : ∀ a, originatesInJealousy a → ¬ underImprudence a) :
    ¬ underImprudence lapse := exclusivity lapse jamesReading

/-- II-II.53.5, arg. 3. The objector assigns failure under pleasure and sorrow respectively to incontinence and softness and supposes that either description excludes a rational failure. -/
theorem the_objection_from_pleasure_or_sorrow_treats_the_kind_of_pressure_as_deciding_whether_reason_is_involved
    {A : Type}
    (givesWayToPleasure givesWayToSorrow rationalFailure : A → Prop)
    (act : A)
    (pressure : givesWayToPleasure act ∨ givesWayToSorrow act)
    (pleasureRule : ∀ a, givesWayToPleasure a → ¬ rationalFailure a)
    (sorrowRule : ∀ a, givesWayToSorrow a → ¬ rationalFailure a) :
    ¬ rationalFailure act := pressure.elim (pleasureRule act) (sorrowRule act)

/-- II-II.53.5, s. c.. The contrary attributes preference for the greater good to prudence and describes inconstancy as withdrawal from that better resolution. -/
theorem turning_from_a_judged_greater_good_for_a_lesser_one_fails_the_prudential_order_of_preference
    {G : Type}
    (better prefers : G → G → Prop)
    (greater lesser : G)
    (ordersRightly : Prop)
    (ranking : better greater lesser)
    (reversal : ¬ prefers greater lesser)
    (condition : ordersRightly → ∀ x y, better x y → prefers x y) :
    ¬ ordersRightly := fun h => reversal (condition h greater lesser ranking)

/-- II-II.53.5, ad 1. Aquinas gives a common role to persistence in the good and a particular role to fortitude under unusually strong pressure. -/
theorem the_special_importance_of_endurance_in_fortitude_can_coexist_with_its_wider_role_across_moral_virtues
    {H : Type}
    (moral requiresPersistence greatestPressure : H → Prop)
    (fortitude : H)
    (virtue : moral fortitude)
    (participation : ∀ h, moral h → requiresPersistence h)
    (specialOffice : greatestPressure fortitude) :
    requiresPersistence fortitude ∧ greatestPressure fortitude := ⟨participation fortitude virtue, specialOffice⟩

/-- II-II.53.5, ad 2. The reply assigns the passions named in James to the appetitive beginning, preserving the distinction from the completed practical failure. -/
theorem envy_or_anger_can_begin_a_withdrawal_in_appetite_while_reason_completes_the_abandonment_of_a_resolution
    {A : Type}
    (passionOrigin rationalAbandonment inconstant : A → Prop)
    (episode : A)
    (sequence : passionOrigin episode ∧ rationalAbandonment episode)
    (completion : ∀ a, rationalAbandonment a → inconstant a) :
    passionOrigin episode ∧ inconstant episode := ⟨sequence.1, completion episode sequence.2⟩

/-- II-II.53.5, ad 3. Aquinas distinguishes continence under desire and perseverance under sorrow as two forms of remaining firm in reason despite disordered pressure. -/
theorem an_agent_can_retain_a_resolution_under_pleasure_or_sorrow_despite_contrary_appetitive_pressure
    {P : Type}
    (movedByDesire movedBySorrow holdsJudgment : P → Prop)
    (continent persevering : P)
    (continence : movedByDesire continent ∧ holdsJudgment continent)
    (perseverance : movedBySorrow persevering ∧ holdsJudgment persevering) :
    (∃ p, movedByDesire p ∧ holdsJudgment p) ∧ (∃ p, movedBySorrow p ∧ holdsJudgment p) := ⟨⟨continent, continence⟩, ⟨persevering, perseverance⟩⟩

/-- II-II.53.6, arg. 1. The objector uses a previously acknowledged source in envy to exclude a distinct source in lust. -/
theorem the_argument_from_envy_excludes_a_second_source_of_inconstancy_only_under_uniqueness_of_source
    {V : Type}
    (sourceOfInconstancy : V → Prop)
    (envy lust : V)
    (previous : sourceOfInconstancy envy)
    (unique : ∀ x y, sourceOfInconstancy x → sourceOfInconstancy y → x = y)
    (difference : envy ≠ lust) :
    ¬ sourceOfInconstancy lust := fun h => difference (unique envy lust previous h)

/-- II-II.53.6, arg. 2. The objector interprets double-mindedness in James through the duplicity named by Gregory in his account of greed. -/
theorem the_argument_from_james_and_gregory_involves_a_causal_chain_from_greed_through_duplicity_to_inconstancy
    {V : Type}
    (contributes : V → V → Prop)
    (greed duplicity inconstancy : V)
    (gregory : contributes greed duplicity)
    (james : contributes duplicity inconstancy) :
    ∃ v, contributes greed v ∧ contributes v inconstancy := ⟨duplicity, gregory, james⟩

/-- II-II.53.6, arg. 3. The objector ranks spiritual vices closer to reason than bodily vices and infers a comparative causal claim under that premise. -/
theorem the_objection_assumes_greater_proximity_to_reason_entails_greater_capacity_to_disrupt_it
    {V : Type}
    (closerToReason greaterDisruption : V → V → Prop)
    (spiritual bodily : V)
    (proximity : closerToReason spiritual bodily)
    (transfer : ∀ x y, closerToReason x y → greaterDisruption x y) :
    greaterDisruption spiritual bodily := transfer spiritual bodily proximity

/-- II-II.53.6, s. c.. The contrary appeals to Gregory’s genealogy of the faults. The formalization records that the causal attribution in his list is to a practical defect. -/
theorem gregorys_classification_attributes_faults_of_prudential_direction_to_lust_as_a_source
    {V : Type}
    (namedByGregory prudentialDefect : V → Prop)
    (inconstancy : V)
    (authority : namedByGregory inconstancy)
    (subjectOfList : prudentialDefect inconstancy) :
    ∃ v, namedByGregory v ∧ prudentialDefect v := ⟨inconstancy, authority, subjectOfList⟩

/-- II-II.53.6, ad 1. The reply contrasts incomplete hearing of reason in the example of anger with total distraction in the example of desire, as Aquinas reads Aristotle. -/
theorem partial_attention_to_a_judgment_and_complete_inattention_can_distinguish_two_causal_routes
    {A : Type}
    (attendsAtAll causesLapse : A → Prop)
    (anger desire : A)
    (angerCase : attendsAtAll anger ∧ causesLapse anger)
    (desireCase : ¬ attendsAtAll desire ∧ causesLapse desire) :
    causesLapse anger ∧ causesLapse desire ∧ anger ≠ desire := ⟨angerCase.2, desireCase.2, fun h => desireCase.1 (h ▸ angerCase.1)⟩

/-- II-II.53.6, ad 2. Aquinas disambiguates the expression in James by allowing unstable motion between objects. It need not mean the deception invoked by the objection. -/
theorem double_mindedness_in_the_sense_of_fickleness_can_be_present_without_the_intention_to_deceive
    {P : Type}
    (unstable intendsDeceit doubleMinded : P → Prop)
    (person : P)
    (changing : unstable person)
    (absence : ¬ intendsDeceit person)
    (jamesReading : ∀ p, unstable p → doubleMinded p) :
    doubleMinded person ∧ ¬ intendsDeceit person := ⟨jamesReading person changing, absence⟩

/-- II-II.53.6, ad 3. The reply’s claim concerns distance from the exercise of reason. The earlier attention theorem gives the inference from absorption through loss of attention to a blocked comparison. -/
theorem an_absorbing_attraction_can_impair_deliberation_by_removing_attention_needed_for_practical_comparison
    {A : Type}
    (absorbed availableAttention deliberate : A → Prop)
    (episode : A)
    (pleasure : absorbed episode)
    (capture : ∀ a, absorbed a → ¬ availableAttention a)
    (comparison : ∀ a, deliberate a → availableAttention a) :
    ¬ deliberate episode := Aquinas.PrudenceAndImprudence.capture_by_sensible_pleasure_can_impede_practical_judgment absorbed availableAttention deliberate episode pleasure capture comparison

end Aquinas.NeglectedConsiderationAndAbandonedResolutionsDisputed
