import Scholasticism.Aquinas.PersonalIdentityLivingFormAndInstrumentalPower

namespace Aquinas.TheBurialAsWitnessSignAndInterval

/-- III.51.1, arg. 1. Psalm 87 calls Christ free among the dead. The objector interprets enclosure by a tomb as a negation of this freedom, which would exclude burial if every enclosure sufficed for loss of freedom. -/
theorem a_free_person_could_not_be_enclosed_if_enclosure_always_negated_freedom
    {P : Type}
    (christ : P)
    (free enclosed : P → Prop)
    (psalm : free christ)
    (rule : ∀ p, enclosed p → ¬ free p) :
    ¬ enclosed christ := fun h => rule _ h psalm

/-- III.51.1, ad 1. The reply appeals to resurrection from the tomb. An actual emergence provides an instance of ability to leave, even though the person had been enclosed. That suffices to answer the proposed conflict with freedom. -/
theorem having_been_enclosed_is_compatible_with_the_freedom_to_emerge_again
    {P : Type}
    (christ : P)
    (enclosed emerges canLeave : P → Prop)
    (burial : enclosed christ)
    (rising : emerges christ)
    (ability : ∀ p, emerges p → canLeave p) :
    (enclosed christ ∧ canLeave christ) ∧ ¬ (∀ p, enclosed p → ¬ canLeave p) := by
  have free := ability _ rising
  exact ⟨⟨burial,free⟩,fun all => all _ burial free⟩

/-- III.51.1, arg. 2. The objection treats usefulness for salvation as necessary and alleges its absence. Application of the proposed criterion yields the conclusion conditional on this negative minor premise. -/
theorem the_objectors_fittingness_test_requires_a_salvific_significance_for_the_burial
    {E : Type}
    (burial : E)
    (fitting beneficial : E → Prop)
    (minor : ¬ beneficial burial)
    (criterion : ∀ e, fitting e → beneficial e) :
    ¬ fitting burial := fun h => minor (criterion _ h)

/-- III.51.1, ad 2. The reply takes the exposition of Isaiah 53:9 to identify the people given to the Father as the nations formerly without piety. Within the gloss both the death and the burial belong to the account of their acquisition. The designation of beneficiaries is an exegetical premise. -/
theorem a_death_and_its_burial_can_both_figure_in_the_glosss_account_of_the_reception_of_the_nations
    {P E : Type}
    (nations : P)
    (death burial : E)
    (contributesTo : E → P → Prop)
    (gloss : contributesTo death nations ∧ contributesTo burial nations)
    (events : death ≠ burial) :
    ∃ a b, a ≠ b ∧ contributesTo a nations ∧ contributesTo b nations := ⟨death,burial,events,gloss.1,gloss.2⟩

/-- III.51.1, arg. 3. The third objection accepts that burial of the united body is said of God. It judges this predicate unbecoming of the one above the heavens. The conclusion therefore depends on its further judgment of unfitness. -/
theorem the_objection_to_predicating_burial_of_god_requires_an_inference_from_personal_attribution_to_unfitness
    {E : Type}
    (burial : E)
    (attributedToGod permitted : E → Prop)
    (union : attributedToGod burial)
    (judgment : ∀ e, attributedToGod e → ¬ permitted e) :
    ¬ permitted burial := judgment _ union

/-- III.51.1, ad 3. The two Ephesian sermons are adduced for mercy and for the divine nature’s immunity from injury. If the act has a saving end and so discloses mercy while the divine nature suffers no injury, personal attribution cannot by itself entail such injury. -/
theorem a_saving_event_predicated_of_the_person_can_express_mercy_without_an_injury_to_the_divine_nature
    {E : Type}
    (burial : E)
    (saves showsMercy injuresDeity attributed : E → Prop)
    (endOfAct : saves burial)
    (sermon : ∀ e, saves e → showsMercy e)
    (impassibility : ¬ injuresDeity burial)
    (person : attributed burial) :
    (showsMercy burial ∧ attributed burial) ∧ ¬ (∀ e, attributed e → injuresDeity e) := ⟨⟨sermon _ endOfAct,person⟩,fun all => impassibility (all _ person)⟩

/-- III.51.1, s. c.. Matthew 26 identifies the woman’s act as good and relates it to Christ’s burial. Thus the narrative at least supplies an approved preparation for that burial. Approval is indicated by Christ’s words in the account. -/
theorem matthew_records_an_approved_act_explicitly_referred_to_preparation_for_burial
    {E : Type}
    (anointing burial : E)
    (good : E → Prop)
    (prepares : E → E → Prop)
    (approval : good anointing)
    (purpose : prepares anointing burial) :
    ∃ e, good e ∧ prepares e burial := ⟨anointing,approval,purpose⟩

/-- III.51.1, co.. Aquinas appeals to Mark 15:44–45. Pilate’s inquiry and the centurion’s confirmation precede permission. The evidential role of burial thus also has an independent narrative premise about how the permission followed verification. -/
theorem mark_distinguishes_the_official_confirmation_of_death_from_the_later_burial
    {E : Type}
    (caseOfChrist : E)
    (granted report established : E → Prop)
    (permission : granted caseOfChrist)
    (procedure : ∀ e, granted e → report e)
    (witness : ∀ e, report e → established e) :
    report caseOfChrist ∧ established caseOfChrist := ⟨procedure _ permission,witness _ (procedure _ permission)⟩

/-- III.51.2, arg. 1. The objection compares a dishonorable death with burial by Joseph and Nicodemus. Only if the corresponding events had to share the same standing would an honorable burial conflict with the prior dishonor. -/
theorem requiring_equal_public_honor_at_death_and_burial_would_make_the_accounts_conflict
    {E : Type}
    (death burial : E)
    (honored : E → Prop)
    (dishonor : ¬ honored death)
    (matching : honored burial → honored death) :
    ¬ honored burial := fun h => dishonor (matching h)

/-- III.51.2, ad 1. Thomas assigns testimony to Christ’s patience to his endurance and the manifestation of others’ service to the honored burial. Distinct bearers of these virtues keep the descriptions consistent, even when public honor changes between the events. -/
theorem patience_in_one_agent_and_devotion_in_others_can_be_shown_in_successive_events
    {E : Type}
    (death burial : E)
    (honored witnessesPatience displaysDevotion : E → Prop)
    (passion : ¬ honored death ∧ witnessesPatience death)
    (funeral : honored burial ∧ displaysDevotion burial) :
    (witnessesPatience death ∧ displaysDevotion burial) ∧ death ≠ burial := ⟨⟨passion.2,funeral.2⟩,fun same => passion.1 (same.symm ▸ funeral.1)⟩

/-- III.51.2, arg. 2. Mark 14 and John 19 are compared. If a prior act exhausted the service that could be offered, a second costly act would be superfluous. The reply questions that assessment of custom and intention. -/
theorem an_earlier_anointing_would_make_the_later_one_superfluous_if_both_exhausted_the_same_need
    {E : Type}
    (later : E)
    (needServed excessive : E → Prop)
    (prior : needServed later)
    (assumption : ∀ e, needServed e → excessive e) :
    excessive later := assumption _ prior

/-- III.51.2, ad 2. Augustine comments on John 19 about local burial custom and in Christian Doctrine III about the user’s desire. Given a costly observance made with due charity, the cost cannot itself establish a culpable appetite. Aquinas adds a figurative reading of bitterness and fragrance. -/
theorem the_cost_of_a_customary_observance_does_not_by_itself_determine_a_disordered_intention
    {E : Type}
    (observance : E)
    (costly charitable disordered : E → Prop)
    (material : costly observance)
    (intention : charitable observance)
    (virtue : ∀ e, charitable e → ¬ disordered e) :
    (costly observance ∧ ¬ disordered observance) ∧ ¬ (∀ e, costly e → disordered e) := by
  have sound := virtue _ intention
  exact ⟨⟨material,sound⟩,fun all => sound (all _ material)⟩

/-- III.51.2, arg. 3. The objector combines the simple linen in Matthew with the costly materials in John and calls the same funeral inconsistent. The formal opposition requires one respect to bear the opposed predicates. -/
theorem a_simultaneous_claim_of_simple_and_displaying_excess_conflicts_only_if_applied_under_one_description
    {R : Type}
    (cloth aromatics : R)
    (simple ostentatious : R → Prop)
    (linen : simple cloth)
    (attribution : ostentatious aromatics)
    (excludes : ∀ r, simple r → ¬ ostentatious r) :
    cloth ≠ aromatics := fun same => excludes _ linen (same.symm ▸ attribution)

/-- III.51.2, ad 3. Thomas distinguishes an item serving bodily need from a covering serving ordinary decency. A permission for cost under the first end need not extend to every use. Jerome’s reading of the clean cloth links it with receiving Christ in a pure mind. -/
theorem different_ends_for_two_items_allow_cost_in_one_and_simplicity_in_the_other
    {E : Type}
    (spices cloth : E)
    (necessary decent costlyPermitted : E → Prop)
    (need : necessary spices)
    (fittingCover : decent cloth)
    (permission : ∀ e, necessary e → costlyPermitted e)
    (simple : ¬ costlyPermitted cloth) :
    (costlyPermitted spices ∧ decent cloth) ∧ ¬ (∀ e, decent e → costlyPermitted e) := ⟨⟨permission _ need,fittingCover⟩,fun all => simple (all _ fittingCover)⟩

/-- III.51.2, arg. 4. The objector invokes Romans 15 and lists the garden and the tomb’s ownership, newness and material. A single detail without any teaching role would challenge the universal premise applied separately to each detail. -/
theorem an_uninterpretable_narrative_detail_would_conflict_with_a_universal_claim_about_instruction
    {F : Type}
    (detail : F)
    (written instructive : F → Prop)
    (gospel : written detail)
    (alleged : ¬ instructive detail) :
    ¬ (∀ f, written f → instructive f) := fun all => alleged (all _ gospel)

/-- III.51.2, ad 4. Among several readings Thomas reports Jerome’s argument about the new tomb. If Christ was the only person laid there before the reported rising, an alternative identification with another former occupant of that tomb is excluded. This does not establish resurrection from occupancy alone. -/
theorem a_tomb_with_only_one_previous_occupant_rules_out_confusion_with_a_different_former_occupant
    {P : Type}
    (christ : P)
    (layThere : P → Prop)
    (burial : layThere christ)
    (newTomb : ∀ p, layThere p → p = christ) :
    layThere christ ∧ ¬ (∃ p, layThere p ∧ p ≠ christ) := ⟨burial,fun ⟨p,there,other⟩ => other (newTomb p there)⟩

/-- III.51.2, s. c.. The Vulgate wording used here calls the tomb glorious in Isaiah 11:10. Jerome’s commentary also reports the reading of rest and explains the term as referring to death. That interpretation is needed when one begins with rest as the literal word. -/
theorem the_explicit_reference_to_a_glorious_tomb_depends_on_the_latin_reading_of_isaiah
    {R : Type}
    (rest burial : R)
    (glorious : R → Prop)
    (isaiah : glorious rest)
    (gloss : rest = burial) :
    glorious burial := gloss ▸ isaiah

/-- III.51.3, arg. 1. Genesis 3 names return to dust. From Christ’s acceptance of death, inferring acceptance of every bodily consequence requires closure under the classification of penalties. -/
theorem shared_status_as_consequences_of_adam_would_require_both_only_if_the_whole_group_had_to_be_accepted
    {F : Type}
    (death dust : F)
    (adamConsequence accepted : F → Prop)
    (genesis : adamConsequence death ∧ adamConsequence dust)
    (passion : accepted death)
    (closure : ∀ a b, adamConsequence a → adamConsequence b → accepted a → accepted b) :
    accepted dust := closure _ _ genesis.1 genesis.2 passion

/-- III.51.3, ad 1. Aquinas maintains innocence and voluntary acceptance of death. With the further argument that bodily dissolution would obscure the intended sign, it is excluded despite its shared classification among consequences of human mortality. -/
theorem voluntary_acceptance_of_one_consequence_supplies_no_obligation_to_undergo_every_other_consequence
    {F : Type}
    (death dissolution : F)
    (accepted obscuresSign : F → Prop)
    (willing : accepted death)
    (appearance : obscuresSign dissolution)
    (intention : ∀ f, obscuresSign f → ¬ accepted f) :
    (accepted death ∧ ¬ accepted dissolution) ∧ death ≠ dissolution := by
  have exclude := intention _ appearance
  exact ⟨⟨willing,exclude⟩,fun same => exclude (same ▸ willing)⟩

/-- III.51.3, arg. 2. The objector invokes the common nature of Christ’s body and other human bodies and a premodern account of ordinary change after death. The inference needs the absence of any exceptional preservation. -/
theorem an_invariable_rule_from_human_nature_to_actual_decay_would_give_the_objectors_conclusion
    {B : Type}
    (body : B)
    (human dead decays : B → Prop)
    (common : human body)
    (death : dead body)
    (uniform : ∀ b, human b → dead b → decays b) :
    decays body := uniform _ common death

/-- III.51.3, ad 2. Thomas distinguishes the possibility corresponding to passible nature from actual preservation. A body genuinely dead and capable of decay can supply the article’s earlier counterexample to the proposed necessity of decay after death. -/
theorem a_natural_capacity_for_decay_can_remain_where_actual_decay_is_prevented
    {B : Type}
    (body : B)
    (dead liable decays : B → Prop)
    (death : dead body)
    (natural : liable body)
    (preservation : ¬ decays body) :
    (liable body ∧ ¬ decays body) ∧ ¬ (∀ b, dead b → decays b) := ⟨⟨natural,preservation⟩,Aquinas.Tertia.real_death_does_not_entail_the_putrefaction_that_normally_follows B body dead decays death preservation⟩

/-- III.51.3, arg. 3. The objection extends the exemplar of rising from the tomb to a demand that Christ undergo the prior conditions of every person to be raised, including dissolution. That conclusion depends on this demanding likeness rule. -/
theorem requiring_the_exemplar_to_share_every_prior_condition_would_require_decay_for_hope_after_decay
    {C : Type}
    (ashes : C)
    (recipientsHave exemplarHad hopedFor : C → Prop)
    (caseOfOthers : recipientsHave ashes)
    (hope : hopedFor ashes)
    (exhaustive : ∀ c, recipientsHave c → hopedFor c → exemplarHad c) :
    exemplarHad ashes := exhaustive _ caseOfOthers hope

/-- III.51.3, ad 3. The reply presupposes divine power extending to every pertinent condition. From that universal premise it infers capacity to raise both a buried body and one reduced to dust. The single example illustrates this inference without establishing unlimited power as a conclusion. -/
theorem the_exemplars_prior_bodily_state_need_not_bound_the_scope_of_the_agents_power
    {C : Type}
    (tomb ashes : C)
    (canRaise actualExample : C → Prop)
    (power : ∀ c, canRaise c)
    (exemplar : actualExample tomb)
    (other : ¬ actualExample ashes) :
    (actualExample tomb ∧ canRaise tomb ∧ canRaise ashes) ∧ ¬ (∀ c, canRaise c → actualExample c) := ⟨⟨exemplar,power _,power _⟩,fun all => other (all _ (power _))⟩

/-- III.51.3, s. c.. Psalm 15:10 is read with John Damascene III.28. III.50.5 distinguished separation from dissolution. The negation of the second sense can be true of the body that underwent the first. Nothing in the negative alone denies the fact of death. -/
theorem the_psalms_denial_of_corruption_is_compatible_with_death_on_damascenes_second_sense
    {B : Type}
    (body : B)
    (separated dissolved : B → Prop)
    (death : separated body)
    (psalm : ¬ dissolved body) :
    (separated body ∧ ¬ dissolved body) ∧ ¬ (∀ b, separated b ↔ dissolved b) := Aquinas.PersonalIdentityLivingFormAndInstrumentalPower.separation_of_soul_and_body_and_resolution_into_elements_are_distinct_claims_about_corruption body separated dissolved death psalm

/-- III.51.4, arg. 1. Matthew 12 invokes Jonah. If each of the three named days were a complete day within the interval, the elapsed whole-day count would differ from one. The reply addresses the assumed equivalence between named dates and full periods. -/
theorem three_named_days_and_nights_appear_to_conflict_with_one_full_day_and_two_nights_if_each_name_counts_a_whole
    (fullDays : Nat)
    (literalReading : fullDays = 3) :
    fullDays ≠ 1 := by omega

/-- III.51.4, ad 1. Augustine’s scriptural idiom counts a part for a whole. Given Friday evening, the full Sabbath, and Sunday dawn, the three calendar dates include two partial dates. Their number does not give three complete days. -/
theorem three_calendar_days_can_be_inclusive_of_two_part_days_and_one_complete_day
    (partialDates fullDates : Nat)
    (fridaySunday : partialDates = 2)
    (sabbath : fullDates = 1) :
    partialDates + fullDates = 3 ∧ fullDates < partialDates + fullDates := by omega

/-- III.51.4, arg. 2. The objection reads Gregory’s midnight by strict division into two equal parts. Taking both halves to have positive duration, occurrence at their boundary would precede the completion of the night. -/
theorem a_rising_exactly_halfway_through_the_second_night_would_leave_a_positive_remainder
    (half elapsed total : Nat)
    (positive : 0 < half)
    (boundary : elapsed = half)
    (duration : total = half + half) :
    elapsed < total := by omega

/-- III.51.4, ad 2. John 20 speaks of darkness remaining. Aquinas understands the phrase attributed to Gregory as within the night and takes the onset of light as already belonging to day. Two descriptions of dawn do not date it to equal halves of the night. -/
theorem dawn_can_belong_to_night_in_one_description_and_day_in_another_without_locating_it_at_the_exact_midpoint
    {T : Type}
    (dawn : T)
    (dark light midpoint : T → Prop)
    (john : dark dawn)
    (appearance : light dawn)
    (laterThanMiddle : ¬ midpoint dawn) :
    (dark dawn ∧ light dawn) ∧ ¬ (∀ t, dark t → midpoint t) := ⟨⟨john,appearance⟩,fun all => laterThanMiddle (all _ john)⟩

/-- III.51.4, arg. 3. The objection assumes that the victory of light should be represented by its numerical predominance. On that premise, two nights compared to one day would not signify the predicted victory. -/
theorem assigning_victory_to_the_larger_count_would_make_two_nights_appear_to_outweigh_one_day
    (days nights : Nat)
    (signifiesVictory : Prop)
    (dayCount : days = 1)
    (nightCount : nights = 2)
    (rule : signifiesVictory → nights < days) :
    ¬ signifiesVictory := by
  intro claim
  have impossible := rule claim
  omega

/-- III.51.4, ad 3. The logic of the reply follows Augustine’s single and double in III.50.6. One cause can answer both spiritual and bodily death. Identifying those two deaths with the two nights gives a sense in which the day overcomes both without winning a numerical majority. -/
theorem one_saving_death_with_two_distinct_effects_gives_the_symbolic_ratio_between_light_and_darkness
    {E : Type}
    (death spiritual bodily : E)
    (overcomes : E → E → Prop)
    (signifiedByNight : E → Prop)
    (inner : overcomes death spiritual)
    (outer : overcomes death bodily)
    (kinds : spiritual ≠ bodily)
    (nightA : signifiedByNight spiritual)
    (nightB : signifiedByNight bodily) :
    (∃ a b, a ≠ b ∧ overcomes death a ∧ overcomes death b) ∧ signifiedByNight spiritual ∧ signifiedByNight bodily := by
  have effects := Aquinas.PersonalIdentityLivingFormAndInstrumentalPower.augustines_one_death_and_two_deaths_distinguish_the_number_of_causes_from_the_number_of_effects death spiritual bodily overcomes inner outer kinds
  exact ⟨effects.1,nightA,nightB⟩

/-- III.51.4, s. c.. Augustine On the Trinity IV uses thirty-six as six squared. With the twelve-hour units taken in his computation, two nights and one day total thirty-six hours. This reconstructs the stated convention rather than fixing a minute of the resurrection. -/
theorem the_augustinian_thirty_six_hour_convention_comprises_two_nights_and_one_daylight_period
    (night daylight : Nat)
    (nightLength : night = 12)
    (dayLength : daylight = 12) :
    night + daylight + night = 36 ∧ night + daylight + night < 72 := by omega

end Aquinas.TheBurialAsWitnessSignAndInterval
