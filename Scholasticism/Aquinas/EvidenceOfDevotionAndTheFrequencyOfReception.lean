import Scholasticism.Aquinas.ResponsibilityForAnAntecedentAndTheTimeOfAMeal

namespace Aquinas.EvidenceOfDevotionAndTheFrequencyOfReception

/-- III.80.9, arg. 1. The objection takes preceding self-examination as something every prospective recipient must be able to perform now. The reply distinguishes a prior manifestation of devotion. -/
theorem treating_pauls_self_examination_as_a_present_condition_of_every_recipient_excludes_the_currently_unresponsive
    {P : Type}
    (person : P)
    (canExamine eligible : P → Prop)
    (incapacity : ¬ canExamine person)
    (reading : ∀ p, eligible p → canExamine p) :
    ¬ eligible person := fun h => incapacity (reading _ h)

/-- III.80.9, ad 1. Some have sufficient understanding for present devotion. Others manifested devotion earlier. The absence of one form of evidence does not exclude the other. -/
theorem testimony_to_prior_devotion_can_satisfy_a_disjunctive_evidence_condition_where_no_current_act_can_be_observed
    {P : Type}
    (person : P)
    (present prior shown : P → Prop)
    (silence : ¬ present person)
    (testimony : prior person)
    (standard : ∀ p, shown p ↔ present p ∨ prior p) :
    shown person ∧ ¬ (∀ p, shown p → present p) := by
  have yes := (standard _).mpr (Or.inr testimony)
  exact ⟨yes,fun h => silence (h _ yes)⟩

/-- III.80.9, arg. 2. The objection invokes Dionysius’s restriction on observation and moves from one class to everyone in a larger class. -/
theorem an_exclusion_assigned_to_one_group_in_the_hierarchy_would_extend_to_all_people_without_current_use_of_reason_only_under_a_generalization
    {P : Type}
    (person : P)
    (unable included permitted : P → Prop)
    (status : unable person)
    (transfer : ∀ p, unable p → included p)
    (prohibition : ∀ p, included p → ¬ permitted p) :
    ¬ permitted person := prohibition _ (transfer _ status)

/-- III.80.9, ad 2. Aquinas limits the passage in Dionysius to the unbaptized, then cites Cassian’s report of the elders’ practice toward the baptized. The baptismal qualification has logical force. -/
theorem an_exclusion_of_unbaptized_candidates_does_not_cover_a_baptized_person_merely_by_a_shared_affliction
    {P : Type}
    (candidate baptizedPerson : P)
    (afflicted baptized included : P → Prop)
    (common : afflicted candidate ∧ afflicted baptizedPerson)
    (christian : baptized baptizedPerson)
    (scope : ∀ p, included p → ¬ baptized p) :
    (afflicted baptizedPerson ∧ ¬ included baptizedPerson) ∧ ¬ (∀ p, afflicted p → included p) := by
  have no : ¬ included baptizedPerson := fun h => scope _ h christian
  exact ⟨⟨common.2,no⟩,fun h => no (h _ common.2)⟩

/-- III.80.9, arg. 3. The objector argues from an innocent group denied reception to groups considered less innocent. The reply distinguishes capacity for devotion from comparative innocence. -/
theorem an_inference_from_infants_to_other_recipients_uses_innocence_as_a_complete_standard_of_admission
    {P : Type}
    (infant other : P)
    (atLeastAsInnocent : P → P → Prop)
    (eligible : P → Prop)
    (relative : atLeastAsInnocent infant other)
    (precedent : ¬ eligible infant)
    (transfer : ∀ p q, atLeastAsInnocent p q → eligible q → eligible p) :
    ¬ eligible other := fun h => precedent (transfer _ _ relative h)

/-- III.80.9, ad 3. Aquinas contrasts Greek practice with his interpretation of Dionysius on adult baptism. The teaching ascribed to Augustine writing to Boniface is the Fulgentius argument already worked out in III.73.3. -/
theorem the_baptized_childs_spiritual_participation_supplies_the_needed_scope_of_johns_condition_of_life
    {P : Type}
    (child : P)
    (baptized member inUnity orally participates benefit : P → Prop)
    (washing : baptized child)
    (membership : ∀ p, baptized p → member p)
    (abides : inUnity child)
    (beforeMeal : ¬ orally child)
    (fellowship : ∀ p, member p → inUnity p → participates p)
    (signified : ∀ p, participates p → benefit p) :
    (member child ∧ participates child ∧ benefit child ∧ ¬ orally child) ∧ ¬ (∀ p, benefit p → orally p) := Aquinas.TheNecessaryUnityAndTheChildBeforeTheFirstCommunion.a_baptized_member_who_dies_in_unity_before_eating_can_partake_in_the_eucharistic_benefit child baptized member inUnity orally participates benefit washing membership abides beforeMeal fellowship signified

/-- III.80.9, s. c.. The appeal to Orange gives a general norm. The question whether the particular recipient can receive this gift still needs the ensuing distinctions. -/
theorem the_council_of_oranges_rule_for_gifts_of_piety_applies_once_the_sacrament_is_classified_under_that_description
    {G : Type}
    (eucharist : G)
    (ofPiety toBeConferred : G → Prop)
    (classification : ofPiety eucharist)
    (norm : ∀ g, ofPiety g → toBeConferred g) :
    toBeConferred eucharist := norm _ classification

/-- III.80.9, co.. The Carthage example supplies witnesses who heard the person before the illness intervened. Aquinas also requires the possibility of receiving appropriately. The proof does not treat current silence as a refusal. -/
theorem witnesses_to_a_previous_request_can_ground_a_positive_judgment_when_a_dying_person_has_lost_the_ability_to_speak
    {P : Type}
    (person : P)
    (former currentlyAble danger canReceive admitted : P → Prop)
    (witnesses : former person)
    (silence : ¬ currentlyAble person)
    (emergency : danger person)
    (possible : canReceive person)
    (norm : ∀ p, former p → danger p → canReceive p → admitted p) :
    admitted person ∧ ¬ (∀ p, admitted p → currentlyAble p) := by
  have witness := Aquinas.Tertia.prior_devotion_can_be_evidence_when_a_dying_recipient_cannot_currently_respond P person former currentlyAble danger canReceive admitted witnesses silence emergency possible norm
  exact ⟨witness.1,fun h => witness.2 (h _ witness.1)⟩

/-- III.80.10, arg. 1. First Peter supplies the uniqueness of the death represented. The objection transfers the unrepeatability of baptism to all rites sharing that referent. -/
theorem the_once_for_all_passion_determines_one_reception_of_each_sign_only_if_all_its_sacramental_signs_share_the_same_frequency
    {R : Type}
    (baptism eucharist : R)
    (represents onceOnly : R → Prop)
    (washing : represents baptism ∧ onceOnly baptism)
    (meal : represents eucharist)
    (parity : ∀ r s, represents r → represents s → onceOnly r → onceOnly s) :
    onceOnly eucharist := parity _ _ washing.1 meal washing.2

/-- III.80.10, ad 1. Aquinas appeals to the unrepeatable character and regeneration in baptism and to Christ’s enduring efficacy as food. The distinction of rites already follows from their modes. -/
theorem sharing_christ_as_the_source_does_not_identify_regeneration_with_a_repeatable_mode_of_nourishment
    {R S M : Type}
    (baptism eucharist : R)
    (christ : S)
    (source : R → S)
    (mode : R → M)
    (washing : source baptism = christ)
    (meal : source eucharist = christ)
    (acquisition : mode baptism ≠ mode eucharist) :
    source baptism = source eucharist ∧ baptism ≠ eucharist := Aquinas.TheNamesTheSupperAndTheThreeRespectsOfPrefiguration.regeneration_and_nourishment_can_share_christ_as_source_while_differing_in_the_mode_of_reception baptism eucharist christ source mode washing meal acquisition

/-- III.80.10, arg. 2. The lamb and yearly commemoration bear on the Passion. Whether one eats the sacramental food only yearly turns on the respect in which the comparison applies. -/
theorem the_schedule_of_the_paschal_lamb_becomes_a_limit_for_every_reception_only_on_an_unqualified_transfer_of_the_figures_frequency
    {F : Type}
    (lamb meal : F)
    (figures : F → F → Prop)
    (annualOnly : F → Prop)
    (oldSchedule : annualOnly lamb)
    (typeRelation : figures lamb meal)
    (transfer : ∀ f x, figures f x → annualOnly f → annualOnly x) :
    annualOnly meal := transfer _ _ typeRelation oldSchedule

/-- III.80.10, ad 2. The calendar of the lamb signifies the Passion, while provision of manna bears on the meal’s nutritive use. The common object of their typology does not give them a common frequency. -/
theorem the_annual_lamb_and_the_daily_manna_can_figure_one_sacrament_under_different_respects
    {F R : Type}
    (lamb manna : F)
    (meal : R)
    (figures : F → R → Prop)
    (daily : F → Prop)
    (common : figures lamb meal ∧ figures manna meal)
    (calendar : ¬ daily lamb ∧ daily manna) :
    ¬ (∀ a b r, figures a r → figures b r → daily a → daily b) := fun h => calendar.1 (h _ _ _ common.2 common.1 calendar.2)

/-- III.80.10, arg. 3. The centurion and Peter express humility. A rule excluding daily reception would require every reverent disposition to be expressed by abstention. -/
theorem humble_withdrawal_becomes_an_argument_against_every_daily_reception_only_if_reverence_always_takes_that_form
    {P : Type}
    (person : P)
    (reverent abstains receivesDaily : P → Prop)
    (honor : reverent person)
    (exclusivity : ∀ p, reverent p → abstains p)
    (contrastRule : ∀ p, abstains p → ¬ receivesDaily p) :
    ¬ receivesDaily person := contrastRule _ (exclusivity _ honor)

/-- III.80.10, ad 3. Aquinas uses Augustine’s comparison. Zacchaeus welcomed Christ while the centurion disclaimed worthiness to receive him at home. A common honoring disposition is compatible with distinct outward responses. -/
theorem zacchaeus_and_the_centurion_supply_different_expressions_of_a_shared_reverence
    {P : Type}
    (zacchaeus centurion : P)
    (honors welcomes : P → Prop)
    (piety : honors zacchaeus ∧ honors centurion)
    (responses : welcomes zacchaeus ∧ ¬ welcomes centurion) :
    (∃ p, honors p ∧ welcomes p) ∧ (∃ p, honors p ∧ ¬ welcomes p) ∧ ¬ (∀ p, honors p → welcomes p) := ⟨⟨zacchaeus,piety.1,responses.1⟩,⟨centurion,piety.2,responses.2⟩,fun h => responses.2 (h _ piety.2)⟩

/-- III.80.10, arg. 4. The objection uses the absence of customary repeated communion on a day as a reductio of an unlimited increase in praise with frequency. -/
theorem approving_a_daily_practice_would_approve_greater_frequencies_only_given_the_objects_assumption_of_monotone_praiseworthiness
    {F : Type}
    (daily repeated : F)
    (moreFrequent : F → F → Prop)
    (laudable : F → Prop)
    (increase : moreFrequent repeated daily)
    (custom : ¬ laudable repeated)
    (monotonicity : ∀ a b, moreFrequent a b → laudable b → laudable a) :
    ¬ laudable daily := fun h => custom (monotonicity _ _ increase h)

/-- III.80.10, ad 4. The prayer for daily bread supplies the day as an index. Aquinas interprets its unit within the day as representing the unity of the Passion. -/
theorem a_daily_rule_can_repeat_across_days_while_permitting_only_one_of_two_distinct_occasions_within_a_day
    {E D : Type}
    (first second : E)
    (day : E → D)
    (receives : E → Prop)
    (sameDay : day first = day second)
    (distinct : first ≠ second)
    (firstUse : receives first)
    (rule : ∀ x y, receives x → receives y → day x = day y → x = y) :
    ¬ receives second := fun h => distinct (rule _ _ firstUse h sameDay)

/-- III.80.10, arg. 5. The Lateran rule cited sets a minimum and states an exception under counsel. The objection requires the wider principle that practices exceeding the minimum lack commendation. -/
theorem a_yearly_precept_yields_a_prohibition_of_daily_reception_only_if_the_public_minimum_sets_an_upper_bound_on_praise
    {F : Type}
    (annual daily : F)
    (minimum above : F → Prop)
    (laudable : F → Prop)
    (statute : minimum annual)
    (exceeds : above daily)
    (restrictive : ∀ a b, minimum a → above b → ¬ laudable b) :
    ¬ laudable daily := restrictive _ _ statute exceeds

/-- III.80.10, ad 5. Aquinas recounts differing historical statutes and distinguishes the Lateran minimum from a weekly counsel. The set of three named feasts includes Easter and demands more than Easter alone. -/
theorem a_minimum_observed_on_the_three_feasts_entails_the_easter_minimum_but_the_converse_needs_further_occasions
    {D : Type}
    (easter pentecost christmas : D)
    (observes : D → Prop)
    (easterAlone : observes easter)
    (omitted : ¬ observes pentecost) :
    ((observes easter ∧ observes pentecost ∧ observes christmas) → observes easter) ∧ ¬ (observes easter → observes easter ∧ observes pentecost ∧ observes christmas) := ⟨fun h => h.1,fun h => omitted (h easterAlone).2.1⟩

/-- III.80.10, s. c.. The authority cited as Augustine joins an exhortation and a stated purpose. The determination examines the qualification about how a person lives. -/
theorem daily_bread_supports_frequent_reception_under_the_condition_that_the_expected_benefit_applies_today
    {D : Type}
    (day : D)
    (profitable fitting : D → Prop)
    (fruit : profitable day)
    (counsel : ∀ d, profitable d → fitting d) :
    fitting day := counsel _ fruit

/-- III.80.10, co.. Aquinas juxtaposes Ambrose on constantly needing a remedy, the counsel to live worthily, and Gennadius’s refusal to praise or blame daily reception without qualification. -/
theorem the_objective_availability_of_a_daily_remedy_is_compatible_with_one_day_lacking_the_recipients_required_disposition
    {D : Type}
    (today : D)
    (available remedial disposed shouldReceive : D → Prop)
    (gift : available today)
    (benefit : ∀ d, available d → remedial d)
    (obstacle : ¬ disposed today)
    (condition : ∀ d, shouldReceive d → disposed d) :
    remedial today ∧ ¬ (∀ d, remedial d → shouldReceive d) := by
  have scope := Aquinas.Tertia.the_daily_value_of_the_food_and_the_daily_readiness_of_the_recipient_are_distinct D today available remedial disposed shouldReceive gift benefit obstacle condition
  exact ⟨scope.1,fun h => scope.2 (h _ scope.1)⟩

end Aquinas.EvidenceOfDevotionAndTheFrequencyOfReception
