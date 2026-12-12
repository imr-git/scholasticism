import Scholasticism.Aquinas.SupplementAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 34.1. Mediate communication of a divine gift. -/
theorem receiving_a_good_and_helping_others_receive_it_are_distinct_perfections
    (E : Type)
    (minister faithful : E)
    (gifted : E → Prop)
    (mediates : E → E → Prop)
    (participatesInGiving : E → Prop)
    (own : gifted minister)
    (ministry : mediates minister faithful)
    (imitation : ∀ x y, mediates x y → participatesInGiving x)
    : gifted minister ∧ participatesInGiving minister := ⟨own, imitation minister faithful ministry⟩

/-- ST Suppl. 34.2. The Master’s definition of order. -/
theorem lombards_definition_combines_an_external_sign_and_an_internal_power
    (E : Type)
    (order : E)
    (sealMark visibleSign confersPower inwardEffect : E → Prop)
    (mark : sealMark order)
    (signRule : ∀ x, sealMark x → visibleSign x)
    (power : confersPower order)
    (efficacy : ∀ x, confersPower x → inwardEffect x)
    : visibleSign order ∧ inwardEffect order := ⟨signRule order mark, efficacy order power⟩

/-- ST Suppl. 34.3. Order as a sacrament. -/
theorem ordination_exemplifies_consecration_through_a_visible_sign
    (E : Type)
    (ordination : E)
    (visiblySignified consecrates sacrament : E → Prop)
    (visible : visiblySignified ordination)
    (settingApart : consecrates ordination)
    (definition : ∀ r, visiblySignified r → consecrates r → sacrament r)
    : sacrament ordination := definition ordination visible settingApart

/-- ST Suppl. 34.4. The ordination formula as a command. -/
theorem an_imperative_naming_the_act_can_signify_transmission_of_a_power
    (E : Type)
    (formula : E)
    (commandsAct namesExercise signifiesTransfer expressesPower : E → Prop)
    (imperative : commandsAct formula)
    (operation : namesExercise formula)
    (transfer : ∀ f, commandsAct f → signifiesTransfer f)
    (identification : ∀ f, namesExercise f → signifiesTransfer f → expressesPower f)
    : expressesPower formula := identification formula operation (transfer formula imperative)

/-- ST Suppl. 34.5. An object used to specify the office. -/
theorem the_instrument_suited_to_an_act_can_specify_a_transmitted_office
    (E F : Type)
    (object : E)
    (ministry : F)
    (suitsExercise determinesPower : E → F → Prop)
    (powerFromMinister : F → Prop)
    (fit : suitsExercise object ministry)
    (specification : ∀ x p, suitsExercise x p → determinesPower x p)
    (source : powerFromMinister ministry)
    : determinesPower object ministry ∧ powerFromMinister ministry := ⟨specification object ministry fit, source⟩

/-- ST Suppl. 35.1. Grace and the worthy exercise of ministry. -/
theorem a_gift_for_worthy_ministry_calls_for_grace_as_its_condition
    (E : Type)
    (ordinand : E)
    (appointedForWorthyAction receivesAid receivesGrace : E → Prop)
    (office : appointedForWorthyAction ordinand)
    (divineWork : ∀ x, appointedForWorthyAction x → receivesAid x)
    (graceNeeded : ∀ x, receivesAid x → receivesGrace x)
    : receivesGrace ordinand := graceNeeded ordinand (divineWork ordinand office)

/-- ST Suppl. 35.2. Which orders imprint character in the favored account. -/
theorem a_permanent_distinguishing_office_is_marked_by_character
    (E : Type)
    (lowerOrder : E)
    (setsApart permanent character : E → Prop)
    (charge : setsApart lowerOrder)
    (persistence : permanent lowerOrder)
    (mark : ∀ x, setsApart x → permanent x → character x)
    : character lowerOrder := mark lowerOrder charge persistence

/-- ST Suppl. 35.3. Baptismal character as a prerequisite. -/
theorem reception_of_order_presupposes_baptismal_capacity
    (E : Type)
    (candidate : E)
    (receivesOrder sacramentallyReceptive baptismalCharacter : E → Prop)
    (receipt : receivesOrder candidate)
    (condition : ∀ x, receivesOrder x → sacramentallyReceptive x)
    (baptism : ∀ x, sacramentallyReceptive x → baptismalCharacter x)
    : baptismalCharacter candidate := baptism candidate (condition candidate receipt)

/-- ST Suppl. 35.4. Baptism and confirmation as distinct prerequisites. -/
theorem confirmation_may_be_fitting_without_being_necessary_for_validity
    (E : Type)
    (ordinand : E)
    (baptized confirmed receivesOrder : E → Prop)
    (reception : receivesOrder ordinand)
    (baptism : ∀ x, receivesOrder x → baptized x)
    (incompletePreparation : ¬ confirmed ordinand)
    : baptized ordinand ∧ ¬ (∀ x, receivesOrder x → confirmed x) := ⟨baptism ordinand reception, fun h => incompletePreparation (h ordinand reception)⟩

/-- ST Suppl. 35.5. A higher order received before a lower. -/
theorem a_higher_order_can_contain_the_power_of_an_omitted_lower_office
    (E : Type)
    (ordinand : E)
    (receivedHigher formallyReceivedLower holdsLowerPower : E → Prop)
    (higher : receivedHigher ordinand)
    (skipped : ¬ formallyReceivedLower ordinand)
    (inclusion : ∀ x, receivedHigher x → holdsLowerPower x)
    : holdsLowerPower ordinand ∧ ¬ formallyReceivedLower ordinand := ⟨inclusion ordinand higher, skipped⟩

/-- ST Suppl. 36.1. Exemplarity and the candidate’s condition. -/
theorem a_leader_in_divine_matters_cannot_worthily_seek_office_in_known_grave_fault
    (E : Type)
    (candidate : E)
    (consciousFault fitToGuide seeksWorthily : E → Prop)
    (guilt : consciousFault candidate)
    (exemplar : ∀ x, consciousFault x → ¬ fitToGuide x)
    (appointment : ∀ x, seeksWorthily x → fitToGuide x)
    : ¬ seeksWorthily candidate := fun h => exemplar candidate guilt (appointment candidate h)

/-- ST Suppl. 36.2. Knowledge proportionate to assigned acts. -/
theorem the_required_knowledge_tracks_the_scope_of_the_office
    (E F : Type)
    (teacher : E)
    (morals : F)
    (hasCharge : E → F → Prop)
    (prepared : E → Prop)
    (understands : E → F → Prop)
    (pastoral : hasCharge teacher morals)
    (qualifiedPerson : prepared teacher)
    (direction : ∀ x f, prepared x → hasCharge x f → understands x f)
    : understands teacher morals := direction teacher morals qualifiedPerson pastoral

/-- ST Suppl. 36.3. Grace and the minister’s grade. -/
theorem the_ministers_rank_is_not_fixed_by_the_degree_of_personal_grace
    (E F : Type)
    (first second : E)
    (office grace : E → F)
    (charge : E → F)
    (fromCharge : F → F)
    (sameCommission : charge first = charge second)
    (giftsDiffer : grace first ≠ grace second)
    (measure : ∀ x, office x = fromCharge (charge x))
    : office first = office second ∧ grace first ≠ grace second := ⟨(measure first).trans ((congrArg fromCharge sameCommission).trans (measure second).symm), giftsDiffer⟩

/-- ST Suppl. 36.4. The measure owed by the promoting minister. -/
theorem a_steward_who_assigns_an_office_beyond_fitness_fails_the_trust
    (E F : Type)
    (steward : E)
    (candidate : F)
    (promotes : E → F → Prop)
    (fit : F → Prop)
    (faithful : E → Prop)
    (appointment : promotes steward candidate)
    (unfit : ¬ fit candidate)
    (stewardship : ∀ s c, faithful s → promotes s c → fit c)
    : ¬ faithful steward := fun h => unfit (stewardship steward candidate h appointment)

/-- ST Suppl. 36.5. Doing a just thing unjustly. -/
theorem a_good_office_can_be_exercised_unworthily
    (E : Type)
    (action : E)
    (belongsToOffice gravelyDisordered performedWorthily : E → Prop)
    (charge : belongsToOffice action)
    (fault : gravelyDisordered action)
    (integrity : ∀ x, performedWorthily x → ¬ gravelyDisordered x)
    : belongsToOffice action ∧ ¬ performedWorthily action := ⟨charge, fun h => integrity action h fault⟩

/-- ST Suppl. 37.1. The plurality of ecclesiastical orders. -/
theorem dividing_a_common_task_allows_several_people_to_share_its_service
    (E F : Type)
    (first second : E)
    (aTask bTask : F)
    (serves : E → F → Prop)
    (contributes : E → Prop)
    (assignment : serves first aTask ∧ serves second bTask)
    (commonWork : ∀ x t, serves x t → contributes x)
    : contributes first ∧ contributes second := ⟨commonWork first aTask assignment.1, commonWork second bTask assignment.2⟩

/-- ST Suppl. 37.2. The source’s classification of seven orders. -/
theorem distinct_needs_of_the_people_ground_distinct_preparatory_offices
    (E F : Type)
    (learner obstructed : E)
    (instruction liberation : F)
    (need : E → F)
    (servesBy : F → F)
    (reading exorcism : F)
    (first : need learner = instruction)
    (second : need obstructed = liberation)
    (reader : servesBy instruction = reading)
    (ministry : servesBy liberation = exorcism)
    : servesBy (need learner) = reading ∧ servesBy (need obstructed) = exorcism := by simpa only [first, second] using And.intro reader ministry

/-- ST Suppl. 37.3. Two senses of sacred order. -/
theorem consecrated_ministry_and_handling_consecrated_things_are_distinct_tests
    (E : Type)
    (minorOrder : E)
    (holyInItself handlesConsecrated sacredStrictly : E → Prop)
    (general : holyInItself minorOrder)
    (material : ¬ handlesConsecrated minorOrder)
    (strict : ∀ x, sacredStrictly x → handlesConsecrated x)
    : holyInItself minorOrder ∧ ¬ sacredStrictly minorOrder := ⟨general, fun h => material (strict minorOrder h)⟩

/-- ST Suppl. 37.4. Principal acts and subsidiary duties. -/
theorem orders_can_differ_by_the_proximity_of_their_principal_acts
    (E F : Type)
    (first second : E)
    (chiefAct : E → F)
    (closer : F → F → Prop)
    (higher : E → E → Prop)
    (proximity : closer (chiefAct first) (chiefAct second))
    (rank : ∀ x y, closer (chiefAct x) (chiefAct y) → higher x y)
    : higher first second := rank first second proximity

/-- ST Suppl. 37.5. The historical rite of delivery of instruments. -/
theorem the_instrument_of_the_principal_act_identifies_the_conferred_power
    (E F : Type)
    (chalice : E)
    (consecrating : F)
    (suitedTo handedFor : E → F → Prop)
    (specifies : E → F → Prop)
    (use : suitedTo chalice consecrating)
    (delivery : handedFor chalice consecrating)
    (sign : ∀ x p, suitedTo x p → handedFor x p → specifies x p)
    : specifies chalice consecrating := sign chalice consecrating use delivery

/-- ST Suppl. 38.1. The consecrating minister. -/
theorem a_power_governing_common_ministry_can_distribute_particular_offices
    (E F : Type)
    (bishop : E)
    (charge : F)
    (coordinatesWhole : E → Prop)
    (partOfCommonWork : F → Prop)
    (canAppoint : E → F → Prop)
    (office : coordinatesWhole bishop)
    (ministry : partOfCommonWork charge)
    (government : ∀ x f, coordinatesWhole x → partOfCommonWork f → canAppoint x f)
    : canAppoint bishop charge := government bishop charge office ministry

/-- ST Suppl. 38.2. Orders and a minister separated from ecclesial unity. -/
theorem valid_reception_and_fruit_can_be_separated_by_an_obstacle
    (E : Type)
    (caseMatter : E)
    (validSacrament illicitKnowingReception obstacle receivesGrace : E → Prop)
    (rite : validSacrament caseMatter)
    (participation : illicitKnowingReception caseMatter)
    (impediment : ∀ x, illicitKnowingReception x → obstacle x)
    (fruit : ∀ x, receivesGrace x → ¬ obstacle x)
    : validSacrament caseMatter ∧ ¬ receivesGrace caseMatter := ⟨rite, fun h => fruit caseMatter h (impediment caseMatter participation)⟩

end Aquinas.Supplement
