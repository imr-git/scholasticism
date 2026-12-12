import Scholasticism.Aquinas.TertiaBaptismalRite
import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments

namespace Aquinas.Tertia

/-- ST III.68.1. Baptism and the obligation to seek it. -/
theorem the_need_for_incorporation_and_the_institution_of_baptism_ground_an_obligation
    (E : Type)
    (person : E)
    (needsUnionWithChrist baptismAppointedFor owesBaptism : E → Prop)
    (salvation : needsUnionWithChrist person)
    (sacrament : baptismAppointedFor person)
    (duty : ∀ x, needsUnionWithChrist x → baptismAppointedFor x → owesBaptism x)
    : owesBaptism person := duty person salvation sacrament

/-- ST III.68.2. Absence in fact and absence in desire. -/
theorem want_of_the_rite_is_compatible_with_a_desire_that_unites_to_christ
    (E : Type)
    (catechumen : E)
    (hasWashing desiresInCharity unitedMentally : E → Prop)
    (absence : ¬ hasWashing catechumen)
    (desire : desiresInCharity catechumen)
    (inwardUnion : ∀ x, desiresInCharity x → unitedMentally x)
    : unitedMentally catechumen ∧ ¬ hasWashing catechumen := ⟨inwardUnion catechumen desire, absence⟩

/-- ST III.68.3. Different grounds for prompt and deferred baptism. -/
theorem a_reason_to_wait_for_instruction_depends_on_the_capacity_to_gain_it
    (E : Type)
    (infant : E)
    (delayForInstruction gainsInstructionByWaiting : E → Prop)
    (capacity : ¬ gainsInstructionByWaiting infant)
    (rationale : ∀ x, delayForInstruction x → gainsInstructionByWaiting x)
    : ¬ delayForInstruction infant := fun h => capacity (rationale infant h)

/-- ST III.68.4. Two meanings of sinner. -/
theorem past_fault_and_a_present_resolution_to_persist_affect_reception_differently
    (E : Type)
    (penitent persistent : E)
    (pastFault renouncesFault firmInFault admitted : E → Prop)
    (change : pastFault penitent ∧ renouncesFault penitent)
    (attachment : firmInFault persistent)
    (remedy : ∀ x, pastFault x → renouncesFault x → admitted x)
    (obstacle : ∀ x, firmInFault x → ¬ admitted x)
    : admitted penitent ∧ ¬ admitted persistent := ⟨remedy penitent change.1 change.2, obstacle persistent attachment⟩

/-- ST III.68.5. Satisfaction before baptism. -/
theorem sufficient_satisfaction_through_christ_excludes_an_additional_penalty_as_a_price_of_baptism
    (E : Type)
    (candidate : E)
    (participatesInSatisfaction debtDischarged owesFurtherSatisfaction : E → Prop)
    (incorporation : participatesInSatisfaction candidate)
    (passion : ∀ x, participatesInSatisfaction x → debtDischarged x)
    (debt : ∀ x, debtDischarged x → ¬ owesFurtherSatisfaction x)
    : ¬ owesFurtherSatisfaction candidate := debt candidate (passion candidate incorporation)

/-- ST III.68.6. Confession before baptism. -/
theorem interior_acknowledgment_and_external_sacramental_confession_are_distinct_requirements
    (E : Type)
    (candidate : E)
    (interiorRepentance externalConfession requiredBefore : E → Prop)
    (interior : interiorRepentance candidate)
    (absence : ¬ externalConfession candidate)
    (preparation : ∀ x, interiorRepentance x → requiredBefore x)
    : requiredBefore candidate ∧ ¬ externalConfession candidate := ⟨preparation candidate interior, absence⟩

/-- ST III.68.7. Intention in an adult recipient. -/
theorem voluntary_entry_by_an_adult_requires_intending_the_new_life
    (E : Type)
    (adult : E)
    (voluntaryRegeneration intendsNewLife expresslyRefuses : E → Prop)
    (refusal : expresslyRefuses adult)
    (negation : ∀ x, expresslyRefuses x → ¬ intendsNewLife x)
    (institution : ∀ x, voluntaryRegeneration x → intendsNewLife x)
    : ¬ voluntaryRegeneration adult := fun h => negation adult refusal (institution adult h)

/-- ST III.68.8. Faith and the two effects. -/
theorem baptismal_character_and_grace_have_different_recipient_conditions
    (E : Type)
    (candidate : E)
    (receivesCharacter rightFaith receivesGrace : E → Prop)
    (character : receivesCharacter candidate)
    (belief : ¬ rightFaith candidate)
    (grace : ∀ x, receivesGrace x → rightFaith x)
    : receivesCharacter candidate ∧ ¬ receivesGrace candidate := ⟨character, fun h => belief (grace candidate h)⟩

/-- ST III.68.9. Infant baptism and the faith of the Church. -/
theorem membership_in_christ_can_be_attributed_to_an_infant_without_a_personal_act_of_faith
    (E : Type)
    (infant : E)
    (baptizedInChurchFaith personallyProfesses memberOfChrist : E → Prop)
    (church : baptizedInChurchFaith infant)
    (infancy : ¬ personallyProfesses infant)
    (incorporation : ∀ x, baptizedInChurchFaith x → memberOfChrist x)
    : memberOfChrist infant ∧ ¬ personallyProfesses infant := ⟨incorporation infant church, infancy⟩

/-- ST III.68.10. Children of unbelieving parents. -/
theorem a_childs_capacity_for_personal_consent_changes_the_authority_at_issue
    (E : Type)
    (young mature : E)
    (canChoose parentalOpposition ownConsent : E → Prop)
    (earlier : ¬ canChoose young ∧ parentalOpposition young)
    (later : canChoose mature ∧ ownConsent mature)
    : (∃ x, ¬ canChoose x ∧ parentalOpposition x) ∧ (∃ x, canChoose x ∧ ownConsent x) := ⟨⟨young, earlier⟩, ⟨mature, later⟩⟩

/-- ST III.68.11. The bodily recipient of the washing. -/
theorem the_washing_of_one_body_does_not_automatically_count_as_washing_another
    (E : Type)
    (mother child : E)
    (washed : E → Prop)
    (maternalWashing : washed mother)
    (noContact : ¬ washed child)
    : ¬ (∀ x y, washed x → washed y) := fun h => noContact (h mother child maternalWashing)

/-- ST III.68.12. Capacity at different times. -/
theorem a_previously_expressed_will_can_be_relevant_during_later_incapacity
    (E : Type)
    (person : E)
    (priorIntention presentlyAble evidenceOfConsent : E → Prop)
    (request : priorIntention person)
    (incapacity : ¬ presentlyAble person)
    (continuity : ∀ x, priorIntention x → evidenceOfConsent x)
    : evidenceOfConsent person ∧ ¬ presentlyAble person := ⟨continuity person request, incapacity⟩

/-- ST III.69.1. The extent of remission. -/
theorem regeneration_removes_faults_belonging_to_the_life_left_behind
    (E F : Type)
    (baptized : E)
    (priorFault : F)
    (formerFault remitted : E → F → Prop)
    (regenerates : E → Prop)
    (birth : regenerates baptized)
    (former : formerFault baptized priorFault)
    (transition : ∀ x f, regenerates x → formerFault x f → remitted x f)
    : remitted baptized priorFault := transition baptized priorFault birth former

/-- ST III.69.2. Remission of penal liability. -/
theorem participation_in_full_satisfaction_leaves_no_unpaid_penal_debt_from_prior_faults
    (owed credited : Nat)
    (participation : credited = owed)
    : owed - credited = 0 := by
  rw [participation, Nat.sub_self]

/-- ST III.69.3. Present passibility and future bodily glory. -/
theorem a_future_bodily_effect_can_remain_pending_after_present_spiritual_regeneration
    (E : Type)
    (recipient : E)
    (regenerated nowPassible futureBodilyGlory : E → Prop)
    (grace : regenerated recipient)
    (present : nowPassible recipient)
    (promise : ∀ x, regenerated x → futureBodilyGlory x)
    : nowPassible recipient ∧ futureBodilyGlory recipient := ⟨present, promise recipient grace⟩

/-- ST III.69.4. The positive gifts of baptism. -/
theorem membership_in_the_head_communicates_grace_and_virtues
    (E : Type)
    (recipient : E)
    (memberOfChrist receivesGrace receivesVirtues : E → Prop)
    (union : memberOfChrist recipient)
    (influx : ∀ x, memberOfChrist x → receivesGrace x ∧ receivesVirtues x)
    : receivesGrace recipient ∧ receivesVirtues recipient := influx recipient union

/-- ST III.69.5. Illumination and fruitfulness. -/
theorem participation_in_the_head_has_an_intellectual_and_an_operative_fruit
    (E : Type)
    (member : E)
    (joinedToHead illumined disposedToWork : E → Prop)
    (union : joinedToHead member)
    (nourishment : ∀ x, joinedToHead x → illumined x ∧ disposedToWork x)
    : illumined member ∧ disposedToWork member := nourishment member union

/-- ST III.69.6. Habits in children. -/
theorem having_an_infused_habit_need_not_imply_a_present_exercise
    (E : Type)
    (infant : E)
    (hasVirtuousHabit presentlyExercises : E → Prop)
    (gift : hasVirtuousHabit infant)
    (incapacity : ¬ presentlyExercises infant)
    : ¬ (∀ x, hasVirtuousHabit x → presentlyExercises x) := fun h => incapacity (h infant gift)

/-- ST III.69.7. Opening the gate. -/
theorem removing_both_fault_and_penal_debt_removes_the_specified_obstacle_to_entry
    (E : Type)
    (candidate : E)
    (fault debt obstructed : E → Prop)
    (remitted : ¬ fault candidate)
    (satisfied : ¬ debt candidate)
    (barrier : ∀ x, obstructed x → fault x ∨ debt x)
    : ¬ obstructed candidate := fun h => (barrier candidate h).elim remitted satisfied

/-- ST III.69.8. Proper and incidental effects. -/
theorem equality_of_the_principal_effect_does_not_imply_equality_of_every_accompanying_gift
    (E F : Type)
    (first second : E)
    (properEffect additionalGift : E → F)
    (shared : properEffect first = properEffect second)
    (variation : additionalGift first ≠ additionalGift second)
    : ¬ (∀ x y, properEffect x = properEffect y → additionalGift x = additionalGift y) := fun h => variation (h first second shared)

/-- ST III.69.9. Insincerity as an obstacle. -/
theorem a_will_opposed_to_the_effect_blocks_justification_in_the_recipient
    (E : Type)
    (person : E)
    (opposesEffect embracesEffect justifiedByBaptism : E → Prop)
    (opposition : opposesEffect person)
    (contradiction : ∀ x, opposesEffect x → ¬ embracesEffect x)
    (willingness : ∀ x, justifiedByBaptism x → embracesEffect x)
    : ¬ justifiedByBaptism person := fun h => contradiction person opposition (willingness person h)

/-- ST III.69.10. The revival of the sacramental effect. -/
theorem a_persistent_character_allows_the_effect_to_follow_when_an_obstacle_ceases
    (E : Type)
    (subject : E)
    (retainsCharacter obstacle receivesEffect : E → Prop)
    (mark : retainsCharacter subject)
    (repentance : ¬ obstacle subject)
    (orderedCause : ∀ x, retainsCharacter x → ¬ obstacle x → receivesEffect x)
    : receivesEffect subject := orderedCause subject mark repentance

/-- ST III.70.1. Circumcision as a figure of baptism. -/
theorem a_prospective_sign_of_faith_and_a_later_sacrament_can_have_one_object
    (E : Type)
    (circumcision baptism christ : E)
    (anticipates confesses : E → E → Prop)
    (figure : anticipates circumcision christ)
    (fulfillment : confesses baptism christ)
    : ∃ x, anticipates circumcision x ∧ confesses baptism x := ⟨christ, figure, fulfillment⟩

/-- ST III.70.2. Institution in Abraham. -/
theorem a_sign_of_faith_can_be_assigned_to_the_patron_of_the_promised_line
    (E : Type)
    (abraham : E)
    (exemplarOfFaith receivesPromise fittingRecipientOfSign : E → Prop)
    (fidelity : exemplarOfFaith abraham)
    (lineage : receivesPromise abraham)
    (congruity : ∀ x, exemplarOfFaith x → receivesPromise x → fittingRecipientOfSign x)
    : fittingRecipientOfSign abraham := congruity abraham fidelity lineage

/-- ST III.70.3. The rite and the choice of an apt sign. -/
theorem the_general_argument_for_the_rites_fittingness_depends_on_divine_institution
    (E : Type)
    (rite : E)
    (institutedByWisdom chosenAsSign fitting : E → Prop)
    (wisdom : institutedByWisdom rite)
    (office : chosenAsSign rite)
    (ordering : ∀ x, institutedByWisdom x → chosenAsSign x → fitting x)
    : fitting rite := ordering rite wisdom office

/-- ST III.70.4. Remission and the faith signified. -/
theorem the_justification_associated_with_circumcision_can_be_mediated_by_faith
    (E : Type)
    (recipient : E)
    (professesFaithInFutureChrist receivesGrace instrumentInNewLawSense : E → Prop)
    (faith : professesFaithInFutureChrist recipient)
    (grace : ∀ x, professesFaithInFutureChrist x → receivesGrace x)
    (oldSign : ¬ instrumentInNewLawSense recipient)
    : receivesGrace recipient ∧ ¬ instrumentInNewLawSense recipient := ⟨grace recipient faith, oldSign⟩

/-- ST III.71.1. Catechesis before baptism. -/
theorem instruction_precedes_an_informed_profession_of_faith
    (E : Type)
    (candidate : E)
    (understandsFaith makesInformedProfession : E → Prop)
    (requiresUnderstanding : ∀ x, makesInformedProfession x → understandsFaith x)
    (uninstructed : ¬ understandsFaith candidate)
    : ¬ makesInformedProfession candidate := fun h => uninstructed (requiresUnderstanding candidate h)

/-- ST III.71.2. The rationale given for exorcism. -/
theorem preparing_for_a_good_can_include_removing_an_obstacle_to_reception
    (E : Type)
    (candidate : E)
    (spiritualObstacle preparationClears readilyReceives : E → Prop)
    (obstacle : spiritualObstacle candidate)
    (removal : preparationClears candidate)
    (disposition : ∀ x, spiritualObstacle x → preparationClears x → readilyReceives x)
    : readilyReceives candidate := disposition candidate obstacle removal

/-- ST III.71.3. The effect of exorcism and the effect of baptism. -/
theorem removal_of_an_impediment_can_be_an_effect_distinct_from_regeneration
    (E : Type)
    (rite : E)
    (removesObstacle directlyRegenerates : E → Prop)
    (preparation : removesObstacle rite)
    (distinction : ¬ directlyRegenerates rite)
    : ¬ (∀ x, removesObstacle x → directlyRegenerates x) := fun h => distinction (h rite preparation)

/-- ST III.71.4. Catechetical and preparatory ministers. -/
theorem different_preparatory_offices_can_contribute_to_one_principal_ministry
    (E : Type)
    (reader exorcist priest : E)
    (preparesFor : E → E → Prop)
    (teaching : preparesFor reader priest)
    (removal : preparesFor exorcist priest)
    : ∃ x, preparesFor reader x ∧ preparesFor exorcist x := ⟨priest, teaching, removal⟩

/-- ST III.70.4 co. The Master’s two texts specifically deny the earlier rite’s operative assistance and increase. Aquinas uses Romans 3:24 to rule out forgiveness without grace, then argues separately about its positive effects. -/
theorem remission_presupposes_grace_while_lombard_restricts_the_operative_help_attached_to_circumcision {Rite : Type}
    (circ baptism : Rite)
    (remits masterAssists alreadyJust sealOnly augments receivesGrace : Rite → Prop)
    (remission : remits circ ∧ remits baptism)
    (assistance : ¬ masterAssists circ ∧ masterAssists baptism)
    (abraham : alreadyJust circ ∧ sealOnly circ)
    (christian : alreadyJust baptism)
    (noIncrease : ∀ r, sealOnly r → ¬ augments r)
    (fullness : ∀ r, alreadyJust r → masterAssists r → augments r)
    (romans : ∀ r, remits r → receivesGrace r) :
    (remits circ ∧ receivesGrace circ) ∧ (¬ masterAssists circ ∧ ¬ augments circ ∧ augments baptism) ∧ ¬ (∀ r, remits r → ¬ receivesGrace r) := by
  have master := Lombard.lombard_allows_the_already_just_to_receive_increase_at_baptism_while_abraham_receives_a_seal circ baptism remits masterAssists alreadyJust sealOnly augments remission assistance abraham christian noIncrease fullness
  have grace := romans circ master.1.1
  exact ⟨⟨master.1.1, grace⟩, ⟨assistance.1, master.2.1.2.2, master.2.2.1.2⟩, fun privation => privation circ master.1.1 grace⟩

/-- ST III.70.4 co. Aquinas answers a privative-effects-only account on two grounds: qualification for glory is a positive effect, and in formal causality the form excludes the privation by informing the subject. -/
theorem the_qualification_for_glory_and_the_form_excluding_guilt_are_two_positive_effects_in_the_answer {Person Effect : Type}
    (child : Person)
    (glory informing : Effect)
    (receivesEffect : Person → Effect → Prop)
    (positive : Effect → Prop)
    (faultRemoved : Person → Prop)
    (childGiven : receivesEffect child glory)
    (finalEnd : positive glory)
    (remission : faultRemoved child)
    (formalOrder : ∀ p, faultRemoved p → receivesEffect p informing)
    (actuality : positive informing) :
    (receivesEffect child glory ∧ positive glory) ∧ (receivesEffect child informing ∧ positive informing) ∧ ¬ (∀ e, receivesEffect child e → ¬ positive e) := by
  have form := formalOrder child remission
  exact ⟨⟨childGiven, finalEnd⟩, ⟨form, actuality⟩, fun allPrivative => allPrivative glory childGiven finalEnd⟩

/-- ST III.70.4 co. Aquinas’s earlier Scriptum calls the partial-positive-effects account more probable. In the Summa he argues that the least charity already permits resistance to each enticement to mortal transgression. -/
theorem even_the_least_charity_can_resist_each_mortal_temptation_against_the_restriction_once_held_by_aquinas {Recipient Choice : Type}
    (person : Recipient)
    (hasGrace lovesGodAboveGain : Recipient → Prop)
    (mortalTemptation : Choice → Prop)
    (canPreferGod canResist : Recipient → Choice → Prop)
    (gift : hasGrace person)
    (charity : ∀ p, hasGrace p → lovesGodAboveGain p)
    (preference : ∀ p x, lovesGodAboveGain p → mortalTemptation x → canPreferGod p x)
    (capacity : ∀ p x, canPreferGod p x → canResist p x) :
    lovesGodAboveGain person ∧ (∀ x, mortalTemptation x → canResist person x) ∧ ¬ (∃ x, mortalTemptation x ∧ ¬ canResist person x) := by
  have love := charity person gift
  have each := fun x (test : mortalTemptation x) => capacity person x (preference person x love test)
  exact ⟨love, each, fun ⟨x, test, failure⟩ => failure (each x test)⟩

/-- ST III.70.4 co. The profession of faith in a future Passion gives the earlier sign an efficacy distinct from an instrument of the accomplished Passion; baptismal character and greater abundance illustrate that difference. -/
theorem the_profession_of_the_future_passion_and_the_instrument_of_the_accomplished_passion_have_different_effects {Case : Type}
    (ancient later : Case)
    (professesFuture receivesGrace instrument character greaterAbundance : Case → Prop)
    (profession : professesFuture ancient)
    (oldMode : ¬ instrument ancient)
    (faith : ∀ p, professesFuture p → receivesGrace p)
    (passion : instrument later)
    (impression : ∀ p, instrument p → character p)
    (presence : ∀ p, instrument p → greaterAbundance p)
    (mark : ∀ p, character p → instrument p) :
    (receivesGrace ancient ∧ ¬ instrument ancient ∧ ¬ character ancient) ∧ (instrument later ∧ character later ∧ greaterAbundance later) ∧ ¬ (∀ p, receivesGrace p → character p) := by
  have former := the_justification_associated_with_circumcision_can_be_mediated_by_faith Case ancient professesFuture receivesGrace instrument profession faith oldMode
  have unmarked : ¬ character ancient := fun stamped => former.2 (mark ancient stamped)
  exact ⟨⟨former.1, former.2, unmarked⟩, ⟨passion, impression later passion, presence later passion⟩, fun general => unmarked (general ancient former.1)⟩

/-- ST III.70.4 s. c. The authority attributed to Augustine places the purification of children after institution beside the seal of faith. The two uses are consistent with Abraham having justifying faith before his own circumcision. -/
theorem the_seal_of_justice_already_possessed_and_the_purification_of_a_child_are_distinct_uses_of_the_quotation {Stage : Type}
    (earlier later child : Stage)
    (justByFaith circumcised sealed instituted purified : Stage → Prop)
    (abraham : justByFaith earlier ∧ ¬ circumcised earlier)
    (laterRite : circumcised later)
    (sealingRule : ∀ s, circumcised s → justByFaith earlier → sealed s)
    (infant : circumcised child ∧ instituted child)
    (authority : ∀ s, circumcised s → instituted s → purified s) :
    (purified child ∧ sealed later) ∧ ¬ (∀ s, justByFaith s → circumcised s) := by
  have order := Lombard.abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had earlier later justByFaith circumcised sealed abraham laterRite sealingRule
  exact ⟨⟨authority child infant.1 infant.2, order.2.1.2⟩, order.2.2⟩

/-- ST III.70.4 ad 4 Bede distinguishes forgiveness from awaiting admission. Aquinas identifies the common impediment prior to the Passion, and distinguishes baptism before the Passion and a circumcision hypothetically after it. -/
theorem the_barrier_common_to_human_nature_can_remain_after_personal_guilt_has_been_removed {Person : Type}
    (earlier baptized later : Person)
    (remedy cleansed rests awaiting entered beforePassion commonBarrier personalBarrier : Person → Prop)
    (oldCase : remedy earlier ∧ rests earlier)
    (healing : ∀ p, remedy p → cleansed p)
    (bosom : ∀ p, rests p → awaiting p)
    (expectation : ∀ p, awaiting p → ¬ entered p)
    (time : beforePassion earlier ∧ beforePassion baptized)
    (common : ∀ p, beforePassion p → commonBarrier p)
    (closed : ∀ p, commonBarrier p → ¬ entered p)
    (personal : ∀ p, cleansed p → ¬ personalBarrier p)
    (hypothesis : remedy later ∧ ¬ commonBarrier later)
    (entry : ∀ p, ¬ personalBarrier p → ¬ commonBarrier p → entered p) :
    (cleansed earlier ∧ ¬ personalBarrier earlier ∧ commonBarrier earlier ∧ ¬ entered earlier) ∧ ¬ entered baptized ∧ entered later := by
  have waiting := Lombard.bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven earlier remedy cleansed rests awaiting entered oldCase healing bosom expectation
  have early := waiting.1
  have late := personal later (healing later hypothesis.1)
  exact ⟨⟨early.1, personal earlier early.1, common earlier time.1, early.2.2.2⟩, closed baptized (common baptized time.2), entry later late hypothesis.2⟩

/-- ST III.70.4 arg. 1 The objection joins Galatians 5:3 to Galatians 2:21 by identifying remission associated with the legal sign with justification from the law itself. -/
theorem the_argument_from_galatians_requires_identifying_remission_at_the_sign_with_justice_from_the_law_itself {Rite : Type}
    (circ : Rite)
    (legal signRemits lawJustifies : Rite → Prop)
    (deathSuperfluous : Prop)
    (command : legal circ)
    (transfer : ∀ r, legal r → signRemits r → lawJustifies r)
    (paul : ∀ r, lawJustifies r → deathSuperfluous)
    (passion : ¬ deathSuperfluous) :
    ¬ lawJustifies circ ∧ ¬ signRemits circ := by
  have fromLaw : ¬ lawJustifies circ := fun law => passion (paul circ law)
  exact ⟨fromLaw, fun rite => fromLaw (transfer circ command rite)⟩

/-- ST III.70.4 arg. 2 Gregory’s statement about children before institution is extended by assuming that unchanged efficacy precludes an additional required profession. -/
theorem the_unchanged_strength_of_faith_excludes_a_new_sign_only_if_profession_can_add_no_obligation {Age : Type}
    (earlier later : Age)
    (faithSuffices signRequired : Age → Prop)
    (gregory : faithSuffices earlier)
    (continuity : faithSuffices earlier → faithSuffices later)
    (exclusion : ∀ s, faithSuffices s → ¬ signRequired s) :
    faithSuffices later ∧ ¬ signRequired later := by
  have same := continuity gregory
  exact ⟨same, exclusion later same⟩

/-- ST III.70.4 arg. 3 Joshua 5 supplies desert-born people without the rite. Extending the feared conclusion about those dying to a general objection requires that even a child with an excused omission lack every remedy. -/
theorem the_wilderness_argument_requires_the_necessity_of_the_rite_even_for_an_excused_omission {Person : Type}
    (wilderness earlyChild : Person)
    (omitted died barred : Person → Prop)
    (riteRemits : Prop)
    (cases : omitted wilderness ∧ died wilderness ∧ omitted earlyChild ∧ died earlyChild)
    (exclusivity : riteRemits → (∀ p, omitted p → died p → barred p))
    (rejection : ¬ (barred wilderness ∧ barred earlyChild)) :
    ¬ riteRemits := by
  intro effect
  have all := exclusivity effect
  exact rejection ⟨all wilderness cases.1 cases.2.1, all earlyChild cases.2.2.1 cases.2.2.2⟩

/-- ST III.70.4 arg. 4 The objector rules out personal remission by taking every impediment to entrance for a fault still in the individual recipient. -/
theorem the_argument_from_the_closed_gate_requires_identifying_every_barrier_with_the_persons_unforgiven_fault {Person : Type}
    (ancient : Person)
    (barred guilty pardoned : Person → Prop)
    (priorPassion : barred ancient)
    (allPersonal : ∀ p, barred p → guilty p)
    (opposition : ∀ p, pardoned p → ¬ guilty p) :
    guilty ancient ∧ ¬ pardoned ancient := by
  have fault := allPersonal ancient priorPassion
  exact ⟨fault, fun pardon => opposition ancient pardon fault⟩

/-- ST III.70.4 arg. 5 Pseudo-Augustine’s integral-pardon premise concerns retaining a grave offense. To infer that actual sins were never removed by the earlier rite the objection also relies on the assumed completeness of the report. -/
theorem the_half_pardon_objection_needs_a_further_inference_from_silence_about_actual_faults {Person Fault : Type}
    (penitent adult : Person)
    (reserved : Fault)
    (intendsToPersist pardoned : Person → Fault → Prop)
    (atEnmity hasCharity actualRemitted originalRemitted recorded : Person → Prop)
    (retention : intendsToPersist penitent reserved)
    (opposition : ∀ p f, intendsToPersist p f → atEnmity p)
    (incompatible : ∀ p, atEnmity p → ¬ hasCharity p)
    (reconciliation : ∀ p f, pardoned p f → hasCharity p)
    (integral : ∀ p, originalRemitted p → actualRemitted p)
    (silence : ¬ recorded adult)
    (completeness : ∀ p, actualRemitted p → recorded p) :
    (¬ hasCharity penitent ∧ (∀ f, ¬ pardoned penitent f)) ∧ ¬ originalRemitted adult := by
  have reservation := Lombard.deliberately_retaining_a_grave_offense_conflicts_with_the_charity_required_for_pardon_of_another penitent reserved intendsToPersist pardoned atEnmity hasCharity retention opposition incompatible reconciliation
  exact ⟨reservation, fun original => silence (completeness adult (integral adult original))⟩

/-- ST III.70.4 ad 1 The contrary-to-faith implication from Galatians applies only if justification comes from the law independently of the Passion; profession of the future Passion is precisely the earlier rite’s specified mode. -/
theorem a_profession_of_faith_in_the_passion_receives_grace_without_making_christs_death_superfluous {Person : Type}
    (recipient : Person)
    (professes receivesGrace newInstrument independentlyOfPassion : Person → Prop)
    (deathSuperfluous : Prop)
    (faith : professes recipient)
    (gift : ∀ p, professes p → receivesGrace p)
    (former : ¬ newInstrument recipient)
    (dependence : ∀ p, professes p → ¬ independentlyOfPassion p)
    (passion : ¬ deathSuperfluous) :
    (receivesGrace recipient ∧ ¬ independentlyOfPassion recipient) ∧ ¬ (∀ p, receivesGrace p → deathSuperfluous) := by
  have earlier := the_justification_associated_with_circumcision_can_be_mediated_by_faith Person recipient professes receivesGrace newInstrument faith gift former
  exact ⟨⟨earlier.1, dependence recipient faith⟩, fun general => passion (general recipient earlier.1)⟩

/-- ST III.70.4 ad 2 Aquinas accepts faith before institution and distinguishes it from a required public profession after the formation of a worshipping community. Earlier parental prayers or blessings are proposed as probable. -/
theorem a_later_obligation_to_profess_faith_is_consistent_with_the_power_of_faith_before_institution {Case : Type}
    (early later : Case)
    (remedy circumcised instituted publicCommunity signRequired professes grace : Case → Prop)
    (child : remedy early)
    (prior : ¬ instituted early)
    (rite : ∀ p, circumcised p → instituted p)
    (earlyFaith : professes early)
    (laterFaith : professes later)
    (power : ∀ p, professes p → grace p)
    (worship : publicCommunity later ∧ ¬ publicCommunity early)
    (publicRule : ∀ p, signRequired p ↔ publicCommunity p) :
    (∃ p, remedy p ∧ ¬ circumcised p) ∧ (grace early ∧ ¬ signRequired early) ∧ (grace later ∧ signRequired later) := by
  have earlier := Lombard.a_remedy_before_circumcision_exceeds_the_later_rite early remedy circumcised instituted child prior rite
  exact ⟨earlier, ⟨power early earlyFaith, fun required => worship.2 ((publicRule early).mp required)⟩, ⟨power later laterFaith, (publicRule later).mpr worship.1⟩⟩

/-- ST III.70.4 ad 3 Uncertainty over camp movement and isolation from other peoples explain an excused omission. The text expressly reserves culpability for contempt. -/
theorem an_excused_wilderness_omission_and_a_contemptuous_omission_differ_even_when_the_outward_rite_is_absent {Person : Type}
    (wilderness contemptuous : Person)
    (omits uncertainDeparture apart contempt excused disobedient : Person → Prop)
    (camp : omits wilderness ∧ uncertainDeparture wilderness ∧ apart wilderness ∧ ¬ contempt wilderness)
    (reason : ∀ p, omits p → uncertainDeparture p → apart p → ¬ contempt p → excused p)
    (other : omits contemptuous ∧ contempt contemptuous)
    (fault : ∀ p, omits p → contempt p → disobedient p)
    (innocent : ∀ p, excused p → ¬ disobedient p) :
    (omits wilderness ∧ ¬ disobedient wilderness) ∧ (omits contemptuous ∧ disobedient contemptuous) ∧ ¬ (∀ p, omits p → disobedient p) := by
  have free := innocent wilderness (reason wilderness camp.1 camp.2.1 camp.2.2.1 camp.2.2.2)
  exact ⟨⟨camp.1, free⟩, ⟨other.1, fault contemptuous other.1 other.2⟩, fun general => free (general wilderness camp.1)⟩

/-- ST III.70.4 ad 3 The suggested absence of deaths among uncircumcised Israelites is not needed for the fallback: any such person and the child dying before the eighth day are referred to the provision before institution. -/
theorem the_conjecture_about_deaths_in_the_desert_is_unnecessary_to_the_fallback_for_children_before_the_eighth_day {Person : Type}
    (earlyChild : Person)
    (beforeEighth uncircumcisedDied earlierProvision : Person → Prop)
    (early : beforeEighth earlyChild)
    (childRule : ∀ p, beforeEighth p → earlierProvision p)
    (fallback : ∀ p, uncircumcisedDied p → earlierProvision p) :
    earlierProvision earlyChild ∧ ((∃ p, uncircumcisedDied p) → (∃ p, uncircumcisedDied p ∧ earlierProvision p)) := by
  exact ⟨childRule earlyChild early, fun ⟨p, inDesert⟩ => ⟨p, inDesert, fallback p inDesert⟩⟩

/-- ST III.70.4 ad 5 The adult can receive remission of both original and actual sins in circumcision while remaining liable to punishment. Aquinas contrasts the more abundant grace of baptism. -/
theorem the_remission_of_actual_and_original_faults_in_an_adult_does_not_remove_every_penal_debt_in_circumcision {Case : Type}
    (oldCase baptism : Case)
    (originalRemoved actualRemoved penaltyRemains fullPenalRelease : Case → Prop)
    (ancient : originalRemoved oldCase ∧ actualRemoved oldCase)
    (limitation : penaltyRemains oldCase)
    (newRite : fullPenalRelease baptism)
    (release : ∀ p, fullPenalRelease p → ¬ penaltyRemains p) :
    (originalRemoved oldCase ∧ actualRemoved oldCase ∧ ¬ fullPenalRelease oldCase) ∧ ¬ penaltyRemains baptism ∧ ¬ (∀ p, originalRemoved p → actualRemoved p → fullPenalRelease p) := by
  have limited : ¬ fullPenalRelease oldCase := fun all => release oldCase all limitation
  exact ⟨⟨ancient.1, ancient.2, limited⟩, release baptism newRite, fun general => limited (general oldCase ancient.1 ancient.2)⟩

end Aquinas.Tertia
