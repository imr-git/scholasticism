import Scholasticism.Lombard.ForgivenSinsAndAnointingArguments
namespace Lombard

/-- IV.24.2–3. A qualified selection meets the rule of ministry while indiscriminate appointment can violate it. SCTA pl-l4d24c3-d1e112. -/
theorem promoting_fewer_suitable_ministers_can_respect_the_requirement_of_worthy_service {Candidate : Type}
    (unready : Candidate)
    (chosenAll chosenFew suitable : Candidate → Prop)
    (admits : chosenAll unready)
    (ineligible : ¬ suitable unready)
    (selective : ∀ p, chosenFew p → suitable p) :
    (∀ p, chosenFew p → suitable p) ∧ ¬ (∀ p, chosenAll p → suitable p) := by
  exact ⟨selective, fun all => ineligible (all unready admits)⟩

/-- IV.24.6. Grasping the sense is a necessary qualification of the lector charged with intelligible public reading. SCTA pl-l4d24c6-d1e130, pl-l4d24c6-d1e140. -/
theorem entrusting_liturgical_reading_presupposes_understanding_as_well_as_utterance {Reader : Type}
    (speaker : Reader)
    (utters understands fit : Reader → Prop)
    (speech : utters speaker)
    (deficiency : ¬ understands speaker)
    (duty : ∀ x, fit x → understands x) :
    utters speaker ∧ ¬ fit speaker := by
  exact ⟨speech, fun fitting => deficiency (duty speaker fitting)⟩

/-- IV.24.11–17. A presbyter does not possess solely by this name the functions reserved to the bishop. SCTA pl-l4d24c11-d1e130, pl-l4d24c11-d1e155, pl-l4d24c14-d1e115, pl-l4d24c16-d1e112. -/
theorem the_priestly_name_does_not_by_itself_confer_the_full_function_of_a_bishop {Person : Type}
    (presbyter : Person)
    (priest bishop confirmsOrdinarily : Person → Prop)
    (grade : priest presbyter)
    (lesserOffice : ¬ bishop presbyter)
    (reserved : ∀ p, confirmsOrdinarily p → bishop p) :
    priest presbyter ∧ ¬ confirmsOrdinarily presbyter := by
  exact ⟨grade, fun episcopal => lesserOffice (reserved presbyter episcopal)⟩

/-- IV.24.12–14. The narrower canonical designation and the broader holiness of all orders do not coincide. SCTA pl-l4d24c12-d1e112. -/
theorem a_grade_can_be_sacred_broadly_without_receiving_the_exclusive_canonical_title {Grade : Type}
    (lector : Grade)
    (sacred apostolicMajor strictlyCalled : Grade → Prop)
    (broad : sacred lector)
    (minor : ¬ apostolicMajor lector)
    (narrow : ∀ g, strictlyCalled g → apostolicMajor g) :
    sacred lector ∧ ¬ strictlyCalled lector := by
  exact ⟨broad, fun name => minor (narrow lector name)⟩

/-- IV.25.1. On a reported account, sacramental recognition and the licitness of administration can be separated. SCTA pl-l4d25c1-d1e213, pl-l4d25c1-d1e223, pl-l4d25c1-d1e238, pl-l4d25c1-d1e250, pl-l4d25c1-d1e254. -/
theorem an_unlawful_administration_can_remain_recognizable_without_licensing_its_exercise {Rite : Type}
    (outsideRite : Rite)
    (form recognized lawful : Rite → Prop)
    (commonForm : form outsideRite)
    (recognition : ∀ r, form r → recognized r)
    (wrongful : ¬ lawful outsideRite) :
    recognized outsideRite ∧ ¬ (∀ r, recognized r → lawful r) := by
  have sign := recognition outsideRite commonForm
  exact ⟨sign, fun all => wrongful (all outsideRite sign)⟩

/-- IV.25.2–6. Receiving through a simoniac can name an association without making the recipient guilty of deliberate purchase. SCTA pl-l4d25c3-d1e115, pl-l4d25c3-d1e118, pl-l4d25c5-d1e118. -/
theorem a_recipient_unaware_of_a_ministers_simony_need_not_share_the_deliberate_sellers_fault {Person : Type}
    (ignorant : Person)
    (fromSimoniac knew deliberate : Person → Prop)
    (recipient : fromSimoniac ignorant)
    (unaware : ¬ knew ignorant)
    (agency : ∀ p, deliberate p → knew p) :
    fromSimoniac ignorant ∧ ¬ deliberate ignorant := by
  exact ⟨recipient, fun culpable => unaware (agency ignorant culpable)⟩

/-- IV.25. The age and worthiness conditions in the cited canon. SCTA pl-l4d25c7-d1e115, pl-l4d25c7-d1e121. -/
theorem worthiness_alone_does_not_satisfy_the_cited_age_condition_for_priestly_ordination {Person : Type}
    (candidate : Person)
    (age : Person → Nat)
    (worthy eligiblePriest : Person → Prop)
    (character : worthy candidate)
    (young : age candidate < 30)
    (condition : ∀ p, eligiblePriest p → 30 ≤ age p) :
    worthy candidate ∧ ¬ eligiblePriest candidate := by
  refine ⟨character, ?_⟩
  intro approved
  have threshold := condition candidate approved
  omega

/-- IV.25. Augustine invokes both the practice of receiving ministers without reordination and the possibility of withholding their former offices. SCTA pl-l4d25c1-d1e201, pl-l4d25c1-d1e213, pl-l4d25c1-d1e229. -/
theorem retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return {Minister : Type}
    (returning : Minister)
    (remainsOrdained mayExercise needsReordination : Minister → Prop)
    (continuity : remainsOrdained returning)
    (discipline : ¬ mayExercise returning)
    (integrity : ∀ m, remainsOrdained m → ¬ needsReordination m) :
    ¬ needsReordination returning ∧ ¬ (∀ m, remainsOrdained m → mayExercise m) := by
  exact ⟨integrity returning continuity, fun grant => discipline (grant returning continuity)⟩

/-- IV.25. The proposed reading locates the condemnatory language in the recipient’s effect while retaining the ritual form. SCTA pl-l4d25c1-d1e254. -/
theorem the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient {Rite Person : Type}
    (rite : Rite)
    (recipient : Person)
    (keepsForm valid : Rite → Prop)
    (receivesUnworthily receivesPromisedEffect : Rite → Person → Prop)
    (form : keepsForm rite)
    (recognition : ∀ r, keepsForm r → valid r)
    (fault : receivesUnworthily rite recipient)
    (loss : ∀ r p, receivesUnworthily r p → ¬ receivesPromisedEffect r p) :
    valid rite ∧ ¬ receivesPromisedEffect rite recipient ∧ ¬ (∀ r p, valid r → receivesPromisedEffect r p) := by
  have sacrament := recognition rite form
  have barren := loss rite recipient fault
  exact ⟨sacrament, barren, fun uniform => barren (uniform rite recipient sacrament)⟩

/-- IV.24. Isidore explains the name through lot or inheritance and applies it across offices. SCTA pl-l4d24c3-d1e117, pl-l4d24c4-d1e139. -/
theorem the_common_name_of_cleric_does_not_identify_a_particular_ministerial_grade {Minister Grade : Type}
    (reader doorkeeper : Minister)
    (grade : Minister → Grade)
    (serves cleric : Minister → Prop)
    (one : serves reader)
    (two : serves doorkeeper)
    (usage : ∀ m, serves m → cleric m)
    (offices : grade reader ≠ grade doorkeeper) :
    cleric reader ∧ cleric doorkeeper ∧ ¬ (∀ p q, cleric p → cleric q → grade p = grade q) := by
  have a := usage reader one
  have b := usage doorkeeper two
  exact ⟨a, b, fun uniform => offices (uniform reader doorkeeper a b)⟩

/-- IV.24 c.7, Magister Sententiarum, the nos reading in the exegesis of Mark 7:34; compare the divergent Quaracchi p. 896, §241, and the parallel in Hugh, De sacramentis II.3.8. -/
theorem the_positive_reading_of_ephpheta_imposes_both_an_inward_hearing_and_a_confessional_end {Action End : Type}
    (openedEar openedMouth : Action)
    (understanding confession : End)
    (imitated : Action → Prop)
    (orientation : Action → End)
    (enjoined : End → Prop)
    (ear : imitated openedEar)
    (mouth : imitated openedMouth)
    (hearing : orientation openedEar = understanding)
    (speaking : orientation openedMouth = confession)
    (positiveReading : ∀ a, imitated a → enjoined (orientation a))
    (different : understanding ≠ confession) :
    (enjoined understanding ∧ enjoined confession) ∧ openedEar ≠ openedMouth := by
  have first : enjoined understanding := hearing ▸ positiveReading openedEar ear
  have second : enjoined confession := speaking ▸ positiveReading openedMouth mouth
  exact ⟨⟨first, second⟩, fun same => different (hearing.symm.trans ((congrArg orientation same).trans speaking))⟩

/-- IV.24. Lombard distinguishes the grace which disposes a person for order and the greater grace received by a worthy ordinand. SCTA pl-l4d24c2-d1e112. -/
theorem ordination_can_increase_grace_already_possessed_while_an_unprepared_person_can_approach_unworthily {Person : Type}
    (disposed undirected : Person)
    (approaches sharesGrace worthy increases : Person → Prop)
    (approach : approaches disposed)
    (prepared : sharesGrace disposed)
    (other : approaches undirected)
    (deprived : ¬ sharesGrace undirected)
    (worthiness : ∀ p, worthy p → sharesGrace p)
    (promotion : ∀ p, approaches p → sharesGrace p → increases p) :
    (sharesGrace disposed ∧ increases disposed) ∧ (approaches undirected ∧ ¬ worthy undirected) := by
  exact ⟨⟨prepared, promotion disposed approach prepared⟩, ⟨other, fun fit => deprived (worthiness undirected fit)⟩⟩

/-- IV.24. Lombard uses the royal-priesthood text and the symbolism of the tonsure to derive obligations. SCTA pl-l4d24c4-d1e115, pl-l4d24c19-d1e118. -/
theorem the_crown_as_a_sign_of_royal_service_charges_a_minister_to_govern_himself_as_well_as_others {Person : Type}
    (ministry : Person)
    (servesGod royalService owesSelfGovernance owesCareOfOthers : Person → Prop)
    (vocation : servesGod ministry)
    (royal : ∀ p, servesGod p → royalService p)
    (rule : ∀ p, royalService p → owesSelfGovernance p ∧ owesCareOfOthers p) :
    royalService ministry ∧ owesSelfGovernance ministry ∧ owesCareOfOthers ministry := by
  have crown := royal ministry vocation
  exact ⟨crown, rule ministry crown⟩

/-- IV.24. The keys qualify their receiver as a custodian responsible for the goods they enclose. SCTA pl-l4d24c5-d1e115, pl-l4d24c5-d1e118. -/
theorem the_keys_delivered_to_the_doorkeeper_entail_accountability_for_what_he_is_entrusted_to_guard {Person Thing : Type}
    (keeper : Person)
    (holdsKeys : Person → Prop)
    (enclosed : Thing → Prop)
    (charged accounts : Person → Thing → Prop)
    (keys : holdsKeys keeper)
    (trust : ∀ p x, holdsKeys p → enclosed x → charged p x)
    (reckoning : ∀ p x, charged p x → accounts p x) :
    ∀ x, enclosed x → charged keeper x ∧ accounts keeper x := by
  intro x within
  have held := trust keeper x keys within
  exact ⟨held, reckoning keeper x held⟩

/-- IV.24. Lombard expressly allows an overlap of the emotional effects of reading and singing. SCTA pl-l4d24c6-d1e120. -/
theorem a_lector_who_moves_listeners_to_compunction_need_not_occupy_the_office_of_psalmist {Minister : Type}
    (reader : Minister)
    (lector singer movesToCompunction : Minister → Prop)
    (office : lector reader)
    (differentOffice : ¬ singer reader)
    (lament : movesToCompunction reader) :
    (lector reader ∧ movesToCompunction reader) ∧ ¬ (∀ p, movesToCompunction p → singer p) := by
  exact ⟨⟨office, lament⟩, fun test => differentOffice (test reader lament)⟩

/-- IV.24. Lombard applies Physician heal thyself to the minister’s own life. SCTA pl-l4d24c7-d1e124, pl-l4d24c7-d1e134. -/
theorem the_exorcists_authority_to_aid_another_does_not_satisfy_his_separate_obligation_to_correct_himself {Person : Type}
    (minister neighbor : Person)
    (authorized ministersTo : Person → Person → Prop)
    (correctsSelf personallyBenefited : Person → Prop)
    (commission : authorized minister neighbor)
    (service : ministersTo minister neighbor)
    (neglect : ¬ correctsSelf minister)
    (condition : ∀ p, personallyBenefited p → correctsSelf p) :
    (authorized minister neighbor ∧ ministersTo minister neighbor) ∧ ¬ personallyBenefited minister := by
  exact ⟨⟨commission, service⟩, fun benefit => neglect (condition minister benefit)⟩

/-- IV.24. The persistence of the ceremony in full daylight supports a specifically symbolic interpretation. SCTA pl-l4d24c8-d1e118, pl-l4d24c8-d1e137. -/
theorem daylight_at_the_ceremony_excludes_darkness_as_a_necessary_reason_for_carrying_the_acolytes_lights {Celebration : Type}
    (daytime : Celebration)
    (lightsCarried dark signifiesJoy signifiesTrueLight : Celebration → Prop)
    (practice : lightsCarried daytime)
    (sun : ¬ dark daytime)
    (joy : ∀ c, lightsCarried c → signifiesJoy c)
    (typeOfLight : ∀ c, lightsCarried c → signifiesTrueLight c) :
    (signifiesJoy daytime ∧ signifiesTrueLight daytime) ∧ ¬ (∀ c, lightsCarried c → dark c) := by
  exact ⟨⟨joy daytime practice, typeOfLight daytime practice⟩, fun need => sun (need daytime practice)⟩

/-- IV.24. The inference to the historical rule of continence includes both the assigned service and the interpretation of Isaiah’s injunction. SCTA pl-l4d24c9-d1e118, pl-l4d24c9-d1e130, pl-l4d24c9-d1e137. -/
theorem the_rule_for_bearers_of_the_sacred_vessels_is_applied_to_subdeacons_through_their_assigned_service {Minister : Type}
    (subdeacon : Minister)
    (assignedVessels bearsVessels owesPurity underContinenceRule : Minister → Prop)
    (assignment : assignedVessels subdeacon)
    (service : ∀ p, assignedVessels p → bearsVessels p)
    (isaiah : ∀ p, bearsVessels p → owesPurity p)
    (application : ∀ p, bearsVessels p → owesPurity p → underContinenceRule p) :
    bearsVessels subdeacon ∧ owesPurity subdeacon ∧ underContinenceRule subdeacon := by
  have bears := service subdeacon assignment
  have purity := isaiah subdeacon bears
  exact ⟨bears, purity, application subdeacon bears purity⟩

/-- IV.24. Acts gives a precedent for appointment, while the rule of examination qualifies the individual candidate before service. SCTA pl-l4d24c10-d1e140, pl-l4d24c10-d1e149. -/
theorem the_apostolic_example_for_deacons_and_the_test_before_service_support_distinct_conclusions {Person : Type}
    (candidate : Person)
    (called examined blameless publiclyServes : Person → Prop)
    (proposed : called candidate)
    (untested : ¬ examined candidate)
    (discipline : ∀ p, publiclyServes p → examined p ∧ blameless p) :
    called candidate ∧ ¬ publiclyServes candidate ∧ ¬ (∀ p, called p → publiclyServes p) := by
  have barred : ¬ publiclyServes candidate := fun active => untested (discipline candidate active).1
  exact ⟨proposed, barred, fun automatic => barred (automatic candidate proposed)⟩

/-- IV.24. Wisdom’s measure of venerable maturity is the condition of life rather than age alone. SCTA pl-l4d24c11-d1e118. -/
theorem the_scriptural_standard_of_honorable_age_does_not_reduce_the_presbyters_name_to_years {Person : Type}
    (younger older : Person)
    (advancedYears upright matureByWisdom : Person → Prop)
    (fewYears : ¬ advancedYears younger)
    (worthy : upright younger)
    (manyYears : advancedYears older)
    (contrary : ¬ upright older)
    (criterion : ∀ p, matureByWisdom p ↔ upright p) :
    (matureByWisdom younger ∧ ¬ advancedYears younger) ∧ (advancedYears older ∧ ¬ matureByWisdom older) ∧ ¬ (∀ p, matureByWisdom p ↔ advancedYears p) := by
  have first := (criterion younger).mpr worthy
  exact ⟨⟨first, fewYears⟩, ⟨manyYears, fun claim => contrary ((criterion older).mp claim)⟩, fun ages => fewYears ((ages younger).mp first)⟩

/-- IV.24. The anointing of the hands and delivery of the chalice distinguish a power of offering from a duty of personal action. SCTA pl-l4d24c11-d1e146. -/
theorem the_priestly_instruments_indicate_a_consecrating_power_and_a_distinct_obligation_of_charity {Person : Type}
    (presbyter : Person)
    (handsAnointed receivesChalice powerToConsecrate mayOffer owesCharity : Person → Prop)
    (hands : handsAnointed presbyter)
    (vessel : receivesChalice presbyter)
    (meaning : ∀ p, handsAnointed p → powerToConsecrate p ∧ owesCharity p)
    (chalice : ∀ p, receivesChalice p → mayOffer p) :
    (powerToConsecrate presbyter ∧ mayOffer presbyter) ∧ owesCharity presbyter := by
  have consecration := meaning presbyter hands
  exact ⟨⟨consecration.1, chalice presbyter vessel⟩, consecration.2⟩

/-- IV.24. The author grounds his narrower technical term in the examples of Acts and the Pauline instruction. SCTA pl-l4d24c10-d1e140, pl-l4d24c11-d1e155, pl-l4d24c12-d1e112. -/
theorem the_later_institution_of_some_grades_and_apostolic_witness_for_two_explain_the_narrow_canonical_title {Grade : Type}
    (deacon presbyter subdeacon : Grade)
    (apostolic early laterEstablished sacredBroadly sacredCanonically : Grade → Prop)
    (acts : apostolic deacon)
    (paul : apostolic presbyter)
    (first : early deacon)
    (second : early presbyter)
    (institution : laterEstablished subdeacon)
    (later : ∀ g, laterEstablished g → ¬ early g)
    (common : sacredBroadly subdeacon)
    (rule : ∀ g, sacredCanonically g ↔ early g ∧ apostolic g) :
    (sacredCanonically deacon ∧ sacredCanonically presbyter) ∧ (sacredBroadly subdeacon ∧ ¬ sacredCanonically subdeacon) := by
  exact ⟨⟨(rule deacon).mpr ⟨first, acts⟩, (rule presbyter).mpr ⟨second, paul⟩⟩, ⟨common, fun special => later subdeacon institution ((rule subdeacon).mp special).1⟩⟩

/-- IV.24. The sacred character confers a spiritual power and office and the acts of ordination signify and confer grace. SCTA pl-l4d24c13-d1e115, pl-l4d24c13-d1e118. -/
theorem the_spiritual_character_and_the_reception_of_the_grace_figured_explain_two_different_names_for_ordination {Rite : Type}
    (ordination : Rite)
    (grantsPower grantsOffice signifiesGrace confersGrace calledOrder calledSacrament : Rite → Prop)
    (power : grantsPower ordination)
    (office : grantsOffice ordination)
    (figure : signifiesGrace ordination)
    (gift : confersGrace ordination)
    (grade : ∀ r, grantsPower r → grantsOffice r → calledOrder r)
    (sacrament : ∀ r, signifiesGrace r → confersGrace r → calledSacrament r) :
    calledOrder ordination ∧ calledSacrament ordination := by
  exact ⟨grade ordination power office, sacrament ordination figure gift⟩

/-- IV.24. The bishops listed under different titles share an order and differ in the charge assigned to them. SCTA pl-l4d24c14-d1e115, pl-l4d24c17-d1e115, pl-l4d24c17-d1e121, pl-l4d24c17-d1e127, pl-l4d24c17-d1e134, pl-l4d24c17-d1e140. -/
theorem a_provincial_superior_and_a_local_bishop_can_share_the_episcopal_name_without_identical_jurisdiction {Person Territory : Type}
    (metropolitan bishop : Person)
    (province diocese : Territory)
    (jurisdiction : Person → Territory)
    (episcopal : Person → Prop)
    (first : episcopal metropolitan)
    (second : episcopal bishop)
    (provinceCharge : jurisdiction metropolitan = province)
    (particularCharge : jurisdiction bishop = diocese)
    (limits : province ≠ diocese) :
    (episcopal metropolitan ∧ episcopal bishop) ∧ jurisdiction metropolitan ≠ jurisdiction bishop ∧ ¬ (∀ a b, episcopal a → episcopal b → jurisdiction a = jurisdiction b) := by
  have differing : jurisdiction metropolitan ≠ jurisdiction bishop := fun same => limits (provinceCharge.symm.trans (same.trans particularCharge))
  exact ⟨⟨first, second⟩, differing, fun every => differing (every metropolitan bishop first second)⟩

/-- IV.24. The cantor’s divisions distinguish temporal role from concord. SCTA pl-l4d24c19-d1e115. -/
theorem the_names_for_vocal_ministry_distinguish_leading_responding_and_singing_in_concord {Singer : Type}
    (leader respondent : Singer)
    (leads answers agrees calledConcentor : Singer → Prop)
    (opening : leads leader)
    (answer : answers respondent)
    (discord : ¬ agrees respondent)
    (concord : ∀ p, calledConcentor p → agrees p) :
    leads leader ∧ (answers respondent ∧ ¬ calledConcentor respondent) ∧ ¬ (∀ p, answers p → calledConcentor p) := by
  have absent : ¬ calledConcentor respondent := fun title => discord (concord respondent title)
  exact ⟨opening, ⟨answer, absent⟩, fun transfer => absent (transfer respondent answer)⟩

/-- IV.24. The explanations offered in the final paragraph differ over what is sent and its relation to the altar. SCTA pl-l4d24c19-d1e124. -/
theorem the_two_explanations_of_missa_assign_sending_to_different_subjects {Referent : Type}
    (victim messenger : Referent)
    (namedByFirst namedBySecond : Referent → Prop)
    (victimReading : namedByFirst victim)
    (subject : ∀ x, namedByFirst x → x = victim)
    (messengerReading : namedBySecond messenger)
    (different : victim ≠ messenger) :
    (namedByFirst victim ∧ namedBySecond messenger) ∧ ¬ namedByFirst messenger := by
  exact ⟨⟨victimReading, messengerReading⟩, fun first => different (subject messenger first).symm⟩

/-- The seven grades enumerated at IV.24 c.3. -/
inductive MinisterialGrade where
  | doorkeeper | lector | exorcist | acolyte | subdeacon | deacon | presbyter

/-- IV.24. The general claim at the opening follows by exhaustively applying the seven typological readings. SCTA pl-l4d24c1-d1e118, pl-l4d24c3-d1e117, pl-l4d24c5-d1e127, pl-l4d24c6-d1e146, pl-l4d24c7-d1e143, pl-l4d24c8-d1e137, pl-l4d24c9-d1e155, pl-l4d24c10-d1e161, pl-l4d24c11-d1e170. -/
theorem christ_exemplifies_each_of_the_seven_grades_in_the_typology_of_orders (exemplifies : MinisterialGrade → Prop)
    (temple : exemplifies .doorkeeper)
    (isaiah : exemplifies .lector)
    (healing : exemplifies .exorcist)
    (light : exemplifies .acolyte)
    (washingFeet : exemplifies .subdeacon)
    (distributing : exemplifies .deacon)
    (offering : exemplifies .presbyter) :
    ∀ grade, exemplifies grade := by
  intro grade
  cases grade with
  | doorkeeper => exact temple
  | lector => exact isaiah
  | exorcist => exact healing
  | acolyte => exact light
  | subdeacon => exact washingFeet
  | deacon => exact distributing
  | presbyter => exact offering

/-- IV.24. The same eucharistic gift can be served and consecrated in distinct ministerial capacities. SCTA pl-l4d24c10-d1e121, pl-l4d24c10-d1e130. -/
theorem the_levitical_precedent_distinguishes_distribution_in_service_from_the_priests_consecration {Minister Gift : Type}
    (deacon priest : Minister)
    (offering : Gift)
    (distributes consecrates : Minister → Gift → Prop)
    (priestly : Minister → Prop)
    (assistance : distributes deacon offering)
    (ministerial : ¬ priestly deacon)
    (priestAction : consecrates priest offering)
    (proper : ∀ p g, consecrates p g → priestly p) :
    (distributes deacon offering ∧ ¬ consecrates deacon offering) ∧ (consecrates priest offering ∧ deacon ≠ priest) := by
  have distinctRole : ¬ consecrates deacon offering := fun act => ministerial (proper deacon offering act)
  exact ⟨⟨assistance, distinctRole⟩, ⟨priestAction, fun same => distinctRole (same.symm ▸ priestAction)⟩⟩

/-- IV.24. The text interprets the left-sided stole and the designation of rest as belonging to the right. SCTA pl-l4d24c10-d1e137, pl-l4d24c10-d1e149. -/
theorem the_deacons_left_shoulder_signifies_present_labor_by_contrast_with_future_rest {Stage Sign : Type}
    (present future : Stage)
    (leftSide rightSide : Sign)
    (indicates : Sign → Stage)
    (labor rest : Stage → Prop)
    (left : indicates leftSide = present)
    (right : indicates rightSide = future)
    (burden : labor present)
    (awaited : ¬ rest present)
    (completion : rest future) :
    (labor (indicates leftSide) ∧ rest (indicates rightSide)) ∧ leftSide ≠ rightSide := by
  have separate : present ≠ future := fun same => awaited (same.symm ▸ completion)
  exact ⟨⟨left.symm ▸ burden, right.symm ▸ completion⟩, fun same => separate (left.symm.trans ((congrArg indicates same).trans right))⟩

/-- IV.24. The explanation of the metropolitan’s authority turns on the province committed to his care. SCTA pl-l4d24c17-d1e134. -/
theorem provincial_care_gives_the_metropolitan_a_specified_scope_of_oversight {Bishop Place : Type}
    (metropolitan : Bishop)
    (province : Place)
    (inside : Place → Place → Prop)
    (entrusted oversees : Bishop → Place → Prop)
    (commission : entrusted metropolitan province)
    (scope : ∀ b region parish, entrusted b region → inside parish region → oversees b parish) :
    ∀ parish, inside parish province → oversees metropolitan parish := by
  intro parish member
  exact scope metropolitan province parish commission member

/-- IV.25. Innocent distinguishes what a displaced minister lacks from the baptism which the citation recognizes. SCTA pl-l4d25c1-d1e121, pl-l4d25c1-d1e125. -/
theorem innocents_argument_about_transmitting_lost_honor_does_not_extend_his_denial_to_trinitarian_baptism {Minister Rite : Type}
    (minister : Minister)
    (washing : Rite)
    (hasHonor : Minister → Prop)
    (transmitsHonor : Minister → Prop)
    (trinitarian recognized : Rite → Prop)
    (deprived : ¬ hasHonor minister)
    (transmission : ∀ p, transmitsHonor p → hasHonor p)
    (formula : trinitarian washing)
    (exceptional : ∀ r, trinitarian r → recognized r) :
    ¬ transmitsHonor minister ∧ recognized washing := by
  exact ⟨fun gives => deprived (transmission minister gives), exceptional washing formula⟩

/-- IV.25. Cyprian appeals to the necessary presence of the Spirit and Jerome to pollution through the offerer, whereas Leo describes a disruption at Alexandria. SCTA pl-l4d25c1-d1e152, pl-l4d25c1-d1e161, pl-l4d25c1-d1e195. -/
theorem the_stricter_testimonies_infer_failure_of_the_offering_from_different_premises_about_presence_and_pollution {Act : Type}
    (oblation : Act)
    (resemblesRite spiritPresent offeringPossible touchedByPolluted acceptable : Act → Prop)
    (appearance : resemblesRite oblation)
    (absence : ¬ spiritPresent oblation)
    (needsSpirit : ∀ a, offeringPossible a → spiritPresent a)
    (contact : touchedByPolluted oblation)
    (pollution : ∀ a, touchedByPolluted a → ¬ acceptable a) :
    (resemblesRite oblation ∧ ¬ offeringPossible oblation) ∧ ¬ acceptable oblation := by
  exact ⟨⟨appearance, fun possible => absence (needsSpirit oblation possible)⟩, pollution oblation contact⟩

/-- IV.25. The correction of a schism and withholding of an administrative office leave the baptism and ordination undiminished on Augustine’s reading. SCTA pl-l4d25c1-d1e201, pl-l4d25c1-d1e213, pl-l4d25c1-d1e223, pl-l4d25c1-d1e229, pl-l4d25c1-d1e238. -/
theorem augustine_places_the_defect_in_broken_unity_and_preserves_the_two_consecrations_through_reconciliation {Minister : Type}
    (returning : Minister)
    (baptized ordained reconciled canExercise needsBaptism needsOrders : Minister → Prop)
    (baptism : baptized returning)
    (orderGiven : ordained returning)
    (peace : reconciled returning)
    (discipline : ¬ canExercise returning)
    (first : ∀ p, baptized p → ¬ needsBaptism p)
    (second : ∀ p, ordained p → ¬ needsOrders p) :
    (reconciled returning ∧ ¬ needsBaptism returning ∧ ¬ needsOrders returning) ∧ ¬ (∀ p, ordained p → canExercise p) := by
  have remains := retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return returning ordained canExercise needsOrders orderGiven discipline second
  exact ⟨⟨peace, first returning baptism, remains.1⟩, remains.2⟩

/-- IV.25. The first harmonization distinguishes the time of separation by ecclesial sentence and makes baptism an exception. SCTA pl-l4d25c1-d1e241, pl-l4d25c1-d1e244. -/
theorem on_the_first_reconciliation_private_error_and_a_public_sentence_have_different_effects_on_ministerial_powers {Stage : Type}
    (privateError sentenced : Stage)
    (excluded canOrdain canBaptize : Stage → Prop)
    (before : ¬ excluded privateError)
    (afterward : excluded sentenced)
    (retains : ∀ s, ¬ excluded s → canOrdain s)
    (forfeits : ∀ s, excluded s → ¬ canOrdain s)
    (baptism : canBaptize sentenced) :
    (canOrdain privateError ∧ ¬ canOrdain sentenced) ∧ (canBaptize sentenced ∧ ¬ (∀ s, canBaptize s → canOrdain s)) := by
  have lost := forfeits sentenced afterward
  exact ⟨⟨retains privateError before, lost⟩, ⟨baptism, fun same => lost (same sentenced baptism)⟩⟩

/-- IV.25. The second harmonization applies one criterion of form to two severed ceremonies. SCTA pl-l4d25c1-d1e250. -/
theorem on_the_second_reconciliation_the_ecclesial_form_distinguishes_an_ordained_returnee_from_one_who_received_only_a_wound {Act : Type}
    (regular altered : Act)
    (keepsForm valid needsReordination wounded : Act → Prop)
    (usual : keepsForm regular)
    (different : ¬ keepsForm altered)
    (criterion : ∀ a, valid a ↔ keepsForm a)
    (remaining : ∀ a, valid a → ¬ needsReordination a)
    (wound : ∀ a, ¬ keepsForm a → wounded a) :
    (valid regular ∧ ¬ needsReordination regular) ∧ (¬ valid altered ∧ wounded altered) := by
  have received := (criterion regular).mpr usual
  exact ⟨⟨received, remaining regular received⟩, ⟨fun v => different ((criterion altered).mp v), wound altered different⟩⟩

/-- IV.25. The third school predicates the defective effect of an unworthy recipient and the fault of a minister without transferring these predicates to the sacrament in itself. SCTA pl-l4d25c1-d1e254. -/
theorem the_third_reconciliation_allows_one_sacrament_to_be_valid_and_its_unworthy_use_to_be_condemnatory {Rite Person : Type}
    (rite : Rite)
    (recipient minister : Person)
    (keepsForm valid : Rite → Prop)
    (receivesBadly obtainsGrace givesWrongly incursJudgment : Rite → Person → Prop)
    (form : keepsForm rite)
    (recognition : ∀ r, keepsForm r → valid r)
    (fault : receivesBadly rite recipient)
    (loss : ∀ r p, receivesBadly r p → ¬ obtainsGrace r p)
    (wrong : givesWrongly rite minister)
    (judgment : ∀ r p, givesWrongly r p → incursJudgment r p) :
    (valid rite ∧ ¬ obtainsGrace rite recipient) ∧ incursJudgment rite minister := by
  have result := the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient rite recipient keepsForm valid receivesBadly obtainsGrace form recognition fault loss
  exact ⟨⟨result.1, loss rite recipient fault⟩, judgment rite minister wrong⟩

/-- IV.25. The fourth position distinguishes ministers ordained in the church before their departure from ministers originally ordained within separation. SCTA pl-l4d25c1-d1e263. -/
theorem the_fourth_reconciliation_distinguishes_the_origin_of_the_ministers_own_ordination {Minister : Type}
    (previous later : Minister)
    (ordainedInUnity currentlyOutside canOrdain confersOrdainingGrace : Minister → Prop)
    (first : ordainedInUnity previous)
    (departed : currentlyOutside previous)
    (second : ¬ ordainedInUnity later)
    (outside : currentlyOutside later)
    (retention : ∀ p, ordainedInUnity p → currentlyOutside p → canOrdain p)
    (lack : ∀ p, ¬ ordainedInUnity p → currentlyOutside p → ¬ canOrdain p)
    (gift : ∀ p, confersOrdainingGrace p → canOrdain p) :
    (canOrdain previous ∧ ¬ canOrdain later) ∧ ¬ confersOrdainingGrace later := by
  have missing := lack later second outside
  exact ⟨⟨retention previous first departed, missing⟩, fun give => missing (gift later give)⟩

/-- IV.25. Lombard distinguishes proper and broad names for buyer and receiver of money in connection with a spiritual ministry. SCTA pl-l4d25c2-d1e115. -/
theorem simon_and_gehazi_exemplify_opposite_sides_of_one_transaction_brought_under_a_common_censure {Participant : Type}
    (buyer seller : Participant)
    (paysForGrace takesPrice broadlySimoniac liable : Participant → Prop)
    (payment : paysForGrace buyer)
    (receipt : takesPrice seller)
    (inclusive : ∀ p, (paysForGrace p ∨ takesPrice p) → broadlySimoniac p)
    (sentence : ∀ p, broadlySimoniac p → liable p) :
    (broadlySimoniac buyer ∧ liable buyer) ∧ (broadlySimoniac seller ∧ liable seller) := by
  have first := inclusive buyer (Or.inl payment)
  have second := inclusive seller (Or.inr receipt)
  exact ⟨⟨first, sentence buyer first⟩, second, sentence seller second⟩

/-- IV.25. Nicholas’s three cases distinguish the recipient’s own payment and the status and knowledge of the ordaining minister. SCTA pl-l4d25c3-d1e115, pl-l4d25c3-d1e118, pl-l4d25c5-d1e115, pl-l4d25c5-d1e118. -/
theorem the_canon_distinguishes_the_two_party_transactions_from_an_unwitting_ordination_by_a_simoniacally_compromised_minister {Case : Type}
    (both recipientOnly unaware : Case)
    (transactional ministerCompromised ignorant removed allowedToRemain : Case → Prop)
    (paysBoth : transactional both)
    (bothMinister : ministerCompromised both)
    (paysAlone : transactional recipientOnly)
    (regular : ¬ ministerCompromised recipientOnly)
    (noPayment : ¬ transactional unaware)
    (minister : ministerCompromised unaware)
    (unawareOfStatus : ignorant unaware)
    (deposition : ∀ c, transactional c → removed c)
    (mercy : ∀ c, ¬ transactional c → ministerCompromised c → ignorant c → allowedToRemain c) :
    (removed both ∧ ministerCompromised both) ∧ (removed recipientOnly ∧ ¬ ministerCompromised recipientOnly) ∧ allowedToRemain unaware := by
  exact ⟨⟨deposition both paysBoth, bothMinister⟩, ⟨deposition recipientOnly paysAlone, regular⟩, mercy unaware noPayment minister unawareOfStatus⟩

/-- IV.25. The qualification to Alexander’s condemnation gives an arguable excuse only under force and repudiation of the disordered association. SCTA pl-l4d25c6-d1e115. -/
theorem an_alleged_excuse_for_forced_ordination_requires_the_prompt_withdrawal_specified_by_innocent {Person : Type}
    (withdraws remains : Person)
    (forced promptlyLeaves renounces colorOfExcuse : Person → Prop)
    (coercedA : forced withdraws)
    (coercedB : forced remains)
    (departure : promptlyLeaves withdraws)
    (repudiation : renounces withdraws)
    (stays : ¬ promptlyLeaves remains)
    (concession : ∀ p, forced p → promptlyLeaves p → renounces p → colorOfExcuse p)
    (condition : ∀ p, colorOfExcuse p → promptlyLeaves p) :
    (forced withdraws ∧ colorOfExcuse withdraws) ∧ (forced remains ∧ ¬ colorOfExcuse remains) := by
  exact ⟨⟨coercedA, concession withdraws coercedA departure repudiation⟩, ⟨coercedB, fun excuse => stays (condition remains excuse)⟩⟩

/-- IV.25. Nicholas assigns fourteen, twenty-five and thirty years to subdiaconate, diaconate and presbyterate. Fabian insists on the presbyteral age despite worthiness. SCTA pl-l4d25c7-d1e115, pl-l4d25c7-d1e121. -/
theorem the_distinct_age_thresholds_in_the_cited_canons_leave_a_worthy_young_deacon_short_of_the_priestly_age {Person : Type}
    (candidate : Person)
    (age : Person → Nat)
    (worthy eligiblePriest : Person → Prop)
    (standing : worthy candidate)
    (years : age candidate = 25)
    (canon : ∀ p, eligiblePriest p → 30 ≤ age p) :
    (14 ≤ age candidate ∧ 25 ≤ age candidate) ∧ worthy candidate ∧ ¬ eligiblePriest candidate := by
  have tooYoung : age candidate < 30 := by omega
  have priesthood := worthiness_alone_does_not_satisfy_the_cited_age_condition_for_priestly_ordination candidate age worthy eligiblePriest standing tooYoung canon
  exact ⟨by omega, priesthood⟩

/-- IV.25. In the collection of strict testimonies Leo states a general judgment and separately describes the interruption of offering and consecration of chrism at Alexandria. A local report of non-exercise has different force from the general thesis about authority. SCTA pl-l4d25c1-d1e183, pl-l4d25c1-d1e189, pl-l4d25c1-d1e195. -/
theorem the_interruption_of_public_rites_at_alexandria_alone_does_not_decide_ministerial_power {Place : Type}
    (alexandria : Place)
    (offering chrism : Place → Prop)
    (interruption : ¬ offering alexandria ∧ ¬ chrism alexandria) :
    (∃ authorized : Place → Prop, (∀ p, offering p ∨ chrism p → authorized p) ∧ authorized alexandria) ∧ (∃ authorized : Place → Prop, (∀ p, offering p ∨ chrism p → authorized p) ∧ ¬ authorized alexandria) := by
  constructor
  · exact ⟨fun _ => True, fun _ _ => True.intro, True.intro⟩
  · exact ⟨fun p => offering p ∨ chrism p, fun _ h => h, fun acts => acts.elim interruption.1 interruption.2⟩

/-- IV.25. The third harmonization reinterprets Gregory’s exsecration and Jerome’s condemnatory bread language in the effects of giving or receiving badly. The earlier testimony and the later interpretation are distinguished. SCTA pl-l4d25c1-d1e146, pl-l4d25c1-d1e170, pl-l4d25c1-d1e176, pl-l4d25c1-d1e254. -/
theorem the_same_condemnatory_description_can_apply_to_bad_administration_of_a_rite_that_retains_its_form {Rite Person : Type}
    (rite : Rite)
    (recipient : Person)
    (keepsForm valid condemnatoryUse : Rite → Prop)
    (receivesUnworthily receivesGift : Rite → Person → Prop)
    (form : keepsForm rite)
    (recognition : ∀ r, keepsForm r → valid r)
    (unworthy : receivesUnworthily rite recipient)
    (barren : ∀ r p, receivesUnworthily r p → ¬ receivesGift r p)
    (sense : ∀ r p, receivesUnworthily r p → ¬ receivesGift r p → condemnatoryUse r) :
    (valid rite ∧ condemnatoryUse rite) ∧ ¬ receivesGift rite recipient ∧ ¬ (∀ r, condemnatoryUse r → ¬ valid r) := by
  obtain ⟨recognized, loss, _⟩ := the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient rite recipient keepsForm valid receivesUnworthily receivesGift form recognition unworthy barren
  have adverse := sense rite recipient unworthy loss
  exact ⟨⟨recognized, adverse⟩, loss, fun invalid => invalid rite adverse recognized⟩

/-- IV.24. Lombard calls the temple lamp service a figure of the acolyte. Its literal illumination of the northern darkness and the later daylight ceremony have different circumstances. SCTA pl-l4d24c8-d1e146, pl-l4d24c8-d1e118. -/
theorem the_lamps_of_the_temple_can_prefigure_acolytes_without_a_common_need_for_light_in_daytime {Celebration : Type}
    (temple daylight : Celebration)
    (lightsCarried dark signifiesJoy signifiesTrueLight : Celebration → Prop)
    (prefigures : Celebration → Celebration → Prop)
    (figure : prefigures temple daylight)
    (ancient : dark temple)
    (current : lightsCarried daylight)
    (sun : ¬ dark daylight)
    (joy : ∀ x, lightsCarried x → signifiesJoy x)
    (truth : ∀ x, lightsCarried x → signifiesTrueLight x) :
    prefigures temple daylight ∧ (signifiesJoy daylight ∧ signifiesTrueLight daylight) ∧ ¬ (∀ x y, prefigures x y → dark x → dark y) ∧ temple ≠ daylight := by
  have symbol := daylight_at_the_ceremony_excludes_darkness_as_a_necessary_reason_for_carrying_the_acolytes_lights daylight lightsCarried dark signifiesJoy signifiesTrueLight current sun joy truth
  exact ⟨figure, symbol.1, fun transfers => sun (transfers temple daylight figure ancient), fun same => sun (same ▸ ancient)⟩

/-- IV.24. The acolyte is handed an empty cruet and later prepares a cruet with wine and water. The subdeacon receives an empty chalice while the priest receives a chalice with wine. SCTA pl-l4d24c8-d1e127, pl-l4d24c9-d1e149, pl-l4d24c11-d1e146. -/
theorem the_empty_vessels_at_ordination_and_the_filled_vessels_in_service_distinguish_receipt_from_use {Vessel Rite : Type}
    (cruet chalice : Vessel)
    (acolyteOrd acolyteService subdeaconOrd priestOrd : Rite)
    (filled delivered : Rite → Vessel → Prop)
    (acolyte : delivered acolyteOrd cruet ∧ ¬ filled acolyteOrd cruet)
    (service : filled acolyteService cruet)
    (subdeacon : delivered subdeaconOrd chalice ∧ ¬ filled subdeaconOrd chalice)
    (presbyter : delivered priestOrd chalice ∧ filled priestOrd chalice) :
    acolyteOrd ≠ acolyteService ∧ subdeaconOrd ≠ priestOrd ∧ ¬ (∀ r v, delivered r v → filled r v) ∧ ¬ (∀ r v, delivered r v → ¬ filled r v) := by
  refine ⟨fun eq => acolyte.2 (eq ▸ service), fun eq => subdeacon.2 (eq ▸ presbyter.2), ?_, ?_⟩
  · exact fun uniform => acolyte.2 (uniform acolyteOrd cruet acolyte.1)
  · exact fun uniform => uniform priestOrd chalice presbyter.1 presbyter.2

/-- IV.24. The grade is specified by the text. The arithmetic supplies the positive proper divisors and their sum for its stated rationale. SCTA pl-l4d24c10-d1e115. -/
theorem the_positive_proper_divisors_of_the_deacons_sixth_place_sum_to_six
    (divisor place : Nat)
    (sixth : place = 6) :
    (0 < divisor ∧ divisor < place ∧ place % divisor = 0 ↔ divisor = 1 ∨ divisor = 2 ∨ divisor = 3) ∧ 1 + 2 + 3 = place := by
  subst place
  constructor
  · constructor
    · rintro ⟨positive, bounded, divides⟩
      have cases : divisor = 1 ∨ divisor = 2 ∨ divisor = 3 ∨ divisor = 4 ∨ divisor = 5 := by omega
      rcases cases with first | second | third | rfl | rfl
      · exact Or.inl first
      · exact Or.inr (Or.inl second)
      · exact Or.inr (Or.inr third)
      · contradiction
      · contradiction
    · rintro (rfl | rfl | rfl) <;> decide
  · decide

/-- IV.24. Lombard cites Aaron and his sons for a high and a lesser priesthood. The presbyter’s own consecratory work and the restriction on confirmation show how two levels remain within the priestly name. SCTA pl-l4d24c11-d1e152, pl-l4d24c11-d1e140, pl-l4d24c11-d1e130. -/
theorem aarons_sons_supply_a_precedent_for_a_lesser_priesthood_with_a_priestly_work_of_its_own {Person : Type}
    (aaron son presbyter : Person)
    (priest chief contemporaryBishop confirmsOrdinarily consecrates : Person → Prop)
    (ancestral : priest aaron ∧ chief aaron ∧ priest son ∧ ¬ chief son)
    (grade : priest presbyter)
    (lesser : ¬ contemporaryBishop presbyter)
    (reservation : ∀ p, confirmsOrdinarily p → contemporaryBishop p)
    (altar : consecrates presbyter) :
    aaron ≠ son ∧ ¬ (∀ p, priest p → chief p) ∧ (priest presbyter ∧ consecrates presbyter ∧ ¬ confirmsOrdinarily presbyter) := by
  have distinction := the_priestly_name_does_not_by_itself_confer_the_full_function_of_a_bishop presbyter priest contemporaryBishop confirmsOrdinarily grade lesser reservation
  exact ⟨fun eq => ancestral.2.2.2 (eq ▸ ancestral.2.1), fun uniform => ancestral.2.2.2 (uniform son ancestral.2.2.1), distinction.1, altar, distinction.2⟩

/-- IV.24. The proposed pagan origin is qualified by videtur. The observed graded nomenclature can hold under both borrowing and independent institution. SCTA pl-l4d24c17-d1e143. -/
theorem the_shared_pattern_of_ranked_titles_leaves_the_origin_of_the_ecclesial_distinction_open {History : Type}
    (borrowing independent : History)
    (explainsRankedUsage transmitsTitles : History → Prop)
    (first : explainsRankedUsage borrowing ∧ transmitsTitles borrowing)
    (second : explainsRankedUsage independent ∧ ¬ transmitsTitles independent) :
    borrowing ≠ independent ∧ (∃ h, explainsRankedUsage h ∧ transmitsTitles h) ∧ ¬ (∀ h, explainsRankedUsage h → transmitsTitles h) := by
  exact ⟨fun same => second.2 (same ▸ first.2), ⟨borrowing, first⟩, fun unique => second.2 (unique independent second.1)⟩

/-- IV.24. The verb of oversight and the image of the watcher explain the duty owed toward the people committed to the bishop. Its object is their conduct and life. SCTA pl-l4d24c15-d1e112. -/
theorem the_work_of_episcopal_oversight_concerns_the_conduct_and_life_of_people_entrusted_to_the_bishop {Agent : Type}
    (overseer person : Agent)
    (entrusted owesOversight watchesConduct watchesLife fulfills : Agent → Agent → Prop)
    (charge : entrusted overseer person)
    (duty : ∀ b p, entrusted b p → owesOversight b p)
    (work : ∀ b p, owesOversight b p → (fulfills b p ↔ watchesConduct b p ∧ watchesLife b p)) :
    owesOversight overseer person ∧ (fulfills overseer person ↔ watchesConduct overseer person ∧ watchesLife overseer person) ∧ (¬ watchesConduct overseer person ∨ ¬ watchesLife overseer person → ¬ fulfills overseer person) := by
  have owed := duty overseer person charge
  have account := work overseer person owed
  refine ⟨owed, account, ?_⟩
  intro omission done
  have both := account.1 done
  exact omission.elim (fun lack => lack both.1) (fun lack => lack both.2)

/-- IV.24. Lombard follows Isidore in mentioning Priscilla and Aquila as instances of tonsure. Bede distinguishes the singular shaving and the singular vow of Acts 18.18 from the naming of two companions. SCTA pl-l4d24c4-d1e130. -/
theorem the_singular_vow_in_acts_does_not_ascribe_the_shearing_to_both_priscilla_and_aquila {Person : Type}
    (paul aquila priscilla subject : Person)
    (companion cutInClause : Person → Prop)
    (travel : companion aquila ∧ companion priscilla)
    (distinct : priscilla ≠ paul ∧ priscilla ≠ aquila)
    (candidates : subject = paul ∨ subject = aquila)
    (singular : ∀ p, cutInClause p ↔ p = subject) :
    (companion aquila ∧ companion priscilla) ∧ ¬ cutInClause priscilla ∧ ¬ (cutInClause aquila ∧ cutInClause priscilla) ∧ ¬ (∀ p, companion p → cutInClause p) := by
  have outside : priscilla ≠ subject := by
    intro h
    exact candidates.elim (fun p => distinct.1 (h.trans p)) (fun q => distinct.2 (h.trans q))
  have missing : ¬ cutInClause priscilla := fun h => outside ((singular priscilla).1 h)
  exact ⟨travel, missing, (fun both => missing both.2), fun listed => missing (listed priscilla travel.2)⟩

/-- IV.24. Nazirite completion and ecclesiastical tonsure involve a cutting of hair referred to dedication. Isidore distinguishes their ritual sequence and their significance for the person. SCTA pl-l4d24c4-d1e115, pl-l4d24c4-d1e130. -/
theorem the_nazirite_and_the_cleric_share_a_sign_of_dedication_without_sharing_every_observance_of_the_vow {Rite : Type}
    (nazirite cleric : Rite)
    (cutsHair dedication requiredGrowth offersHair : Rite → Prop)
    (practices : cutsHair nazirite ∧ cutsHair cleric)
    (sharedEnd : dedication nazirite ∧ dedication cleric)
    (vow : requiredGrowth nazirite ∧ offersHair nazirite)
    (clerical : ¬ requiredGrowth cleric) :
    (∃ r s, cutsHair r ∧ cutsHair s ∧ dedication r ∧ dedication s ∧ requiredGrowth r ∧ ¬ requiredGrowth s) ∧ (offersHair nazirite ∧ nazirite ≠ cleric) ∧ ¬ (∀ r, cutsHair r → dedication r → requiredGrowth r) := by
  refine ⟨⟨nazirite, cleric, practices.1, practices.2, sharedEnd.1, sharedEnd.2, vow.1, clerical⟩, ⟨vow.2, ?_⟩, ?_⟩
  · intro same
    exact clerical (same ▸ vow.1)
  · exact fun required => clerical (required cleric practices.2 sharedEnd.2)

/-- IV.24. The charge of a province specifies which communities fall within metropolitan oversight. The earlier definition of oversight determines the work owed within each. SCTA pl-l4d24c17-d1e134. -/
theorem the_entrusted_parish_fixes_the_scope_of_the_metropolitans_pastoral_obligation {Agent Region : Type}
    (metropolitan : Agent)
    (province parish : Region)
    (inhabitant : Region → Agent)
    (inside : Region → Region → Prop)
    (entrustedRegion oversees : Agent → Region → Prop)
    (entrusted owesOversight watchesConduct watchesLife fulfills : Agent → Agent → Prop)
    (commission : entrustedRegion metropolitan province)
    (scope : ∀ b region locality, entrustedRegion b region → inside locality region → oversees b locality)
    (within : inside parish province)
    (people : ∀ b place, oversees b place → entrusted b (inhabitant place))
    (duty : ∀ b p, entrusted b p → owesOversight b p)
    (work : ∀ b p, owesOversight b p → (fulfills b p ↔ watchesConduct b p ∧ watchesLife b p)) :
    oversees metropolitan parish ∧ owesOversight metropolitan (inhabitant parish) ∧ (fulfills metropolitan (inhabitant parish) ↔ watchesConduct metropolitan (inhabitant parish) ∧ watchesLife metropolitan (inhabitant parish)) := by
  have jurisdiction := provincial_care_gives_the_metropolitan_a_specified_scope_of_oversight metropolitan province inside entrustedRegion oversees commission scope parish within
  have pastoral := the_work_of_episcopal_oversight_concerns_the_conduct_and_life_of_people_entrusted_to_the_bishop metropolitan (inhabitant parish) entrusted owesOversight watchesConduct watchesLife fulfills (people metropolitan parish jurisdiction) duty work
  exact ⟨jurisdiction, pastoral.1, pastoral.2.1⟩

/-- IV.25. Augustine moves from the separated minister who gives wrongly but truly to another person who receives from him and later returns. The latter is not ordained anew even though the minister gave outside the bond of peace. SCTA pl-l4d25c1-d1e201, pl-l4d25c1-d1e213. -/
theorem augustine_extends_recognition_from_the_separated_giver_to_the_distinct_recipient_who_returns {Person : Type}
    (minister recipient : Person)
    (separated returns retains needsRepetition : Person → Prop)
    (administers licitlyGives : Person → Person → Prop)
    (different : minister ≠ recipient)
    (rupture : separated minister)
    (reception : administers minister recipient)
    (peace : returns recipient)
    (prohibition : ∀ x y, separated x → administers x y → ¬ licitlyGives x y)
    (transmission : ∀ x y, administers x y → retains y)
    (recognition : ∀ y, returns y → retains y → ¬ needsRepetition y) :
    (minister ≠ recipient ∧ ¬ licitlyGives minister recipient ∧ retains recipient ∧ ¬ needsRepetition recipient) ∧ ¬ (∀ x y, administers x y → ¬ licitlyGives x y → needsRepetition y) := by
  have illicit := prohibition minister recipient rupture reception
  have received := transmission minister recipient reception
  have once := recognition recipient peace received
  exact ⟨⟨different,illicit,received,once⟩,fun repeated => once (repeated minister recipient reception illicit)⟩

/-- IV.25. A recipient’s failure to receive grace is compatible with different judgments in the third and fourth solutions. The third holds the prohibited rite genuine while locating the obstacle to fruit in unworthy participation. The fourth diagnoses loss of the minister’s power when he was himself ordained outside. SCTA pl-l4d25c1-d1e250, pl-l4d25c1-d1e254, pl-l4d25c1-d1e263. -/
theorem agreement_that_a_recipient_is_wounded_does_not_decide_whether_the_minister_actually_conferred_orders {Case : Type}
    (succession : Case)
    (performedInForm badReception ministerOrdainedOutside validInThird validInFourth graceInThird graceInFourth : Case → Prop)
    (form : performedInForm succession)
    (participation : badReception succession)
    (origin : ministerOrdainedOutside succession)
    (third : ∀ x, performedInForm x → validInThird x)
    (obstacle : ∀ x, badReception x → ¬ graceInThird x)
    (fourth : ∀ x, ministerOrdainedOutside x → ¬ validInFourth x)
    (gift : ∀ x, graceInFourth x → validInFourth x) :
    (¬ graceInThird succession ∧ ¬ graceInFourth succession) ∧ (validInThird succession ∧ ¬ validInFourth succession) ∧ ¬ (∀ x, (graceInThird x ↔ graceInFourth x) → (validInThird x ↔ validInFourth x)) := by
  have actual := third succession form
  have excluded := fourth succession origin
  have noFruit := obstacle succession participation
  have noGift : ¬ graceInFourth succession := fun fruit => excluded (gift succession fruit)
  refine ⟨⟨noFruit,noGift⟩,⟨actual,excluded⟩,?_⟩
  intro same
  have agreement : graceInThird succession ↔ graceInFourth succession :=
    ⟨fun fruit => False.elim (noFruit fruit),fun fruit => False.elim (noGift fruit)⟩
  exact excluded ((same succession agreement).1 actual)

/-- IV.25. The fourth reported solution allows a bishop ordained in the church to retain his power after separation and denies it to his successor ordained outside. If the first actually promotes the second, that very combination defeats unrestricted transmission of all power through his promotion on the fourth account. SCTA pl-l4d25c1-d1e263. -/
theorem the_fourth_schools_first_bishop_and_his_successor_disagree_with_unrestricted_transmission_of_the_power {Minister : Type}
    (first successor : Minister)
    (ordainedInUnity outside canOrdain givesGrace : Minister → Prop)
    (promotes : Minister → Minister → Prop)
    (insideFirst : ordainedInUnity first)
    (separatedFirst : outside first)
    (outsideOrigin : ¬ ordainedInUnity successor)
    (separatedSuccessor : outside successor)
    (retention : ∀ x, ordainedInUnity x → outside x → canOrdain x)
    (denial : ∀ x, ¬ ordainedInUnity x → outside x → ¬ canOrdain x)
    (grace : ∀ x, givesGrace x → canOrdain x)
    (succession : promotes first successor) :
    (canOrdain first ∧ ¬ canOrdain successor ∧ ¬ givesGrace successor) ∧ ¬ (∀ x y, canOrdain x → promotes x y → canOrdain y) := by
  have history := the_fourth_reconciliation_distinguishes_the_origin_of_the_ministers_own_ordination first successor ordainedInUnity outside canOrdain givesGrace insideFirst separatedFirst outsideOrigin separatedSuccessor retention denial grace
  exact ⟨⟨history.1.1,history.1.2,history.2⟩,fun passes => history.1.2 (passes first successor history.1.1 succession)⟩

/-- IV.24. Lombard reserves the canonical title of sacred orders in its restricted apostolic use for deacon and priest. His own subdeacon handles the sacred vessels, so that the restriction has a different extension from the later criterion concerning the consecrated object in Aquinas. SCTA pl-l4d24c9-d1e130, pl-l4d24c9-d1e137, pl-l4d24c12-d1e112. -/
theorem the_subdeacons_service_can_meet_the_consecrated_vessel_criterion_outside_the_masters_restricted_apostolic_title {Grade : Type}
    (deacon priest subdeacon : Grade)
    (apostolic early laterEstablished sacredBroadly sacredCanonically carriesConsecratedVessels sacredByObject : Grade → Prop)
    (acts : apostolic deacon)
    (paul : apostolic priest)
    (first : early deacon)
    (second : early priest)
    (institution : laterEstablished subdeacon)
    (later : ∀ g, laterEstablished g → ¬ early g)
    (common : sacredBroadly subdeacon)
    (rule : ∀ g, sacredCanonically g ↔ early g ∧ apostolic g)
    (vessels : carriesConsecratedVessels subdeacon)
    (object : ∀ g, carriesConsecratedVessels g → sacredByObject g) :
    (sacredCanonically deacon ∧ sacredCanonically priest) ∧ (sacredBroadly subdeacon ∧ ¬ sacredCanonically subdeacon ∧ sacredByObject subdeacon) ∧ ¬ (∀ g, sacredCanonically g ↔ sacredByObject g) := by
  have names := the_later_institution_of_some_grades_and_apostolic_witness_for_two_explain_the_narrow_canonical_title deacon priest subdeacon apostolic early laterEstablished sacredBroadly sacredCanonically acts paul first second institution later common rule
  have material := object subdeacon vessels
  exact ⟨names.1,⟨names.2.1,names.2.2,material⟩,fun same => names.2.2 ((same subdeacon).2 material)⟩

/-- IV.24. Lombard appeals to Christ after the same Supper in his accounts of two orders. Distribution exhibits the work of the deacon, while consecration and the self-offering of the cross exhibit the priest. A deacon who distributes without consecrating distinguishes the two capacities. SCTA pl-l4d24c10-d1e121, pl-l4d24c10-d1e161, pl-l4d24c11-d1e140, pl-l4d24c11-d1e170. -/
theorem the_same_bread_and_chalice_can_be_distributed_and_consecrated_by_christ_without_making_the_two_acts_identical {Minister Gift : Type}
    (deacon priest christ : Minister)
    (offering : Gift)
    (distributes consecrates : Minister → Gift → Prop)
    (priestly : Minister → Prop)
    (assistance : distributes deacon offering)
    (ministerial : ¬ priestly deacon)
    (priestAction : consecrates priest offering)
    (proper : ∀ p g, consecrates p g → priestly p)
    (supper : distributes christ offering ∧ consecrates christ offering) :
    (distributes christ offering ∧ consecrates christ offering) ∧ (distributes deacon offering ∧ ¬ consecrates deacon offering) ∧ christ ≠ deacon ∧ ¬ (∀ p g, distributes p g ↔ consecrates p g) := by
  have offices := the_levitical_precedent_distinguishes_distribution_in_service_from_the_priests_consecration deacon priest offering distributes consecrates priestly assistance ministerial priestAction proper
  have different : christ ≠ deacon := fun same => offices.1.2 (same ▸ supper.2)
  exact ⟨supper,offices.1,different,fun same => offices.1.2 ((same deacon offering).1 offices.1.1)⟩

/-- IV.24. Lombard assigns offerings to both the subdeacon and deacon. The subdeacon receives from the faithful and carries the offering, setting out what the people need. The deacon presents to the priest. Participation at the same altar need not assign the same immediate work. SCTA pl-l4d24c9-d1e118, pl-l4d24c9-d1e143, pl-l4d24c10-d1e130. -/
theorem bringing_the_peoples_offering_and_presenting_it_to_the_priest_assign_different_ministries_at_the_same_altar {Act : Type}
    (collection presentation : Act)
    (concernsOffering fromPeople forPriest : Act → Prop)
    (common : concernsOffering collection ∧ concernsOffering presentation)
    (received : fromPeople collection)
    (division : ¬ forPriest collection)
    (presented : forPriest presentation) :
    (concernsOffering collection ∧ fromPeople collection ∧ concernsOffering presentation ∧ forPriest presentation) ∧ collection ≠ presentation ∧ ¬ (∀ x, concernsOffering x → forPriest x) := by
  have different : collection ≠ presentation := fun same => division (same ▸ presented)
  exact ⟨⟨common.1,received,common.2,presented⟩,different,fun all => division (all collection common.1)⟩

/-- IV.24. Lombard’s list gives the deacon the Gospel and the Apostle and assigns the Old Testament to lectors. Aquinas treats the epistle as the subdeacon’s proper proclamation and can still attribute its reading to a higher order or to a local custom. SCTA pl-l4d24c6-d1e120, pl-l4d24c10-d1e130, pl-l4d24c10-d1e149. -/
theorem an_epistle_can_be_assigned_to_the_deacon_in_a_list_of_duties_and_still_be_the_subdeacons_own_liturgical_reading {Grade Reading : Type}
    (deacon subdeacon : Grade)
    (gospel epistle : Reading)
    (properMayRead widerMayRead : Grade → Reading → Prop)
    (assignments : properMayRead deacon gospel ∧ properMayRead subdeacon epistle)
    (allocation : ¬ properMayRead deacon epistle)
    (higher : ∀ r, properMayRead subdeacon r → widerMayRead deacon r) :
    (properMayRead deacon gospel ∧ properMayRead subdeacon epistle ∧ widerMayRead deacon epistle) ∧ gospel ≠ epistle ∧ ¬ (∀ g r, widerMayRead g r → properMayRead g r) := by
  have wider := higher epistle assignments.2
  have different : gospel ≠ epistle := fun same => allocation (same ▸ assignments.1)
  exact ⟨⟨assignments.1,assignments.2,wider⟩,different,fun narrow => allocation (narrow deacon epistle wider)⟩

/-- IV.24. Isaiah 58:1 supplies a pattern of public proclamation. Isidore asserts the origin of the office from the prophets; the Master qualifies that historical assertion. The commission to raise the voice and the requirement of discernible speech leave an additional qualification in the reader. SCTA pl-l4d24c6-d1e120, pl-l4d24c6-d1e140, pl-l4d24c6-d1e155. -/
theorem the_prophetic_command_to_proclaim_supplies_a_pattern_for_readers_without_making_audibility_sufficient_for_the_office {Speaker : Type}
    (prophet lector novice : Speaker)
    (commissioned audible understands fit proclaims : Speaker → Prop)
    (isaiah : commissioned prophet)
    (raised : ∀ p, commissioned p → audible p)
    (message : ∀ p, commissioned p → proclaims p)
    (reader : commissioned lector)
    (voice : audible novice)
    (ignorance : ¬ understands novice)
    (qualification : ∀ p, fit p → understands p) :
    (audible prophet ∧ proclaims prophet ∧ audible lector ∧ proclaims lector) ∧ (audible novice ∧ ¬ fit novice) ∧ ¬ (∀ x, audible x → fit x) := by
  have deficient :=  entrusting_liturgical_reading_presupposes_understanding_as_well_as_utterance novice audible understands fit voice ignorance qualification
  exact ⟨⟨raised prophet isaiah,message prophet isaiah,raised lector reader,message lector reader⟩,deficient,fun rule => deficient.2 (rule novice deficient.1)⟩

/-- IV.24. The instruction to distinguish indicative and interrogative delivery has a concrete example in Isidore: two utterances with the same words can offer opposed answers about God as accuser in Romans 8:33. His required interpretation takes the question as expecting a negative reply. SCTA pl-l4d24c6-d1e140. -/
theorem the_readers_interrogative_delivery_of_pauls_words_does_not_assert_that_god_accuses_those_he_justifies {Delivery Words : Type}
    (question statement : Delivery)
    (pauline : Words)
    (words : Delivery → Words)
    (suppliesAffirmative faithful : Delivery → Prop)
    (accusesElect : Prop)
    (first : words question = pauline)
    (second : words statement = pauline)
    (negative : ¬ suppliesAffirmative question)
    (assertion : suppliesAffirmative statement)
    (intended : ¬ accusesElect)
    (sense : ∀ d, faithful d ↔ (suppliesAffirmative d ↔ accusesElect)) :
    (words question = words statement ∧ faithful question ∧ ¬ faithful statement) ∧ question ≠ statement ∧ ¬ (∀ x y, words x = words y → (faithful x ↔ faithful y)) := by
  have sameWords := first.trans second.symm
  have correct := (sense question).2 ⟨fun yes => (negative yes).elim,fun yes => (intended yes).elim⟩
  have incorrect : ¬ faithful statement := fun f => intended (((sense statement).1 f).1 assertion)
  refine ⟨⟨sameWords,correct,incorrect⟩,?_,?_⟩
  · intro same
    exact negative (same ▸ assertion)
  · intro all
    exact incorrect ((all question statement sameWords).1 correct)

/-- IV.24. The Master names catechumens and people with an unclean spirit in his description and ordination formula. Isidore’s longer ordination wording, also in the canonical collection, explicitly divides afflicted recipients by baptismal status. The formula’s two logical scopes can be tested on a catechumen outside that condition. SCTA pl-l4d24c7-d1e118, pl-l4d24c7-d1e124, pl-l4d24c7-d1e134. -/
theorem the_two_wordings_of_the_charge_to_exorcists_agree_about_the_afflicted_but_differ_in_how_they_name_catechumens {Recipient : Type}
    (baptizedCase noviceCase ordinary : Recipient)
    (afflicted baptized catechumen lombardFormula canonicalFormula : Recipient → Prop)
    (firstAffliction : afflicted baptizedCase)
    (firstState : baptized baptizedCase)
    (secondAffliction : afflicted noviceCase)
    (secondState : catechumen noviceCase)
    (testCase : catechumen ordinary)
    (noAffliction : ¬ afflicted ordinary)
    (short : ∀ p, lombardFormula p ↔ (afflicted p ∨ catechumen p))
    (long : ∀ p, canonicalFormula p ↔ (afflicted p ∧ (baptized p ∨ catechumen p))) :
    (lombardFormula baptizedCase ∧ canonicalFormula baptizedCase ∧ lombardFormula noviceCase ∧ canonicalFormula noviceCase) ∧ (lombardFormula ordinary ∧ ¬ canonicalFormula ordinary) ∧ (∀ p, canonicalFormula p → lombardFormula p) ∧ ¬ (∀ p, lombardFormula p → canonicalFormula p) := by
  have first := (long baptizedCase).2 ⟨firstAffliction,Or.inl firstState⟩
  have second := (long noviceCase).2 ⟨secondAffliction,Or.inr secondState⟩
  have inclusion : ∀ p, canonicalFormula p → lombardFormula p := fun p h => (short p).2 (Or.inl (((long p).1 h).1))
  have test := (short ordinary).2 (Or.inr testCase)
  have omitted : ¬ canonicalFormula ordinary := fun h => noAffliction (((long ordinary).1 h).1)
  exact ⟨⟨inclusion baptizedCase first,first,inclusion noviceCase second,second⟩,⟨test,omitted⟩,inclusion,fun reverse => omitted (reverse ordinary test)⟩

/-- IV.24. The fourfold classification uses archbishop for what the Master tentatively understands as primate. He says the metropolitan in it is what his own community calls archbishop. The provincial charge gives an independent way to identify the latter office. SCTA pl-l4d24c17-d1e134, pl-l4d24c17-d1e140. -/
theorem the_change_in_which_office_is_called_archbishop_leaves_the_metropolitans_provincial_charge_identifiable {Period Name Office Place : Type}
    (earlier contemporary : Period)
    (archbishop : Name)
    (primate metropolitan : Office)
    (province : Place)
    (denotes : Period → Name → Office)
    (inside : Place → Place → Prop)
    (entrusted oversees : Office → Place → Prop)
    (distinct : primate ≠ metropolitan)
    (oldUse : denotes earlier archbishop = primate)
    (currentUse : denotes contemporary archbishop = metropolitan)
    (commission : entrusted metropolitan province)
    (scope : ∀ b r p, entrusted b r → inside p r → oversees b p) :
    (earlier ≠ contemporary ∧ denotes earlier archbishop ≠ denotes contemporary archbishop) ∧ (∀ p, inside p province → oversees (denotes contemporary archbishop) p) ∧ ¬ (∀ t, denotes t archbishop = metropolitan) := by
  have care := provincial_care_gives_the_metropolitan_a_specified_scope_of_oversight metropolitan province inside entrusted oversees commission scope
  have two : denotes earlier archbishop ≠ denotes contemporary archbishop := fun h => distinct (oldUse.symm.trans (h.trans currentUse))
  exact ⟨⟨fun h => two (congrArg (fun t => denotes t archbishop) h),two⟩,fun p place => currentUse.symm ▸ care p place,fun all => distinct (oldUse.symm.trans (all earlier))⟩

/-- IV.24. The comparative primary case is Nicaea I canon 4 on a provincial episcopal appointment. When gathering the whole province is difficult, the consent in writing of absentees, gathering of at least three, and metropolitan ratification have different contributions to the procedure. SCTA pl-l4d24c17-d1e134. -/
theorem the_metropolitans_confirmation_does_not_replace_the_three_assembled_bishops_or_the_absentees_assent_in_nicaeas_exceptional_case {Case : Type}
    (presentCount : Case → Nat)
    (absentAssent ratified conforms : Case → Prop)
    (procedure : ∀ x, conforms x ↔ (3 ≤ presentCount x ∧ absentAssent x ∧ ratified x)) :
    (∀ x, ratified x → presentCount x < 3 → ¬ conforms x) ∧ (∀ x, 3 ≤ presentCount x → ratified x → (conforms x ↔ absentAssent x)) ∧ (∀ x, 3 ≤ presentCount x → absentAssent x → (conforms x ↔ ratified x)) := by
  constructor
  · intro x _ tooFew claims
    exact Nat.not_le_of_gt tooFew ((procedure x).mp claims).1
  · constructor
    · intro x quorum confirmation
      exact ⟨fun h => ((procedure x).mp h).2.1,fun h => (procedure x).mpr ⟨quorum,h,confirmation⟩⟩
    · intro x quorum letters
      exact ⟨fun h => ((procedure x).mp h).2.2,fun h => (procedure x).mpr ⟨quorum,letters,h⟩⟩

/-- IV.24. Isidore, Etymologies VII.12.15, and Gratian D.21 c.1 give the three possible senses of vates. A related example in the Master’s gloss on Titus distinguishes an accepted statement attributed to a Cretan poet from the authority of an Israelite prophet. Augustine supplies the fuller argument. SCTA pl-l4d24c18-d1e115. -/
theorem the_poets_testimony_can_be_accepted_under_a_local_prophetic_title_without_numbering_him_among_the_prophets_of_god {Person Saying : Type}
    (poet : Person)
    (line : Saying)
    (uttered endorsesAsTrue : Person → Saying → Prop)
    (apostle : Person)
    (calledLocalProphet prophetOfGod : Person → Prop)
    (trueSaying : Saying → Prop)
    (poem : uttered poet line)
    (titleGiven : calledLocalProphet poet)
    (acceptance : endorsesAsTrue apostle line)
    (veracity : ∀ s, endorsesAsTrue apostle s → trueSaying s)
    (classification : ¬ prophetOfGod poet) :
    (calledLocalProphet poet ∧ trueSaying line) ∧ (∃ p s, uttered p s ∧ trueSaying s ∧ ¬ prophetOfGod p) ∧ ¬ (∀ p, calledLocalProphet p → prophetOfGod p) ∧ ¬ (∀ p s, uttered p s → endorsesAsTrue apostle s → prophetOfGod p) := by
  have truth := veracity line acceptance
  exact ⟨⟨titleGiven,truth⟩,⟨poet,line,poem,truth,classification⟩,fun rank => classification (rank poet titleGiven),fun extend => classification (extend poet line poem acceptance)⟩

end Lombard
