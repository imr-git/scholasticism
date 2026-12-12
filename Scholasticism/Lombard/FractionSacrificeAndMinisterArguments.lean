import Scholasticism.Lombard.RealPresenceAndConversionArguments
namespace Lombard

/-- IV.12.1. An exhaustive restriction on substantial presence and the exclusion of inherence in Christ preclude an alternative substantial bearer. SCTA pl-l4d12c1-d1e115, pl-l4d12c3-d1e121. -/
theorem the_remaining_accidents_have_no_substantial_subject_among_the_substances_at_the_altar {Substance : Type}
    (body : Substance)
    (there bears : Substance → Prop)
    (available : ∀ x, bears x → there x)
    (onlySubstance : ∀ x, there x → x = body)
    (unaffected : ¬ bears body) :
    ¬ (∃ x, bears x) := by
  rintro ⟨subject, bearer⟩
  have same := onlySubstance subject (available subject bearer)
  exact unaffected (same ▸ bearer)

/-- IV.12.2–3. Incorruptibility excludes essential breaking and leaves the visible sacramental species as its subject. SCTA pl-l4d12c2-d1e115, pl-l4d12c2-d1e118, pl-l4d12c3-d1e121, pl-l4d12c3-d1e124, pl-l4d12c3-d1e140, pl-l4d12c3-d1e152, pl-l4d12c3-d1e158. -/
theorem a_true_breaking_of_the_species_leaves_the_incorruptible_body_undivided {Object : Type}
    (species body : Object)
    (broken incorruptible : Object → Prop)
    (fracture : broken species)
    (risen : incorruptible body)
    (integrity : ∀ x, incorruptible x → ¬ broken x) :
    broken species ∧ ¬ broken body ∧ species ≠ body := by
  have intact := integrity body risen
  refine ⟨fracture, intact, ?_⟩
  intro same
  exact intact (same ▸ fracture)

/-- IV.12.4–5. Distinct annual or daily memorials cannot be used to infer distinct historical oblations. SCTA pl-l4d12c4-d1e118, pl-l4d12c4-d1e121, pl-l4d12c5-d1e118, pl-l4d12c5-d1e121, pl-l4d12c5-d1e131, pl-l4d12c5-d1e139, pl-l4d12c5-d1e151, pl-l4d12c6-d1e127. -/
theorem repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations {Memorial Event : Type}
    (first second : Memorial)
    (cross : Event)
    (represents : Memorial → Event)
    (different : first ≠ second)
    (one : represents first = cross)
    (two : represents second = cross) :
    ¬ (∀ x y, represents x = represents y → x = y) := by
  intro count
  exact different (count first second (one.trans two.symm))

/-- IV.12.6. Continuing need for medicine and a sinful disposition do not imply that every reception supplies its intended benefit. SCTA pl-l4d12c4-d1e137, pl-l4d12c6-d1e146, pl-l4d12c6-d1e155. -/
theorem regular_need_for_spiritual_medicine_does_not_make_every_actual_reception_beneficial {Person : Type}
    (indisposed : Person)
    (needsMedicine obstinate benefits : Person → Prop)
    (need : needsMedicine indisposed)
    (attachment : obstinate indisposed)
    (obstacle : ∀ p, obstinate p → ¬ benefits p) :
    ¬ (∀ p, needsMedicine p → benefits p) := by
  intro all
  exact obstacle indisposed attachment (all indisposed need)

/-- IV.13.1. The explicit analogy with baptism in IV.5.1 carries the principal-agent argument over to ministers within the Church. SCTA pl-l4d13c1-d1e118, pl-l4d13c1-d1e121, pl-l4d13c1-d1e131. -/
theorem within_the_church_unequal_ministers_do_not_vary_the_sanctity_of_their_eucharistic_offering {Act Agent Quality : Type}
    (goodAct badAct : Act)
    (christ : Agent)
    (principal priest : Act → Agent)
    (sanctity : Act → Quality)
    (source : Agent → Quality)
    (inCommunion : Act → Prop)
    (firstMember : inCommunion goodAct)
    (secondMember : inCommunion badAct)
    (withinChurch : ∀ x, inCommunion x → principal x = christ)
    (unequal : priest goodAct ≠ priest badAct)
    (divineSource : ∀ a, sanctity a = source (principal a)) :
    sanctity goodAct = sanctity badAct ∧ priest goodAct ≠ priest badAct := by
  exact one_principal_gives_equal_sacramental_quality_through_unequal_ministers goodAct badAct christ principal priest sanctity source (withinChurch goodAct firstMember) (withinChurch badAct secondMember) unequal divineSource

/-- IV.13.1. A reported account of intention distinguishes the ecclesial act intended from a doctrinally exact understanding. SCTA pl-l4d13c1-d1e183. -/
theorem the_intention_to_perform_the_churchs_act_can_be_present_despite_a_defective_understanding {Priest : Type}
    (minister : Priest)
    (intendsAct understands sufficientIntention : Priest → Prop)
    (purpose : intendsAct minister)
    (error : ¬ understands minister)
    (reportedRule : ∀ p, intendsAct p → sufficientIntention p) :
    sufficientIntention minister ∧ ¬ (∀ p, sufficientIntention p → understands p) := by
  have intention := reportedRule minister purpose
  exact ⟨intention, fun all => error (all minister intention)⟩

/-- IV.13.2. Agreement in the words recited supplies no entailment to agreement in the intended sense. SCTA pl-l4d13c2-d1e118, pl-l4d13c2-d1e127. -/
theorem sharing_the_words_of_a_text_does_not_guarantee_sharing_their_intended_meaning {Reading Wording : Type}
    (faithful perverse : Reading)
    (words : Reading → Wording)
    (correct : Reading → Prop)
    (sameWords : words faithful = words perverse)
    (trueReading : correct faithful)
    (distortion : ¬ correct perverse) :
    ¬ (∀ x y, words x = words y → correct x → correct y) := by
  intro guarantee
  exact distortion (guarantee faithful perverse sameWords trueReading)

/-- IV.13. What the limiting argument assumes. SCTA pl-l4d13c1-d1e143, pl-l4d13c1-d1e173. -/
theorem the_restrictive_account_of_eucharistic_consecration_depends_on_angelic_attendance {Celebration : Type}
    (attempt : Celebration)
    (angelicAttendance trueCelebration : Celebration → Prop)
    (attendance : ∀ c, trueCelebration c → angelicAttendance c)
    (absent : ¬ angelicAttendance attempt) :
    ¬ trueCelebration attempt := by
  exact fun eucharist => absent (attendance attempt eucharist)

/-- IV.12. Lombard distinguishes the hidden premise of an argument to breaking of the body from his own account of the species. SCTA pl-l4d12c2-d1e115, pl-l4d12c2-d1e118, pl-l4d12c3-d1e121. -/
theorem the_objection_that_the_body_must_be_broken_requires_every_true_breaking_to_have_a_substantial_patient {Entity : Type}
    (species body : Entity)
    (substantial broken : Entity → Prop)
    (soleSubstance : ∀ x, substantial x → x = body)
    (incorruptible : ¬ broken body)
    (visible : broken species) :
    ¬ substantial species ∧ ¬ (∀ x, broken x → substantial x) := by
  have excluded : ¬ substantial species := fun h => incorruptible ((soleSubstance species h) ▸ visible)
  exact ⟨excluded, fun hidden => excluded (hidden species visible)⟩

/-- IV.12. The first school replies to the objection from deceptive spectacles by invoking the travelers’ perception of the risen Christ. SCTA pl-l4d12c2-d1e121, pl-l4d12c2-d1e125, pl-l4d12c2-d1e134. -/
theorem the_apparent_fraction_account_distinguishes_what_appears_from_the_judgment_that_would_be_false {Appearance : Type}
    (traveler fraction : Appearance)
    (presentsMoreThanActual affirmAsActual fallaciousJudgment : Appearance → Prop)
    (exampleCase : presentsMoreThanActual traveler)
    (noAssent : ¬ affirmAsActual traveler)
    (criterion : ∀ x, fallaciousJudgment x → affirmAsActual x)
    (dispute : presentsMoreThanActual fraction) :
    ¬ fallaciousJudgment traveler ∧ ¬ (∀ x, presentsMoreThanActual x → fallaciousJudgment x) ∧ presentsMoreThanActual fraction := by
  have clear : ¬ fallaciousJudgment traveler := fun error => noAssent (criterion traveler error)
  exact ⟨clear, fun identification => clear (identification traveler exampleCase), dispute⟩

/-- IV.12. Two further schools posit respectively division without a broken thing and essential bodily division; Lombard distinguishes both from division of the species. SCTA pl-l4d12c2-d1e137, pl-l4d12c3-d1e112, pl-l4d12c3-d1e115, pl-l4d12c3-d1e121. -/
theorem the_two_real_fraction_accounts_disagree_over_assigning_the_division_to_the_essential_body {Account : Type}
    (subjectless essential sacramental : Account)
    (realFraction bodyBroken speciesBroken : Account → Prop)
    (first : realFraction subjectless ∧ ¬ bodyBroken subjectless)
    (second : realFraction essential ∧ bodyBroken essential)
    (determination : realFraction sacramental ∧ speciesBroken sacramental ∧ ¬ bodyBroken sacramental) :
    subjectless ≠ essential ∧ essential ≠ sacramental ∧ (realFraction sacramental ∧ speciesBroken sacramental) := by
  exact ⟨fun same => first.2 (same ▸ second.2), fun same => determination.2.2 (same ▸ second.2), determination.1, determination.2.1⟩

/-- IV.12. Lombard construes the scope of truly handled differently from truly broken and crushed in the sacrament. SCTA pl-l4d12c3-d1e115, pl-l4d12c3-d1e121, pl-l4d12c3-d1e124, pl-l4d12c3-d1e152. -/
theorem berengars_description_of_handling_and_of_breaking_does_not_require_identical_subjects_of_all_the_predicates {Subject : Type}
    (body species : Subject)
    (trulyHandled trulyBroken : Subject → Prop)
    (handling : trulyHandled body)
    (incorruptibility : ¬ trulyBroken body)
    (fraction : trulyBroken species) :
    (∃ x, trulyHandled x ∧ ¬ trulyBroken x) ∧ (∃ x, trulyBroken x) ∧ body ≠ species := by
  exact ⟨⟨body, handling, incorruptibility⟩, ⟨species, fraction⟩, fun same => incorruptibility (same ▸ fraction)⟩

/-- IV.12. The Augustinian authority invokes Christ’s continuing life during reception. SCTA pl-l4d12c3-d1e131, pl-l4d12c3-d1e140. -/
theorem receiving_life_from_the_risen_christ_does_not_require_putting_him_to_death_again {Occasion : Type}
    (reception : Occasion)
    (eaten deathOfChrist givesLife : Occasion → Prop)
    (gift : eaten reception)
    (resurrection : ¬ deathOfChrist reception)
    (life : ∀ o, eaten o → givesLife o) :
    givesLife reception ∧ ¬ (∀ o, eaten o → deathOfChrist o) := by
  exact ⟨life reception gift, fun sacrificeAgain => resurrection (sacrificeAgain reception gift)⟩

/-- IV.12. Sergius gives the three portions different mystical meanings while the whole Christ is received in each. SCTA pl-l4d12c4-d1e112, pl-l4d12c4-d1e118. -/
theorem distinct_portions_can_have_distinct_figural_significations_while_each_has_the_whole_christ_as_its_referent {Portion Signification Body : Type}
    (dipped received remaining : Portion)
    (meaning : Portion → Signification)
    (risen pilgrim buried : Signification)
    (referent : Portion → Body)
    (christ : Body)
    (first : meaning dipped = risen)
    (second : meaning received = pilgrim)
    (third : meaning remaining = buried)
    (different : risen ≠ pilgrim)
    (whole : ∀ p, referent p = christ) :
    (meaning dipped ≠ meaning received ∧ referent dipped = referent received) ∧ (meaning remaining = buried ∧ referent remaining = christ) := by
  have distinct : meaning dipped ≠ meaning received := fun h => different (first.symm.trans (h.trans second))
  exact ⟨⟨distinct, (whole dipped).trans (whole received).symm⟩, third, whole remaining⟩

/-- IV.12. Ambrose expressly reasons from one body offered at many places to one sacrificial victim. SCTA pl-l4d12c5-d1e139, pl-l4d12c5-d1e151. -/
theorem distinct_altars_can_offer_one_victim_because_the_victim_is_identified_by_the_body_offered {Place Body Victim : Type}
    (first second : Place)
    (bodyAt : Place → Body)
    (oneBody : Body)
    (victimOf : Body → Victim)
    (sites : first ≠ second)
    (firstAltar : bodyAt first = oneBody)
    (secondAltar : bodyAt second = oneBody) :
    ∃ a b, a ≠ b ∧ victimOf (bodyAt a) = victimOf (bodyAt b) := by
  obtain ⟨a, b, separate, sameBody⟩ := the_number_of_consecrations_at_distinct_places_does_not_count_distinct_bodies first second bodyAt oneBody sites firstAltar secondAltar
  exact ⟨a, b, separate, congrArg victimOf sameBody⟩

/-- IV.12. The authority distinguishes recurring venial weakness from a settled intention to persist in sin. SCTA pl-l4d12c4-d1e137, pl-l4d12c6-d1e146, pl-l4d12c6-d1e155. -/
theorem the_counsel_to_communicate_on_sundays_is_qualified_by_the_condition_of_the_recipient {Person : Type}
    (penitent attached : Person)
    (dailyWeakness intendsSin graverFault penance readyForReception : Person → Prop)
    (ordinary : dailyWeakness penitent)
    (amendment : ¬ intendsSin penitent)
    (clear : ¬ graverFault penitent)
    (conversion : penance penitent)
    (qualified : ∀ p, dailyWeakness p → ¬ intendsSin p → ¬ graverFault p → penance p → readyForReception p)
    (persistence : intendsSin attached)
    (obstacle : ∀ p, intendsSin p → ¬ readyForReception p) :
    readyForReception penitent ∧ ¬ readyForReception attached ∧ penitent ≠ attached := by
  have ready := qualified penitent ordinary amendment clear conversion
  have barred := obstacle attached persistence
  exact ⟨ready, barred, fun same => barred (same ▸ ready)⟩

/-- IV.12. The daily need is located in the recipients while the offered sacrifice is treated as sufficient. SCTA pl-l4d12c4-d1e127, pl-l4d12c5-d1e139, pl-l4d12c6-d1e115, pl-l4d12c6-d1e118, pl-l4d12c6-d1e127. -/
theorem continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient {Occasion : Type}
    (first later : Occasion)
    (needsRemedy callsForReception : Occasion → Prop)
    (offeringDeficient : Prop)
    (distinct : first ≠ later)
    (earlier : needsRemedy first)
    (current : needsRemedy later)
    (medicine : ∀ o, needsRemedy o → callsForReception o)
    (sufficient : ¬ offeringDeficient) :
    (∃ a b, a ≠ b ∧ callsForReception a ∧ callsForReception b) ∧ ¬ offeringDeficient := by
  exact ⟨⟨first, later, distinct, medicine first earlier, medicine later current⟩, sufficient⟩

/-- IV.12. Augustine’s definition from sign and understood reality mediates between the fraction and the whole body present. SCTA pl-l4d12c3-d1e146, pl-l4d12c3-d1e152. -/
theorem the_visible_sign_can_be_known_under_a_sensible_description_without_the_body_being_seen_under_that_description {Object : Type}
    (sign body : Object)
    (seen understood :  Object → Prop)
    (visible : seen sign)
    (faith : understood body)
    (hidden : ¬ seen body) :
    sign ≠ body ∧ ¬ (∀ x, understood x → seen x) := by
  exact ⟨fun same => hidden (same ▸ visible), fun reduction => hidden (reduction body faith)⟩

/-- IV.13. The plural liturgical voice supplies an argument distinct from the one concerning angelic attendance. SCTA pl-l4d13c1-d1e140. -/
theorem the_plural_offering_restricts_a_severed_minister_only_on_the_premise_of_acting_in_the_person_of_the_church {Act : Type}
    (attempt other : Act)
    (canOffer speaksForChurch outside validOther : Act → Prop)
    (severed : outside attempt)
    (agency : ∀ a, canOffer a → speaksForChurch a)
    (exclusion : ∀ a, outside a → ¬ speaksForChurch a)
    (outsideOther : outside other)
    (otherSacrament : validOther other) :
    ¬ canOffer attempt ∧ ¬ (∀ a, outside a → ¬ validOther a) := by
  exact ⟨fun offered => exclusion attempt severed (agency attempt offered), fun general => general other outsideOther otherSacrament⟩

/-- IV.13. A second argument in the reported authority asks whether a ministerial blessing could defeat the divine judgment. SCTA pl-l4d13c1-d1e143, pl-l4d13c1-d1e164. -/
theorem the_strong_reading_of_malachis_curse_excludes_the_efficacy_of_the_blessing_under_dispute {Blessing : Type}
    (attempt : Blessing)
    (underThreat proclaimed effective : Blessing → Prop)
    (speech : proclaimed attempt)
    (included : underThreat attempt)
    (priority : ∀ b, underThreat b → ¬ effective b) :
    ¬ effective attempt ∧ ¬ (∀ b, proclaimed b → effective b) := by
  have defeated := priority attempt included
  exact ⟨defeated, fun general => defeated (general attempt speech)⟩

/-- IV.13. Gregory’s alternative glosses do not all supply Jerome’s unrestricted premise. SCTA pl-l4d13c1-d1e155, pl-l4d13c1-d1e164. -/
theorem a_gloss_restricting_malachis_threat_to_flattery_requires_a_further_premise_to_reach_other_blessings {Blessing : Type}
    (target other : Blessing)
    (flatters threatened : Blessing → Prop)
    (indulgent : flatters target)
    (restricted : ∀ b, threatened b ↔ flatters b)
    (differentCase : ¬ flatters other) :
    threatened target ∧ ¬ threatened other ∧ ¬ (∀ b, threatened b) := by
  have hit := (restricted target).2 indulgent
  have outside : ¬ threatened other := fun h => differentCase ((restricted other).1 h)
  exact ⟨hit, outside, fun all => outside (all other)⟩

/-- IV.13. Lombard requires form, order and intention before introducing the disputed case of a minister with defective belief. SCTA pl-l4d13c1-d1e177, pl-l4d13c1-d1e183. -/
theorem the_reported_account_of_intention_leaves_priestly_order_and_form_as_independent_requirements {Act : Type}
    (orderedAct layAttempt : Act)
    (correctForm hasOrders intendsAct understands actual : Act → Prop)
    (requirements : ∀ a, actual a → correctForm a ∧ hasOrders a ∧ intendsAct a)
    (caseOne : actual orderedAct)
    (mistake : ¬ understands orderedAct)
    (purpose : intendsAct layAttempt)
    (unordained : ¬ hasOrders layAttempt) :
    (correctForm orderedAct ∧ hasOrders orderedAct ∧ intendsAct orderedAct ∧ ¬ understands orderedAct) ∧ ¬ actual layAttempt ∧ ¬ (∀ a, intendsAct a → actual a) := by
  have particulars := requirements orderedAct caseOne
  have excluded : ¬ actual layAttempt := fun h => unordained (requirements layAttempt h).2.1
  exact ⟨⟨particulars.1, particulars.2.1, particulars.2.2, mistake⟩, excluded, fun alone => excluded (alone layAttempt purpose)⟩

/-- IV.13. The quotation extends the explanation from eucharistic consecration to baptism and chrism. SCTA pl-l4d13c1-d1e131. -/
theorem unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit {Act Agent Quality Merit : Type}
    (a b : Act)
    (spirit : Agent)
    (source minister : Act → Agent)
    (merit : Agent → Merit)
    (sanctity : Act → Quality)
    (sacredPower : Agent → Quality)
    (divineFirst : source a = spirit)
    (divineSecond : source b = spirit)
    (samePower : ∀ x, sanctity x = sacredPower (source x))
    (differentMerit : merit (minister a) ≠ merit (minister b)) :
    sanctity a = sanctity b ∧ ¬ (∀ x y, sanctity x = sanctity y → merit (minister x) = merit (minister y)) := by
  have differentMinisters : minister a ≠ minister b := fun h => differentMerit (congrArg merit h)
  have shared := one_principal_gives_equal_sacramental_quality_through_unequal_ministers
    a b spirit source minister sanctity sacredPower divineFirst divineSecond differentMinisters samePower
  exact ⟨shared.1, fun measure => differentMerit (measure a b shared.1)⟩

/-- IV.13. The maxim ascribed to Jerome has a concrete witness in the gloss on Hosea 2.16. The lemma states its reason for preferring a name without the competing idolatrous association. SCTA pl-l4d13c2-d1e134. -/
theorem a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol {Name : Type}
    (issi baali : Name)
    (canMeanHusband canRecallIdol permissibleInWorship : Name → Prop)
    (sound : canMeanHusband issi ∧ canMeanHusband baali)
    (contrast : ¬ canRecallIdol issi ∧ canRecallIdol baali)
    (permission : ∀ n, canMeanHusband n → ¬ canRecallIdol n → permissibleInWorship n)
    (avoidance : ∀ n, canRecallIdol n → ¬ permissibleInWorship n) :
    (permissibleInWorship issi ∧ ¬ permissibleInWorship baali) ∧ ¬ (∀ n, canMeanHusband n → permissibleInWorship n) := by
  have fitting := permission issi sound.1 contrast.1
  have unsuitable := avoidance baali contrast.2
  exact ⟨⟨fitting, unsuitable⟩, fun sufficient => unsuitable (sufficient baali sound.2)⟩

/-- IV.13. Hilary considers varying interpretations of the same sacred words. The gloss named under Jerome considers different possible effects of an expression which the speaker could use in a sound sense. SCTA pl-l4d13c2-d1e118, pl-l4d13c2-d1e127, pl-l4d13c2-d1e134. -/
theorem hilarys_warning_about_interpreters_and_the_hosea_gloss_about_utterance_concern_different_directions_of_error {Reading Name : Type}
    (faithful perverse : Reading)
    (words : Reading → Name)
    (correct : Reading → Prop)
    (issi baali : Name)
    (canMeanHusband canRecallIdol permissible : Name → Prop)
    (sameWords : words faithful = words perverse)
    (faithfulSense : correct faithful)
    (perverseSense : ¬ correct perverse)
    (marital : canMeanHusband issi ∧ canMeanHusband baali)
    (contrast : ¬ canRecallIdol issi ∧ canRecallIdol baali)
    (permission : ∀ n, canMeanHusband n → ¬ canRecallIdol n → permissible n)
    (avoidance : ∀ n, canRecallIdol n → ¬ permissible n) :
    ¬ (∀ x y, words x = words y → correct x → correct y) ∧ ¬ (∀ n, canMeanHusband n → permissible n) := by
  have interpretation := sharing_the_words_of_a_text_does_not_guarantee_sharing_their_intended_meaning faithful perverse words correct sameWords faithfulSense perverseSense
  have speech := a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol issi baali canMeanHusband canRecallIdol permissible marital contrast permission avoidance
  exact ⟨interpretation, speech.2⟩

/-- IV.13. The medieval reception distinguishes retracting a faulty expression while retaining sound intention from adhering to its erroneous sense. Albert makes this explicit in his commentary on this exact distinction. SCTA pl-l4d13c2-d1e134. -/
theorem an_utterance_that_admits_a_wrong_sense_can_be_corrected_without_abandoning_the_speakers_sound_intention {Speaker : Type}
    (amends persists : Speaker)
    (usedAmbiguity soundIntention retracts adheresToError erroneousSense mustAmend : Speaker → Prop)
    (cases : usedAmbiguity amends ∧ usedAmbiguity persists)
    (correction : soundIntention amends ∧ retracts amends)
    (adherence : adheresToError persists)
    (fault : ∀ p, adheresToError p → erroneousSense p)
    (intent : ∀ p, soundIntention p → ¬ erroneousSense p)
    (wording : ∀ p, usedAmbiguity p → mustAmend p) :
    (mustAmend amends ∧ retracts amends ∧ ¬ erroneousSense amends) ∧ (mustAmend persists ∧ erroneousSense persists) ∧ ¬ (∀ p, usedAmbiguity p → erroneousSense p) := by
  have sound := intent amends correction.1
  exact ⟨⟨wording amends cases.1, correction.2, sound⟩, ⟨wording persists cases.2, fault persists adherence⟩, fun conclusive => sound (conclusive amends cases.1)⟩

/-- IV.12. Augustine distinguishes the day of the historical event from the annually recurring day of celebration. Naming the latter after the former is compatible with the uniqueness of the death. SCTA pl-l4d12c5-d1e115, pl-l4d12c5-d1e121, pl-l4d12c5-d1e131. -/
theorem the_easter_day_can_take_the_name_of_the_day_it_represents_without_repeating_the_death {Day Name : Type}
    (feast original : Day)
    (designation : Day → Name)
    (represents : Day → Day → Prop)
    (bodilyDeathOn : Day → Prop)
    (different : feast ≠ original)
    (memorial : represents feast original)
    (naming : ∀ x y, represents x y → designation x = designation y)
    (once : ∀ t, bodilyDeathOn t ↔ t = original) :
    (designation feast = designation original ∧ feast ≠ original) ∧ (bodilyDeathOn original ∧ ¬ bodilyDeathOn feast) ∧ ¬ (∀ x y, designation x = designation y → x = y) := by
  have title := a_sign_can_take_its_objects_name_without_becoming_a_second_visible_body feast original designation represents different memorial naming
  exact ⟨title,⟨(once original).2 rfl,fun h => title.2 ((once feast).1 h)⟩,fun count => title.2 (count feast original title.1)⟩

/-- IV.12. Augustine distinguishes the faith of those hearing the Passion in the Easter commemoration from the disposition of those who derided the crucified Lord. SCTA pl-l4d12c5-d1e121. -/
theorem augustines_spectator_and_believer_can_be_moved_by_one_passion_under_different_responses {Person Event : Type}
    (believer mocker : Person)
    (passion : Event)
    (respondsTo : Person → Event → Prop)
    (believes mocks : Person → Prop)
    (memorial : respondsTo believer passion)
    (atCross : respondsTo mocker passion)
    (response : believes believer ∧ ¬ mocks believer)
    (derision : mocks mocker) :
    (respondsTo believer passion ∧ respondsTo mocker passion ∧ believer ≠ mocker) ∧ ¬ (∀ p q, respondsTo p passion → respondsTo q passion → (mocks p ↔ mocks q)) := by
  have noDerision := response.2
  exact ⟨⟨memorial,atCross,fun same => noDerision (same ▸ derision)⟩,fun sameness => noDerision ((sameness believer mocker memorial atCross).2 derision)⟩

/-- IV.12. Chrysostom tests the count of sacrifices using distinct sheep on successive days and then the one body whole at each place. The identity of the victim is the operative criterion in the comparison. SCTA pl-l4d12c5-d1e139. -/
theorem a_change_of_sheep_in_successive_offerings_and_the_identity_of_christs_offering_have_different_counts {Day Victim : Type}
    (today tomorrow : Day)
    (animal eucharistic : Day → Victim)
    (christ : Victim)
    (substitution : animal today ≠ animal tomorrow)
    (first : eucharistic today = christ)
    (second : eucharistic tomorrow = christ) :
    (today ≠ tomorrow ∧ animal today ≠ animal tomorrow) ∧ (eucharistic today = eucharistic tomorrow ∧ ¬ (∀ x y, eucharistic x = eucharistic y → x = y)) := by
  have days : today ≠ tomorrow := fun eq => substitution (congrArg animal eq)
  have memorials := repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations today tomorrow christ eucharistic days first second
  exact ⟨⟨days,substitution⟩,first.trans second.symm,memorials⟩

/-- IV.12. Chrysostom distinguishes intervals of reception from fitness to approach. The Master’s further authority makes a continuing intention to sin relevant even under an identical interval. SCTA pl-l4d12c5-d1e139, pl-l4d12c6-d1e146. -/
theorem shared_frequency_of_communion_does_not_determine_the_disposition_of_the_two_recipients {Recipient : Type}
    (pure unrepentant : Recipient)
    (receptions : Recipient → Nat)
    (contrite intendsToPersist permitted : Recipient → Prop)
    (sameCount : receptions pure = receptions unrepentant)
    (clean : contrite pure)
    (sincere : ¬ intendsToPersist pure)
    (persists : intendsToPersist unrepentant)
    (approach : ∀ p, contrite p → ¬ intendsToPersist p → permitted p)
    (boundary : ∀ p, intendsToPersist p → ¬ permitted p) :
    (permitted pure ∧ ¬ permitted unrepentant) ∧ ¬ (∀ x y, receptions x = receptions y → (permitted x ↔ permitted y)) := by
  have may := approach pure clean sincere
  have barred := boundary unrepentant persists
  exact ⟨⟨may,barred⟩,fun rule => barred ((rule pure unrepentant sameCount).1 may)⟩

/-- IV.12. The Master’s Pauline gloss identifies a second purpose of commemorating the Passion alongside the quotidian need for a remedy: renewing love in those who recall what Christ has done. SCTA pl-l4d12c5-d1e139, pl-l4d12c6-d1e115. -/
theorem the_two_ends_of_the_eucharistic_memorial_concern_the_present_recipient_and_the_same_once_offered_christ {Occasion : Type}
    (first later : Occasion)
    (needsRemedy callsForReception remembersPassion charityStrengthened : Occasion → Prop)
    (offeringDeficient : Prop)
    (distinct : first ≠ later)
    (earlier : needsRemedy first)
    (current : needsRemedy later)
    (medicine : ∀ t, needsRemedy t → callsForReception t)
    (sufficient : ¬ offeringDeficient)
    (recall : remembersPassion later)
    (love : ∀ t, remembersPassion t → charityStrengthened t) :
    ((∃ a b, a ≠ b ∧ callsForReception a ∧ callsForReception b) ∧ ¬ offeringDeficient) ∧ charityStrengthened later := by
  have remedy := continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient first later needsRemedy callsForReception offeringDeficient distinct earlier current medicine sufficient
  exact ⟨remedy,love later recall⟩

/-- IV.13. The scholastic excerpt under Augustine speaks of what is accomplished. Paschasius’s surviving chapter speaks of what is received from a better or worse priest and identifies the gift received with Christ’s body and blood when the ecclesial rite is celebrated. SCTA pl-l4d13c1-d1e121. -/
theorem the_equality_of_what_is_consecrated_extends_to_the_gift_offered_to_the_faithful_through_different_ministers {Act Agent Quality Merit : Type}
    (first second : Act)
    (spirit : Agent)
    (source minister : Act → Agent)
    (merit : Agent → Merit)
    (sanctity giftOffered : Act → Quality)
    (sacredPower : Agent → Quality)
    (divineFirst : source first = spirit)
    (divineSecond : source second = spirit)
    (samePower : ∀ x, sanctity x = sacredPower (source x))
    (differentMerit : merit (minister first) ≠ merit (minister second))
    (transmission : ∀ x, giftOffered x = sanctity x) :
    (sanctity first = sanctity second ∧ giftOffered first = giftOffered second) ∧ ¬ (∀ x y, giftOffered x = giftOffered y → merit (minister x) = merit (minister y)) := by
  have equal := unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit first second spirit source minister merit sanctity sacredPower divineFirst divineSecond samePower differentMerit
  have offered := (transmission first).trans (equal.1.trans (transmission second).symm)
  exact ⟨⟨equal.1,offered⟩,fun measure => differentMerit (measure first second offered)⟩

/-- IV.13. Isidore’s source explains the ministerial distinction with Paul’s planter and waterer. The divine giver of growth is distinct from the persons with these two outward tasks. SCTA pl-l4d13c1-d1e131. -/
theorem the_planter_and_the_one_who_waters_can_both_minister_without_being_the_principal_giver_of_growth {Agent : Type}
    (paul apollos god : Agent)
    (plants waters ministers givesGrowth : Agent → Prop)
    (planting : plants paul)
    (watering : waters apollos)
    (firstService : ∀ x, plants x → ministers x)
    (secondService : ∀ x, waters x → ministers x)
    (divine : givesGrowth god)
    (principal : ∀ x, givesGrowth x → x = god)
    (pauline : paul ≠ god)
    (apollonian : apollos ≠ god) :
    (ministers paul ∧ ministers apollos ∧ givesGrowth god) ∧ (¬ givesGrowth paul ∧ ¬ givesGrowth apollos) ∧ ¬ (∀ x, ministers x → givesGrowth x) := by
  have works := firstService paul planting
  have assists := secondService apollos watering
  have notPaul : ¬ givesGrowth paul := fun gives => pauline (principal paul gives)
  have notApollos : ¬ givesGrowth apollos := fun gives => apollonian (principal apollos gives)
  exact ⟨⟨works,assists,divine⟩,⟨notPaul,notApollos⟩,fun transfer => notPaul (transfer paul works)⟩

/-- IV.13. Isidore explains the name of sacrifice through mystical prayer and remembrance of the Passion; two distinct celebrations under that description can represent the same historical Passion. SCTA pl-l4d13c1-d1e131. -/
theorem naming_the_sacrifice_for_what_is_consecrated_in_memory_of_the_passion_preserves_one_historical_event {Act Event : Type}
    (first second : Act)
    (passion : Event)
    (represents : Act → Event)
    (consecrated calledSacrifice : Act → Prop)
    (distinct : first ≠ second)
    (firstMemory : represents first = passion)
    (secondMemory : represents second = passion)
    (prayer : consecrated first ∧ consecrated second)
    (useOfName : ∀ a, consecrated a → represents a = passion → calledSacrifice a) :
    (calledSacrifice first ∧ calledSacrifice second ∧ first ≠ second) ∧ (represents first = represents second) ∧ ¬ (∀ x y, represents x = represents y → x = y) := by
  have counting := repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations first second passion represents distinct firstMemory secondMemory
  exact ⟨⟨useOfName first prayer.1 firstMemory,useOfName second prayer.2 secondMemory,distinct⟩,firstMemory.trans secondMemory.symm,counting⟩

/-- IV.12. The fifth-Sunday preface locates the whole Christ in each of the distributed portions, then prays as those who receive the holy bread and chalice and become one body in Christ. Lombard quotes the middle clause under Jerome. SCTA pl-l4d12c3-d1e158. -/
theorem the_preface_joins_different_communicants_to_one_body_through_receiving_one_undiminished_christ_in_their_distinct_portions {Person Portion Body : Type}
    (first second : Person)
    (left right : Portion)
    (christ assembly : Body)
    (receives : Person → Portion)
    (wholeAt : Portion → Body)
    (joins : Person → Body → Prop)
    (praysWithAssembly : Person → Prop)
    (assign : receives first = left ∧ receives second = right)
    (division : left ≠ right)
    (presence : wholeAt left = christ ∧ wholeAt right = christ)
    (speakers : praysWithAssembly first ∧ praysWithAssembly second)
    (communion : ∀ p, praysWithAssembly p → wholeAt (receives p) = christ → joins p assembly) :
    (∃ x y, x ≠ y ∧ wholeAt x = wholeAt y) ∧ (first ≠ second ∧ joins first assembly ∧ joins second assembly) ∧ wholeAt (receives first) = wholeAt (receives second) := by
  have portions := whole_presence_is_shared_by_distinct_portions left right christ wholeAt division presence.1 presence.2
  have firstWhole := (congrArg wholeAt assign.1).trans presence.1
  have secondWhole := (congrArg wholeAt assign.2).trans presence.2
  have different : first ≠ second := fun eq => division (assign.1.symm.trans ((congrArg receives eq).trans assign.2))
  exact ⟨portions,⟨different,communion first speakers.1 firstWhole,communion second speakers.2 secondWhole⟩,firstWhole.trans secondWhole.symm⟩

/-- IV.12. The quoted receivers and actual portions do not by their wording settle the separate question whether whole presence holds throughout every possible subdivision of an unbroken host. SCTA pl-l4d12c3-d1e158. -/
theorem testimony_about_actual_distributed_portions_requires_a_further_premise_to_reach_every_merely_possible_subdivision {Portion : Type}
    (wholeHost potential : Portion)
    (actual possible : Portion → Prop)
    (leftReading rightReading : Portion → Prop)
    (given : actual wholeHost)
    (included : ∀ x, actual x → possible x)
    (potentialOnly : possible potential ∧ ¬ actual potential)
    (first : ∀ x, possible x → leftReading x)
    (second : ∀ x, rightReading x ↔ actual x) :
    (∀ x, actual x → leftReading x ∧ rightReading x) ∧ (possible potential ∧ leftReading potential ∧ ¬ rightReading potential) ∧ wholeHost ≠ potential := by
  have actualOnly : ¬ rightReading potential := fun h => potentialOnly.2 ((second potential).1 h)
  exact ⟨fun x ax => ⟨first x (included x ax),(second x).2 ax⟩,⟨potentialOnly.1,first potential potentialOnly.1,actualOnly⟩,fun eq => potentialOnly.2 (eq ▸ given)⟩

/-- IV.12. Augustine Tractate 26.11 relates daily faults, actual forgiveness of debtors, and truth in reciting the petition before communion. He distinguishes speaking a lie to God from deceiving God. SCTA pl-l4d12c4-d1e137. -/
theorem the_debtors_petition_states_a_condition_for_the_recipients_confidence_which_saying_the_words_alone_does_not_fulfil {Person : Type}
    (merciful withholding : Person)
    (prays forgives speaksTruly freeOfMortal secure deceivesGod : Person → Prop)
    (petitions : prays merciful ∧ prays withholding)
    (forgivesDebt : forgives merciful)
    (unforgiving : ¬ forgives withholding)
    (daily : freeOfMortal merciful)
    (words : ∀ p, prays p → (speaksTruly p ↔ forgives p))
    (confidence : ∀ p, freeOfMortal p → forgives p → secure p)
    (knows : ∀ p, ¬ deceivesGod p) :
    (speaksTruly merciful ∧ secure merciful) ∧ (prays withholding ∧ ¬ speaksTruly withholding ∧ ¬ deceivesGod withholding) ∧ ¬ (∀ p, prays p → forgives p) := by
  have truthful := ((words merciful petitions.1).2 forgivesDebt)
  have falseClaim : ¬ speaksTruly withholding := fun h => unforgiving ((words withholding petitions.2).1 h)
  exact ⟨⟨truthful,confidence merciful daily forgivesDebt⟩,⟨petitions.2,falseClaim,knows withholding⟩,fun rule => unforgiving (rule withholding petitions.2)⟩

/-- IV.12. The rule transmitted by Ambrosiaster concerns one who celebrates differently from the institution, while the Master separately adds the approach of a recipient in mortal sin. SCTA pl-l4d12c4-d1e137. -/
theorem ritual_departure_from_the_institution_and_a_recipients_mortal_fault_supply_different_grounds_for_unworthy_approach {Person : Type}
    (minister communicant : Person)
    (departsFromRite hasMortalFault unworthy : Person → Prop)
    (failure : departsFromRite minister)
    (ritual : ∀ p, departsFromRite p → unworthy p)
    (caseOfConscience : hasMortalFault communicant ∧ ¬ departsFromRite communicant)
    (moral : ∀ p, hasMortalFault p → unworthy p) :
    (unworthy minister ∧ unworthy communicant) ∧ minister ≠ communicant ∧ ¬ (∀ p, unworthy p → departsFromRite p) := by
  have fault := moral communicant caseOfConscience.1
  exact ⟨⟨ritual minister failure,fault⟩,fun eq => caseOfConscience.2 (eq ▸ failure),fun rule => caseOfConscience.2 (rule communicant fault)⟩

/-- IV.12. The passage on daily and weekly communion attributed to Augustine attaches the comparative burden to actual reception with continuing commitment to sin. The case of repentance is qualified by the absence of the stated grave obstacle. SCTA pl-l4d12c6-d1e146. -/
theorem persevering_intent_at_reception_increases_the_burden_while_a_penitents_existing_weakness_can_coexist_with_readiness {Person : Type}
    (penitent attached : Person)
    (dailyWeakness intendsSin mortalFault makesSatisfaction readyForReception receives burdensMoreThanPurifies : Person → Prop)
    (weak : dailyWeakness penitent)
    (amendment : ¬ intendsSin penitent)
    (clear : ¬ mortalFault penitent)
    (penance : makesSatisfaction penitent)
    (counsel : ∀ p, dailyWeakness p → ¬ intendsSin p → ¬ mortalFault p → makesSatisfaction p → readyForReception p)
    (attachment : intendsSin attached)
    (obstacle : ∀ p, intendsSin p → ¬ readyForReception p)
    (communion : receives attached)
    (effect : ∀ p, receives p → intendsSin p → burdensMoreThanPurifies p) :
    readyForReception penitent ∧ ¬ readyForReception attached ∧ burdensMoreThanPurifies attached ∧ penitent ≠ attached := by
  have qualified := the_counsel_to_communicate_on_sundays_is_qualified_by_the_condition_of_the_recipient penitent attached dailyWeakness intendsSin mortalFault makesSatisfaction readyForReception weak amendment clear penance counsel attachment obstacle
  exact ⟨qualified.1,qualified.2.1,effect attached communion attachment,qualified.2.2⟩

/-- IV.12. In Turner the counsel requires the absence of the disposition to sin. In the following clause the remaining will to sin supplies a reason that sacramental reception aggravates. The different textual constructions can be compared without reversing either judgment. SCTA pl-l4d12c6-d1e146. -/
theorem the_sunday_counsel_and_the_warning_about_remaining_intent_govern_different_cases_in_the_two_forms_of_gennadiuss_text {Person : Type}
    (freeFromAttachment attached : Person)
    (persists eligibleOnSundays receives burdened : Person → Prop)
    (negative : ¬ persists freeFromAttachment)
    (positive : persists attached)
    (invitation : ∀ p, ¬ persists p → eligibleOnSundays p)
    (qualification : ∀ p, eligibleOnSundays p → ¬ persists p)
    (actual : receives attached)
    (warning : ∀ p, persists p → receives p → burdened p) :
    (eligibleOnSundays freeFromAttachment ∧ ¬ eligibleOnSundays attached ∧ burdened attached) ∧ ¬ (∀ p, receives p → eligibleOnSundays p) := by
  have ineligible : ¬ eligibleOnSundays attached := fun h => qualification attached h positive
  exact ⟨⟨invitation freeFromAttachment negative,ineligible,warning attached positive actual⟩,fun universal => ineligible (universal attached actual)⟩

/-- IV.12. The three annual feasts with an express impediment are followed by the demand for all to communicate; the Pseudo-Isidorian rubric of the latter addresses ministers serving at the altar. SCTA pl-l4d12c6-d1e155. -/
theorem the_rule_for_ministers_at_the_altar_does_not_by_itself_impose_communion_at_every_consecration_upon_every_lay_recipient {Person Occasion : Type}
    (minister lay : Person)
    (consecration : Occasion)
    (serves : Person → Occasion → Prop)
    (coversMinister : Person → Occasion → Prop)
    (impeded annualNorm : Person → Prop)
    (ministers : ∀ p e, coversMinister p e ↔ serves p e)
    (service : serves minister consecration)
    (outside : ¬ serves lay consecration)
    (unimpeded : ¬ impeded lay)
    (feasts : ∀ p, ¬ impeded p → annualNorm p) :
    (coversMinister minister consecration ∧ ¬ coversMinister lay consecration ∧ annualNorm lay) ∧ ¬ (∀ p, annualNorm p → coversMinister p consecration) := by
  have layOutside : ¬ coversMinister lay consecration := fun h => outside ((ministers lay consecration).1 h)
  have calendar := feasts lay unimpeded
  exact ⟨⟨(ministers minister consecration).2 service,layOutside,calendar⟩,fun broaden => layOutside (broaden lay calendar)⟩

/-- IV.12. Paschasius explains the repeated offering after baptism by the continued weakness in which new daily faults arise. The historical Passion is sufficient. Lombard cites the former part of the argument under Augustine. SCTA pl-l4d12c6-d1e127. -/
theorem the_remission_of_earlier_sins_in_baptism_is_compatible_with_the_need_for_a_remedy_against_later_daily_faults {Occasion Fault : Type}
    (first later : Occasion)
    (oldFault newFault : Fault)
    (atBaptism pardoned : Fault → Prop)
    (incurs : Occasion → Fault → Prop)
    (needsRemedy callsForReception : Occasion → Prop)
    (offeringDeficient : Prop)
    (forgiven : ∀ f, atBaptism f → pardoned f)
    (prior : atBaptism oldFault)
    (newer : ¬ atBaptism newFault)
    (laterFault : incurs later newFault)
    (ailment : ∀ t f, incurs t f → needsRemedy t)
    (priorNeed : needsRemedy first)
    (days : first ≠ later)
    (remedy : ∀ t, needsRemedy t → callsForReception t)
    (sufficient : ¬ offeringDeficient) :
    (pardoned oldFault ∧ oldFault ≠ newFault ∧ needsRemedy later) ∧ (∃ x y, x ≠ y ∧ callsForReception x ∧ callsForReception y) ∧ ¬ offeringDeficient := by
  have need := ailment later newFault laterFault
  have many := continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient first later needsRemedy callsForReception offeringDeficient days priorNeed need remedy sufficient
  have different : oldFault ≠ newFault := fun same => newer (same ▸ prior)
  exact ⟨⟨forgiven oldFault prior,different,need⟩,many⟩

/-- IV.12. The Mass commentary says the communicant truly receives Christ and that he remains living and whole. The two predicates allow repeated reception without a corresponding series of physical deaths. SCTA pl-l4d12c6-d1e127. -/
theorem receiving_the_same_living_body_on_two_days_does_not_consume_it_in_the_sense_of_ending_its_life {Occasion Body : Type}
    (first later : Occasion)
    (christ : Body)
    (received : Occasion → Body)
    (livingAfter : Occasion → Body → Prop)
    (naturallyDestroyedBy : Body → Occasion → Prop)
    (days : first ≠ later)
    (firstGift : received first = christ)
    (laterGift : received later = christ)
    (endures : livingAfter first christ ∧ livingAfter later christ)
    (death : ∀ b t, naturallyDestroyedBy b t → ¬ livingAfter t b) :
    (first ≠ later ∧ received first = received later) ∧ (¬ naturallyDestroyedBy christ first ∧ ¬ naturallyDestroyedBy christ later) ∧ ¬ (∀ t, naturallyDestroyedBy (received t) t) := by
  have firstAlive : ¬ naturallyDestroyedBy christ first := fun destroys => death christ first destroys endures.1
  have laterAlive : ¬ naturallyDestroyedBy christ later := fun destroys => death christ later destroys endures.2
  exact ⟨⟨days,firstGift.trans laterGift.symm⟩,⟨firstAlive,laterAlive⟩,fun everyReception => firstAlive (firstGift ▸ everyReception first)⟩

/-- IV.12. The name mystery of faith refers to believing where salvation lies. The Mass exposition distinguishes what is perceptible from what is understood and grounds true presence in the institution. The Master changes the order of its adjacent sentences. SCTA pl-l4d12c6-d1e140. -/
theorem the_fraction_of_what_is_seen_does_not_divide_the_living_reality_apprehended_by_faith_in_the_mass_commentary {Object : Type}
    (appearance body : Object)
    (broken incorruptible seen confessedAsSalvific : Object → Prop)
    (fraction : broken appearance)
    (risen : incorruptible body)
    (integrity : ∀ x, incorruptible x → ¬ broken x)
    (sight : seen appearance)
    (faith : confessedAsSalvific body) :
    (seen appearance ∧ broken appearance ∧ appearance ≠ body) ∧ (confessedAsSalvific body ∧ ¬ broken body) ∧ ¬ (∀ x, confessedAsSalvific x → broken x) := by
  have difference := a_true_breaking_of_the_species_leaves_the_incorruptible_body_undivided appearance body broken incorruptible fraction risen integrity
  exact ⟨⟨sight,difference.1,difference.2.2⟩,⟨faith,difference.2.1⟩,fun divide => difference.2.1 (divide body faith)⟩

/-- IV.13. Lombard frames two questions, first whether mistaken belief prevents intention, second whether the absence of intention prevents consecration. The reported reply allows an intention of the ecclesial act even when the effect is not accurately understood. SCTA pl-l4d13c1-d1e180, pl-l4d13c1-d1e183. -/
theorem failure_to_intend_the_effect_as_correctly_believed_and_the_complete_absence_of_intention_receive_different_answers {Act : Type}
    (mistaken empty : Act)
    (intendsAct understands sufficient actual : Act → Prop)
    (practice : intendsAct mistaken)
    (error : ¬ understands mistaken)
    (reported : ∀ x, intendsAct x → sufficient x)
    (noIntention : ¬ sufficient empty)
    (requiresIntent : ∀ x, actual x → sufficient x) :
    (sufficient mistaken ∧ ¬ understands mistaken) ∧ ¬ actual empty ∧ ¬ (∀ x, ¬ understands x → ¬ sufficient x) := by
  have first := the_intention_to_perform_the_churchs_act_can_be_present_despite_a_defective_understanding mistaken intendsAct understands sufficient practice error reported
  exact ⟨⟨first.1,error⟩,fun confected => noIntention (requiresIntent empty confected),fun disqualify => disqualify mistaken error first.1⟩

/-- IV.13. The Master offers a possible denial that the animal takes Christ’s body, despite what appears, then asks what the mouse eats and leaves its identification to God. Excluding one referent does not specify a replacement. SCTA pl-l4d13c1-d1e186. -/
theorem the_appearance_of_the_mouse_eating_does_not_identify_what_was_eaten_in_the_masters_reservation {Answer Food Observation : Type}
    (first second : Answer)
    (body : Food)
    (food : Answer → Food)
    (observation : Answer → Observation)
    (appearance : observation first = observation second)
    (excluded : food first ≠ body ∧ food second ≠ body)
    (different : food first ≠ food second) :
    (food first ≠ body ∧ food second ≠ body) ∧ first ≠ second ∧ ¬ (∀ x y, observation x = observation y → food x = food y) := by
  have possibilities : first ≠ second := fun same => different (congrArg food same)
  exact ⟨excluded,possibilities,fun determines => different (determines first second appearance)⟩

/-- IV.13. In the reply to the explicit quotation of the Master, Aquinas allows his words to deny proper sacramental reception or to report the opinion that the body ceases to be present. The alternatives differ about bodily presence under the species. SCTA pl-l4d13c1-d1e186. -/
theorem aquinas_allows_two_readings_of_lombards_denial_which_agree_on_sacramental_use_and_differ_on_presence {Reading : Type}
    (properOnly departure : Reading)
    (takesSpecies receivesAsSacrament bodyRemains : Reading → Prop)
    (contact : takesSpecies properOnly ∧ takesSpecies departure)
    (lack : ¬ receivesAsSacrament properOnly ∧ ¬ receivesAsSacrament departure)
    (difference : bodyRemains properOnly ∧ ¬ bodyRemains departure) :
    (takesSpecies properOnly ∧ ¬ receivesAsSacrament properOnly ∧ bodyRemains properOnly) ∧ (takesSpecies departure ∧ ¬ receivesAsSacrament departure ∧ ¬ bodyRemains departure) ∧ properOnly ≠ departure ∧ ¬ (∀ r, ¬ receivesAsSacrament r → ¬ bodyRemains r) := by
  have distinct : properOnly ≠ departure := fun same => difference.2 (same ▸ difference.1)
  exact ⟨⟨contact.1,lack.1,difference.1⟩,⟨contact.2,lack.2,difference.2⟩,distinct,fun infer => infer properOnly lack.1 difference.1⟩

/-- IV.13. The reason offered for departure requires the end of possible human use and a principle making this sufficient for cessation. In his commentary Aquinas attacks both steps. These are his arguments about the disputed account, not new premises supplied by Lombard. SCTA pl-l4d13c1-d1e186. -/
theorem the_possible_recovery_of_the_species_and_the_distinction_between_use_and_existence_answer_two_premises_of_the_departure_account {Case : Type}
    (recoverable unavailable : Case)
    (swallowed canStillUse existsHere : Case → Prop)
    (recovery : swallowed recoverable ∧ canStillUse recoverable)
    (independent : ¬ canStillUse unavailable ∧ existsHere unavailable) :
    ¬ (∀ x, swallowed x → ¬ canStillUse x) ∧ ¬ (∀ x, ¬ canStillUse x → ¬ existsHere x) ∧ recoverable ≠ unavailable := by
  have cases : recoverable ≠ unavailable := fun same => independent.1 (same ▸ recovery.2)
  exact ⟨fun h => h recoverable recovery.1 recovery.2,fun h => h unavailable independent.1 independent.2,cases⟩

/-- IV.13. The Pauline gloss conjectures either nothing was eaten or bread substance was restored under its species. The Sentences leaves the positive answer to God. The two answers can account for the same appearance without either identifying the object as Christ’s body. SCTA pl-l4d13c1-d1e186. -/
theorem the_two_conjectures_in_the_pauline_gloss_agree_with_the_exclusion_of_christs_body_and_disagree_about_whether_anything_was_eaten {Account Outcome Observation : Type}
    (empty restored : Account)
    (nothing bread body : Outcome)
    (food : Account → Outcome)
    (visible : Account → Observation)
    (something : Outcome → Prop)
    (first : food empty = nothing)
    (second : food restored = bread)
    (negative : ¬ something nothing)
    (positive : something bread)
    (christ : something body)
    (breadIsDistinct : bread ≠ body)
    (sameSight : visible empty = visible restored) :
    (food empty ≠ body ∧ food restored ≠ body) ∧ (¬ something (food empty) ∧ something (food restored)) ∧ empty ≠ restored ∧ ¬ (∀ x y, visible x = visible y → food x = food y) := by
  have noFood : ¬ something (food empty) := first ▸ negative
  have breadEaten : something (food restored) := second ▸ positive
  have notBody : food empty ≠ body := fun eq => noFood (eq ▸ christ)
  have distinct : food empty ≠ food restored := fun eq => noFood (eq ▸ breadEaten)
  have readings := the_appearance_of_the_mouse_eating_does_not_identify_what_was_eaten_in_the_masters_reservation empty restored body food visible sameSight ⟨notBody,second ▸ breadIsDistinct⟩ distinct
  exact ⟨readings.1,⟨noFood,breadEaten⟩,readings.2⟩

/-- IV.12. The received rubric interprets the portion in the cup as the risen body, while the other reading in Innocent applies the cup of suffering to those still undergoing the Passion’s trials. The referent of sacramental reception is constant under both. SCTA pl-l4d12c4-d1e112. -/
theorem the_two_readings_of_the_portion_in_the_cup_differ_about_its_mystical_meaning_while_preserving_its_sacramental_referent {Portion Meaning Body : Type}
    (dipped eaten reserved : Portion)
    (first second : Portion → Meaning)
    (risen pilgrim departed : Meaning)
    (received : Portion → Body)
    (christ : Body)
    (cup : first dipped = risen)
    (earth : first eaten = pilgrim)
    (grave : first reserved = departed)
    (states : risen ≠ pilgrim)
    (whole : ∀ p, received p = christ)
    (undergoing : second dipped = pilgrim) :
    (first dipped ≠ second dipped ∧ first dipped ≠ first eaten) ∧ (received dipped = received eaten ∧ received reserved = christ) ∧ ¬ (∀ p, first p = second p) := by
  have distinct := distinct_portions_can_have_distinct_figural_significations_while_each_has_the_whole_christ_as_its_referent dipped eaten reserved first risen pilgrim departed received christ cup earth grave states whole
  have swap : first dipped ≠ second dipped := fun eq => states (cup.symm.trans (eq.trans undergoing))
  exact ⟨⟨swap,distinct.1.1⟩,⟨distinct.1.2,distinct.2.2⟩,fun agree => swap (agree dipped)⟩

/-- IV.12. The words of institution specify what is to be remembered. Lombard then adduces liberation through Christ’s death as the reason for the obligation of those who receive. The two meals carry that same directed obligation without doubling the historical redemptive act. SCTA pl-l4d12c4-d1e121, pl-l4d12c4-d1e127. -/
theorem the_benefit_received_from_the_one_death_and_the_command_of_remembrance_explain_the_obligation_at_distinct_meals {Person Meal Event : Type}
    (recipient : Person)
    (earlier later : Meal)
    (cross : Event)
    (receives : Person → Meal → Prop)
    (memorial : Meal → Event)
    (liberates : Event → Person → Prop)
    (oughtRemember : Person → Meal → Event → Prop)
    (first : receives recipient earlier)
    (second : receives recipient later)
    (different : earlier ≠ later)
    (institution : memorial earlier = cross ∧ memorial later = cross)
    (redemption : liberates cross recipient)
    (obligation : ∀ p m e, receives p m → memorial m = e → liberates e p → oughtRemember p m e) :
    (oughtRemember recipient earlier cross ∧ oughtRemember recipient later cross) ∧ ¬ (∀ x y, memorial x = memorial y → x = y) := by
  have freq := repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations earlier later cross memorial different institution.1 institution.2
  exact ⟨⟨obligation recipient earlier cross first institution.1 redemption,obligation recipient later cross second institution.2 redemption⟩,freq⟩

/-- IV.12. Augustine distinguishes nourishing a recipient from exhausting the food, as well as reception from a renewed death of the giver. His sermon expressly invites the hearer to consider a later meal. For any finite succession of receptions with the stated preservation, the original availability persists. SCTA pl-l4d12c3-d1e131. -/
theorem the_life_giving_food_in_augustines_sermon_can_be_received_repeatedly_without_diminishing_what_remains_to_be_received
    (receives givesLife deathOfChrist : Nat → Prop)
    (available : Nat → Nat)
    (firstAvailable : 0 < available 0)
    (meals : ∀ n, receives n)
    (nourishment : ∀ n, receives n → givesLife n)
    (risen : ∀ n, ¬ deathOfChrist n)
    (preserved : ∀ n, receives n → available (n + 1) = available n) :
    (∀ n, available n = available 0 ∧ 0 < available n ∧ givesLife n) ∧ ¬ (∀ n, receives n → deathOfChrist n) := by
  have amount : ∀ n, available n = available 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n previous => exact (preserved n (meals n)).trans previous
  have beginning := receiving_life_from_the_risen_christ_does_not_require_putting_him_to_death_again 0 receives deathOfChrist givesLife (meals 0) (risen 0) nourishment
  exact ⟨fun n => ⟨amount n,(amount n).symm ▸ firstAvailable,nourishment n (meals n)⟩,beginning.2⟩

end Lombard
