import Scholasticism.Lombard.BaptismalFormAndReceptionArguments
namespace Lombard

/-- IV.5.1–2. Sacramental equality follows by identity of principal amid inequality of ministers. SCTA pl-l4d5c1-d1e115, pl-l4d5c1-d1e121, pl-l4d5c1-d1e137, pl-l4d5c1-d1e143, pl-l4d5c1-d1e149, pl-l4d5c1-d1e155, pl-l4d5c1-d1e161, pl-l4d5c1-d1e174, pl-l4d5c1-d1e180, pl-l4d5c2-d1e112, pl-l4d5c2-d1e115, pl-l4d5c2-d1e127. -/
theorem one_principal_gives_equal_sacramental_quality_through_unequal_ministers {Act Agent Quality : Type}
    (firstAct secondAct : Act)
    (christ : Agent)
    (principal minister : Act → Agent)
    (sacramental : Act → Quality)
    (sourceQuality : Agent → Quality)
    (one : principal firstAct = christ)
    (two : principal secondAct = christ)
    (unequal : minister firstAct ≠ minister secondAct)
    (derivation : ∀ a, sacramental a = sourceQuality (principal a)) :
    sacramental firstAct = sacramental secondAct ∧ minister firstAct ≠ minister secondAct := by
  constructor
  · rw [derivation firstAct, derivation secondAct, one, two]
  · exact unequal

/-- IV.5.3. A hypothetical created subordinate power remains distinct from divine power and confers no independent authorship. SCTA pl-l4d5c3-d1e115, pl-l4d5c3-d1e118, pl-l4d5c3-d1e121, pl-l4d5c3-d1e125. -/
theorem a_created_ministerial_capacity_to_cleanse_does_not_require_identity_with_the_divine_power {Power : Type}
    (delegated divine : Power)
    (created subordinate independent : Power → Prop)
    (creaturely : created delegated)
    (instrumental : subordinate delegated)
    (uncreated : ¬ created divine)
    (dependence : ∀ x, subordinate x → ¬ independent x) :
    delegated ≠ divine ∧ ¬ independent delegated := by
  refine ⟨?_, dependence delegated instrumental⟩
  intro same
  exact uncreated (same ▸ creaturely)

/-- IV.6.2. A recipient with the baptismal character can require reconciliation while being excluded from repeated baptism. SCTA pl-l4d6c2-d1e115, pl-l4d6c2-d1e118, pl-l4d6c2-d1e121, pl-l4d6c2-d1e131, pl-l4d6c2-d1e140, pl-l4d6c2-d1e146, pl-l4d6c2-d1e149, pl-l4d6c2-d1e155, pl-l4d6c2-d1e159. -/
theorem a_valid_rite_precludes_rebaptism_even_where_reconciliation_is_still_required {Person : Type}
    (returning : Person)
    (christForm valid alienated reconcile baptizeAgain : Person → Prop)
    (form : christForm returning)
    (separated : alienated returning)
    (effect : ∀ p, christForm p → valid p)
    (oneBaptism : ∀ p, valid p → ¬ baptizeAgain p)
    (returnRule : ∀ p, alienated p → reconcile p) :
    valid returning ∧ reconcile returning ∧ ¬ baptizeAgain returning := by
  have sacrament := effect returning form
  exact ⟨sacrament, returnRule returning separated, oneBaptism returning sacrament⟩

/-- IV.6.3. An exceptional work of grace before birth distinguishes sanctification from baptismal administration. SCTA pl-l4d6c3-d1e121, pl-l4d6c3-d1e124, pl-l4d6c3-d1e131, pl-l4d6c3-d1e140, pl-l4d6c3-d1e149, pl-l4d6c3-d1e161, pl-l4d6c3-d1e167. -/
theorem exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism {Person : Type}
    (prophet : Person)
    (born baptized sanctified : Person → Prop)
    (unborn : ¬ born prophet)
    (grace : sanctified prophet)
    (priorBirth : ∀ p, baptized p → born p) :
    sanctified prophet ∧ ¬ baptized prophet := by
  exact ⟨grace, fun h => unborn (priorBirth prophet h)⟩

/-- IV.6.4–5. A sponsor’s motive and a celebrant’s intention have distinct bearers and conditions. SCTA pl-l4d6c5-d1e127, pl-l4d6c5-d1e131. -/
theorem a_sponsors_mistaken_motive_does_not_imply_absence_of_the_ministers_intention {Case : Type}
    (infantRite : Case)
    (wrongMotive ministerIntends preserved baptizes : Case → Prop)
    (sponsor : wrongMotive infantRite)
    (intention : ministerIntends infantRite)
    (rite : preserved infantRite)
    (sufficiency : ∀ x, ministerIntends x → preserved x → baptizes x) :
    baptizes infantRite ∧ ¬ (∀ x, wrongMotive x → ¬ ministerIntends x) := by
  exact ⟨sufficiency infantRite intention rite, fun all => all infantRite sponsor intention⟩

/-- IV.6.6. The ascription of faith can rest on the sacrament when an infant does not yet make a personal act. SCTA pl-l4d6c6-d1e115, pl-l4d6c6-d1e118, pl-l4d6c6-d1e127, pl-l4d6c6-d1e131, pl-l4d6c6-d1e140, pl-l4d6c6-d1e143. -/
theorem a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief {Person : Type}
    (child : Person)
    (signOfFaith calledFaithful actualBelief : Person → Prop)
    (reception : signOfFaith child)
    (immaturity : ¬ actualBelief child)
    (sacramentalName : ∀ p, signOfFaith p → calledFaithful p) :
    calledFaithful child ∧ ¬ (∀ p, calledFaithful p → actualBelief p) := by
  exact the_sacramental_name_faithful_does_not_entail_the_infants_present_act_of_believing child signOfFaith calledFaithful actualBelief reception sacramentalName immaturity

/-- IV.7.2–3. A concession made for a particular need does not license the inference to ordinary permission in all cases. SCTA pl-l4d7c2-d1e115, pl-l4d7c3-d1e131. -/
theorem an_exceptional_permission_to_anoint_does_not_establish_an_ordinary_presbyteral_office {Case : Type}
    (exceptional ordinaryCase : Case)
    (allowed bishopAvailable : Case → Prop)
    (localConcession : allowed exceptional)
    (ordinarySetting : bishopAvailable ordinaryCase)
    (officeRule : ∀ x, bishopAvailable x → ¬ allowed x) :
    allowed exceptional ∧ ¬ (∀ x, allowed x) := by
  exact ⟨localConcession, fun all => officeRule ordinaryCase ordinarySetting (all ordinaryCase)⟩

/-- IV.7.3–4. Distinct measures of virtue and remission prevent an unrestricted comparison. SCTA pl-l4d7c3-d1e115, pl-l4d7c3-d1e118, pl-l4d7c3-d1e124, pl-l4d7c4-d1e115, pl-l4d7c4-d1e121, pl-l4d7c4-d1e124. -/
theorem superiority_for_strengthening_is_compatible_with_baptisms_priority_for_remission {Rite : Type}
    (baptism confirmation : Rite)
    (strength remission : Rite → Nat)
    (growth : strength baptism < strength confirmation)
    (forgiveness : remission confirmation < remission baptism) :
    ¬ (∀ x y, strength x < strength y → remission x < remission y) := by
  intro uniform
  have opposite := uniform baptism confirmation growth
  omega

/-- IV.6. The letter to Boniface on a verbal mistake. SCTA pl-l4d6c4-d1e115, pl-l4d6c4-d1e118. -/
theorem an_ignorant_grammatical_error_does_not_itself_require_rebaptism {Washing : Type}
    (caseInLetter : Washing)
    (linguisticallyDefective intendsChurch requiresRepeat : Washing → Prop)
    (pronunciation : linguisticallyDefective caseInLetter)
    (intention : intendsChurch caseInLetter)
    (judgment : ¬ requiresRepeat caseInLetter) :
    (∃ w, linguisticallyDefective w ∧ intendsChurch w) ∧ ¬ (∀ w, linguisticallyDefective w → requiresRepeat w) := by
  exact ⟨⟨caseInLetter, pronunciation, intention⟩, fun general => judgment (general caseInLetter pronunciation)⟩

/-- IV.6. Preparations have a fitting purpose without being indispensable to validity. SCTA pl-l4d6c7-d1e125. -/
theorem a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism {Rite : Type}
    (exception :  Rite)
    (baptismValid prepared : Rite → Prop)
    (valid : baptismValid exception)
    (unprepared : ¬ prepared exception) :
    ¬ (∀ r, baptismValid r → prepared r) := by
  exact fun condition => unprepared (condition exception valid)

/-- IV.7. Augustine names baptism and order, while Lombard applies the same treatment to confirmation. SCTA pl-l4d7c5-d1e121. -/
theorem the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground {Rite : Type}
    (baptism ordination confirmation : Rite)
    (consecratesOnce mayRepeat : Rite → Prop)
    (washing : consecratesOnce baptism)
    (office : consecratesOnce ordination)
    (anointing : consecratesOnce confirmation)
    (rule : ∀ r, consecratesOnce r → ¬ mayRepeat r) :
    ¬ mayRepeat baptism ∧ ¬ mayRepeat ordination ∧ ¬ mayRepeat confirmation := by
  exact ⟨rule baptism washing, rule ordination office, rule confirmation anointing⟩

/-- IV.5 c.3. A creature serves in producing the creative effect when the
author works through that creature and the creature is distinct from the
author. The subject matter here is the production of being, not a change
made to a subject already given. SCTA pl-l4d5c3-d1e125. -/
def ServesInCreation {Order Agent : Type} (author : Order → Agent)
    (worksThrough : Order → Agent → Agent → Prop) (w : Order) (minister : Agent) : Prop :=
  worksThrough w (author w) minister ∧ minister ≠ author w

/-- IV.5 c.3. Lombard grants the possibility that God create through someone.
Existence of a possible order is his proposed theological premise. Exclusive
divine authorship then limits the role of the servant. SCTA pl-l4d5c3-d1e125. -/
theorem lombards_possible_creation_through_a_minister_preserves_the_divine_author {Order Agent : Type}
    (god servant : Agent) (author : Order → Agent)
    (worksThrough : Order → Agent → Agent → Prop)
    (distinct : servant ≠ god)
    (authorship : ∀ w a m, worksThrough w a m → author w = a)
    (possible : ∃ w, worksThrough w god servant) :
    ∃ w, author w = god ∧ ServesInCreation author worksThrough w servant ∧
      ¬ (∀ a, ServesInCreation author worksThrough w a → a = author w) := by
  obtain ⟨w, delegation⟩ := possible
  have principal := authorship w god servant delegation
  have role : ServesInCreation author worksThrough w servant := by
    unfold ServesInCreation
    rw [principal]
    exact ⟨delegation, distinct⟩
  exact ⟨w, principal, role, fun collapse => role.2 (collapse servant role)⟩

/-- IV.5 c.3. One possible order can realize delegation while a designated
actual order omits it. The model tests a modal inference and makes no claim
about which order God actualizes. SCTA pl-l4d5c3-d1e125. -/
theorem possible_creation_through_a_minister_does_not_entail_an_actual_grant {Agent : Type} (god servant : Agent) (distinct : servant ≠ god) :
    ∃ (author : Bool → Agent) (worksThrough : Bool → Agent → Agent → Prop),
      (∀ w, author w = god) ∧
      (ServesInCreation author worksThrough true servant ∧
        ¬ ServesInCreation author worksThrough false servant) := by
  refine ⟨fun _ => god, fun w a m => w = true ∧ a = god ∧ m = servant,
    fun _ => rfl, ⟨⟨rfl, rfl, rfl⟩, distinct⟩, ?_⟩
  intro actual
  exact (by decide : false ≠ true) actual.1.1

/-- IV.5. The stone channel transmits pure water without bearing the fruit produced by that water in the garden. Augustine applies this distinction to the baptism administered by a bad minister. SCTA pl-l4d5c2-d1e115. -/
theorem fruit_in_the_watered_garden_does_not_require_fruit_in_the_channel {Place Water : Type}
    (channel garden : Place)
    (gift : Water)
    (conducts irrigates : Place → Water → Prop)
    (pure : Water → Prop)
    (fruitful : Place → Prop)
    (conduit : conducts channel gift)
    (delivery : ∀ x, conducts channel x → irrigates garden x)
    (purity : pure gift)
    (growth : ∀ x, irrigates garden x → pure x → fruitful garden)
    (barren : ¬ fruitful channel) :
    fruitful garden ∧ channel ≠ garden ∧ ¬ (∀ p, conducts p gift → fruitful p) := by
  have grows := growth gift (delivery gift conduit) purity
  exact ⟨grows, fun same => barren (same.symm ▸ grows), fun required => barren (required channel conduit)⟩

/-- IV.5. Augustine interprets the two sanctification texts by assigning outward ordinance to Moses and inward fruit to the Lord. SCTA pl-l4d5c3-d1e128. -/
theorem the_visible_sanctification_attributed_to_moses_yields_no_spiritual_fruit_without_the_inward_gift {Rite Agent : Type}
    (god moses : Agent)
    (rite : Rite)
    (outward inward : Agent → Rite → Prop)
    (fruit : Rite → Prop)
    (minister : outward moses rite)
    (benefit : ∀ r, fruit r → inward god r)
    (noInward : ¬ inward god rite) :
    outward moses rite ∧ ¬ fruit rite ∧ ¬ (∀ r, outward moses r → fruit r) := by
  have fruitless : ¬ fruit rite := fun gain => noInward (benefit rite gain)
  exact ⟨minister, fruitless, fun bareRite => fruitless (bareRite rite minister)⟩

/-- IV.6. The chapter distinguishes baptism unproved after a search among relatives, clergy and neighbors from an established repetition. Two histories can have the same testimony. SCTA pl-l4d6c4-d1e124. -/
theorem the_sameness_of_absent_testimony_cannot_decide_the_past_fact_of_baptism {History Record : Type}
    (earlier first : History)
    (inquiry : History → Record)
    (noEvidence : Record)
    (priorBaptism administer treatedAsRepeat : History → Prop)
    (former : priorBaptism earlier)
    (firstRite : ¬ priorBaptism first)
    (searchEarlier : inquiry earlier = noEvidence)
    (searchFirst : inquiry first = noEvidence)
    (care : ∀ h, inquiry h = noEvidence → administer h)
    (judgmentRule : ∀ h, treatedAsRepeat h → inquiry h ≠ noEvidence) :
    (administer earlier ∧ administer first) ∧ (¬ treatedAsRepeat earlier ∧ ¬ treatedAsRepeat first) ∧ ¬ (∃ decidePrior : Record → Prop, ∀ h, decidePrior (inquiry h) ↔ priorBaptism h) := by
  refine ⟨⟨care earlier searchEarlier, care first searchFirst⟩, ⟨fun shownAgain => judgmentRule earlier shownAgain searchEarlier, fun shownAgain => judgmentRule first shownAgain searchFirst⟩, ?_⟩
  rintro ⟨decidePrior, accurate⟩
  have one := (accurate earlier).2 former
  have same := searchEarlier.trans searchFirst.symm
  exact firstRite ((accurate first).1 (same ▸ one))

/-- IV.6. Augustine compares correction of Cyprian on baptism with correction of Peter on compelling gentiles to Judaize. A particular correct judgment does not rank the later speaker above either person in overall merit. SCTA pl-l4d6c2-d1e165. -/
theorem correcting_the_baptismal_judgment_of_cyprian_is_insufficient_to_establish_superior_merit {Person Issue : Type}
    (reader cyprian peter : Person)
    (baptism gentiles : Issue)
    (correct : Person → Issue → Prop)
    (better : Person → Person → Prop)
    (baptismalJudgment : correct reader baptism ∧ ¬ correct cyprian baptism)
    (gentileJudgment : correct reader gentiles ∧ ¬ correct peter gentiles)
    (petrineExample : ¬ better reader peter)
    (comparison : better reader cyprian → better reader peter) :
    ¬ better reader cyprian ∧ ¬ (∀ p q issue, correct p issue → ¬ correct q issue → better p q) ∧ (∃ issue, correct reader issue ∧ ¬ correct cyprian issue) := by
  exact ⟨fun rank => petrineExample (comparison rank), fun rule => petrineExample (rule reader peter gentiles gentileJudgment.1 gentileJudgment.2), ⟨baptism, baptismalJudgment⟩⟩

/-- IV.7. The fasting prescription makes both administrator and recipient subjects of the discipline, with a stated exception when necessity compels otherwise. SCTA pl-l4d7c4-d1e131. -/
theorem the_ordinary_fast_concerns_both_parties_and_a_failure_of_either_requires_necessity_under_this_rule {Celebration : Type}
    (ministerFasts recipientFasts necessary withinDiscipline : Celebration → Prop)
    (discipline : ∀ x, withinDiscipline x → (necessary x ∨ (ministerFasts x ∧ recipientFasts x))) :
    (∀ x, withinDiscipline x → ¬ necessary x → ministerFasts x ∧ recipientFasts x) ∧ (∀ x, withinDiscipline x → (¬ ministerFasts x ∨ ¬ recipientFasts x) → necessary x) := by
  constructor
  · intro x conforming ordinary
    exact (discipline x conforming).resolve_left ordinary
  · intro x conforming missing
    rcases discipline x conforming with need | both
    · exact need
    · exact False.elim (missing.elim (fun no => no both.1) (fun no => no both.2))

/-- IV.7. The non-repetition conclusion for baptism, orders and confirmation is combined with the maxim about injury when a rite that should not be repeated is repeated. SCTA pl-l4d7c5-d1e115, pl-l4d7c5-d1e121. -/
theorem repeating_one_of_the_three_once_conferred_rites_falls_under_the_injury_maxim {Rite : Type}
    (baptism orders confirmation : Rite)
    (consecratesOnce mayRepeat repeated injured : Rite → Prop)
    (wash : consecratesOnce baptism)
    (office : consecratesOnce orders)
    (anointing : consecratesOnce confirmation)
    (once : ∀ r, consecratesOnce r → ¬ mayRepeat r)
    (injury : ∀ r, ¬ mayRepeat r → repeated r → injured r) :
    (∀ r, (r = baptism ∨ r = orders ∨ r = confirmation) → repeated r → injured r) ∧ ¬ mayRepeat confirmation := by
  have classified := the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground baptism orders confirmation consecratesOnce mayRepeat wash office anointing once
  refine ⟨?_, classified.2.2⟩
  intro r named repetition
  apply injury r _ repetition
  rcases named with same | same | same
  · exact same.symm ▸ classified.1
  · exact same.symm ▸ classified.2.1
  · exact same.symm ▸ classified.2.2

/-- IV.6. Three successive immersions share their one baptismal celebration. Counting distinct constituent actions would wrongly multiply the sacraments. SCTA pl-l4d6c3-d1e115. -/
theorem three_distinct_plunges_may_all_belong_to_one_baptism {Plunge Rite : Type}
    (firstPlunge secondPlunge thirdPlunge : Plunge)
    (rite : Rite)
    (celebration : Plunge → Rite)
    (baptism : Rite → Prop)
    (different : firstPlunge ≠ secondPlunge ∧ firstPlunge ≠ thirdPlunge ∧ secondPlunge ≠ thirdPlunge)
    (oneRite : celebration firstPlunge = rite ∧ celebration secondPlunge = rite ∧ celebration thirdPlunge = rite)
    (given : baptism rite) :
    (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ celebration x = rite ∧ celebration y = rite ∧ celebration z = rite ∧ baptism rite) ∧ ¬ (∀ x y, celebration x = celebration y → x = y) := by
  refine ⟨⟨firstPlunge, secondPlunge, thirdPlunge, different.1, different.2.1, different.2.2, oneRite.1, oneRite.2.1, oneRite.2.2, given⟩, ?_⟩
  exact fun unique => different.1 (unique firstPlunge secondPlunge (oneRite.1.trans oneRite.2.1.symm))

/-- IV.6. Under the reported discipline the emergency for a faithful lay minister requires absent ordinary ministers and pressing necessity. Personal holiness by itself does not supply the stated exception for a woman baptizing. SCTA pl-l4d6c1-d1e118, pl-l4d6c1-d1e124. -/
theorem the_permission_to_baptize_when_the_priests_are_absent_and_danger_is_imminent_does_not_establish_an_ordinary_office {Case : Type}
    (urgent routine : Case)
    (priestsAbsent danger permission permittedWoman holy : Case → Prop)
    (circumstances : priestsAbsent urgent ∧ danger urgent)
    (exception : ∀ x, priestsAbsent x → danger x → permission x)
    (ordinary : ¬ danger routine)
    (layLimit : ∀ x, permission x → danger x)
    (womanRule : ∀ x, permittedWoman x → danger x)
    (holyCase : holy routine) :
    (permission urgent ∧ ¬ permission routine) ∧ (holy routine ∧ ¬ permittedWoman routine) ∧ ¬ (∀ x, holy x → permittedWoman x) := by
  have barred : ¬ permittedWoman routine := fun h => ordinary (womanRule routine h)
  exact ⟨⟨exception urgent circumstances.1 circumstances.2, fun p => ordinary (layLimit routine p)⟩, ⟨holyCase, barred⟩, fun enough => barred (enough routine holyCase)⟩

/-- IV.6. The Easter and Pentecost vigils govern the usual occasion. The direction to baptize those in danger applies on any day and can coincide with the earlier ministerial exception. SCTA pl-l4d6c5-d1e137. -/
theorem the_ministerial_and_calendar_exceptions_jointly_permit_an_emergency_baptism_outside_the_two_customary_vigils {Case Day : Type}
    (urgent routine : Case)
    (day easter pentecost : Day)
    (ministersAbsent danger allowedMinister permittedWoman holy : Case → Prop)
    (baptizeOn : Case → Day → Prop)
    (circumstances : ministersAbsent urgent ∧ danger urgent)
    (exception : ∀ x, ministersAbsent x → danger x → allowedMinister x)
    (ordinary : ¬ danger routine)
    (layLimit : ∀ x, allowedMinister x → danger x)
    (womanRule : ∀ x, permittedWoman x → danger x)
    (holyCase : holy routine)
    (outside : day ≠ easter ∧ day ≠ pentecost)
    (urgency : ∀ x, danger x → (∀ t, baptizeOn x t)) :
    (allowedMinister urgent ∧ baptizeOn urgent day) ∧ (∃ x t, baptizeOn x t ∧ t ≠ easter ∧ t ≠ pentecost) ∧ (holy routine ∧ ¬ permittedWoman routine) := by
  have ministry := the_permission_to_baptize_when_the_priests_are_absent_and_danger_is_imminent_does_not_establish_an_ordinary_office urgent routine ministersAbsent danger allowedMinister permittedWoman holy circumstances exception ordinary layLimit womanRule holyCase
  have prompt := urgency urgent circumstances.2 day
  exact ⟨⟨ministry.1.1, prompt⟩, ⟨urgent, day, prompt, outside⟩, ministry.2.1⟩

/-- IV.6. Augustine reserves judgment about an entirely playful performance. The reported learned opinion adds the requirement of an intention to celebrate baptism and excludes the merely playful case under that premise. SCTA pl-l4d6c5-d1e115, pl-l4d6c5-d1e118, pl-l4d6c5-d1e127. -/
theorem augustines_suspension_of_judgment_about_an_entirely_playful_act_is_distinct_from_the_schools_negative_determination {Act : Type}
    (theatrical : Act)
    (immerses formula intendsBaptism approvedBySchool affirmedByAugustine deniedByAugustine : Act → Prop)
    (water : immerses theatrical)
    (words : formula theatrical)
    (onlyPlay : ¬ intendsBaptism theatrical)
    (requirement : ∀ x, approvedBySchool x → intendsBaptism x)
    (reservation : ¬ affirmedByAugustine theatrical ∧ ¬ deniedByAugustine theatrical) :
    (¬ affirmedByAugustine theatrical ∧ ¬ deniedByAugustine theatrical) ∧ ¬ approvedBySchool theatrical ∧ ¬ (∀ x, immerses x → formula x → approvedBySchool x) := by
  have features := a_simulated_washing_can_satisfy_outward_features theatrical immerses formula intendsBaptism approvedBySchool water words onlyPlay requirement
  exact ⟨reservation, fun accepted => onlyPlay (requirement theatrical accepted), features⟩

/-- IV.6. On the promissory reading of the baptismal response the mature child is bound to profession and renunciation. A diligent sponsor must take care but need not answer for the child’s later breach. SCTA pl-l4d6c6-d1e140, pl-l4d6c6-d1e143, pl-l4d6c6-d1e146. -/
theorem the_baptismal_pledge_binds_the_grown_child_and_leaves_the_diligent_sponsor_with_a_different_duty {Person : Type}
    (child sponsor : Person)
    (answersFor mustCare diligent owesPledge breaches answerableForBreach : Person → Prop)
    (sponsorship : answersFor sponsor)
    (duty : ∀ p, answersFor p → mustCare p)
    (effort : diligent sponsor)
    (limit : ∀ p, answersFor p → diligent p → ¬ answerableForBreach p)
    (maturity : owesPledge child)
    (failure : breaches child)
    (responsibility : ∀ p, owesPledge p → breaches p → answerableForBreach p) :
    (mustCare sponsor ∧ ¬ answerableForBreach sponsor) ∧ answerableForBreach child ∧ sponsor ≠ child ∧ ¬ (∀ p, mustCare p → answerableForBreach p) := by
  have care := duty sponsor sponsorship
  have free := limit sponsor sponsorship effort
  have liable := responsibility child maturity failure
  exact ⟨⟨care, free⟩, liable, fun same => free (same.symm ▸ liable), fun collapse => free (collapse sponsor care)⟩

/-- IV.6. Elizabeth reports a leap and Augustine allows it to be a sign for an older observer. The occurrence of the sign does not settle the infant’s cognition or decide against extraordinary grace. SCTA pl-l4d6c3-d1e140, pl-l4d6c3-d1e149, pl-l4d6c3-d1e161, pl-l4d6c3-d1e167. -/
theorem the_leap_in_elizabeths_womb_does_not_determine_whether_the_unborn_child_already_exercised_faith {Person Sign : Type}
    (child mother : Person)
    (leap : Sign)
    (occurs : Sign → Prop)
    (grasps : Person → Sign → Prop)
    (believesMessage inwardlyJustified : Person → Prop)
    (movement : occurs leap)
    (olderReader : grasps mother leap)
    (alternative : ¬ grasps child leap)
    (actRequiresGrasp : ∀ p, believesMessage p → grasps p leap)
    (grace : inwardlyJustified child) :
    (occurs leap ∧ grasps mother leap ∧ ¬ believesMessage child) ∧ mother ≠ child ∧ inwardlyJustified child ∧ ¬ (∀ p, inwardlyJustified p → believesMessage p) := by
  have noAct : ¬ believesMessage child := fun yes => alternative (actRequiresGrasp child yes)
  exact ⟨⟨movement, olderReader, noAct⟩, fun same => alternative (same ▸ olderReader), grace, fun all => noAct (all child grace)⟩

/-- IV.6. The stated sequence places catechesis before exorcism and both before the washing. Instruction communicates the rudiments; the subsequent adjuration seeks removal of the adversary’s power. SCTA pl-l4d6c7-d1e115. -/
theorem the_ordering_of_instruction_before_adjuration_and_both_before_baptism_distinguishes_their_tasks {Rite : Type}
    (instruction adjuration washing : Rite)
    (occurs : Rite → Nat)
    (teaches addressesAdversary : Rite → Prop)
    (orderOne : occurs instruction < occurs adjuration)
    (orderTwo : occurs adjuration < occurs washing)
    (first : teaches instruction)
    (second : addressesAdversary adjuration) :
    (occurs instruction < occurs washing ∧ instruction ≠ adjuration ∧ adjuration ≠ washing) ∧ (teaches instruction ∧ addressesAdversary adjuration) := by
  have unequal : instruction ≠ adjuration := fun h => (Nat.ne_of_lt orderOne) (congrArg occurs h)
  have later : adjuration ≠ washing := fun h => (Nat.ne_of_lt orderTwo) (congrArg occurs h)
  exact ⟨⟨Nat.lt_trans orderOne orderTwo, unequal, later⟩, first, second⟩

/-- IV.6. Lombard takes symbol to name both a sign distinguishing professions and a collection expressing the fullness of the faith. The scope of the collected articles and the profession by a person have different subjects. SCTA pl-l4d6c7-d1e118. -/
theorem the_creed_can_collect_the_articles_of_faith_and_also_mark_the_profession_by_which_a_believer_is_recognized {Person Article Formula : Type}
    (believer other : Person)
    (creed : Formula)
    (required : Article → Prop)
    (contains : Formula → Article → Prop)
    (professes recognized : Person → Formula → Prop)
    (collection : ∀ p, required p → contains creed p)
    (first : professes believer creed)
    (second : ¬ professes other creed)
    (sign : ∀ x, recognized x creed ↔ professes x creed) :
    (∀ p, required p → contains creed p) ∧ (recognized believer creed ∧ ¬ recognized other creed) ∧ ¬ (∀ x, recognized x creed) := by
  have member := (sign believer).2 first
  have outside : ¬ recognized other creed := fun h => second ((sign other).1 h)
  exact ⟨collection, ⟨member, outside⟩, fun all => outside (all other)⟩

/-- IV.6. Rabanus places instruction before baptism to make the rudiments and the ensuing obligation known. Lombard expressly distinguishes this instructional purpose from a strict requirement for validity. SCTA pl-l4d6c7-d1e121, pl-l4d6c7-d1e125, pl-l4d6c7-d1e128. -/
theorem prebaptismal_instruction_can_make_the_professed_obligation_known_without_being_a_condition_of_every_valid_baptism {Case : Type}
    (ordinary exception : Case)
    (instructed understandsObligation valid : Case → Prop)
    (teaching : instructed ordinary)
    (effect : ∀ c, instructed c → understandsObligation c)
    (validCase : valid exception)
    (unprepared : ¬ instructed exception) :
    (instructed ordinary ∧ understandsObligation ordinary) ∧ (valid exception ∧ ¬ instructed exception) ∧ ¬ (∀ c, valid c → instructed c) := by
  have needed := a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism exception valid instructed validCase unprepared
  exact ⟨⟨teaching, effect ordinary teaching⟩, ⟨validCase, unprepared⟩, needed⟩

/-- IV.6. Augustine distinguishes the child on whose behalf the exorcism occurs from the hostile power marked for expulsion. The ritual does not condemn the child as a created nature. SCTA pl-l4d6c7-d1e134. -/
theorem the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed {Being Rite : Type}
    (child adversary : Being)
    (rite : Rite)
    (benefits targets : Rite → Being → Prop)
    (createdGood : Being → Prop)
    (creation : createdGood child)
    (recipient : benefits rite child)
    (enemy : targets rite adversary)
    (distinction : ¬ targets rite child) :
    (createdGood child ∧ benefits rite child ∧ ¬ targets rite child) ∧ (targets rite adversary ∧ child ≠ adversary) ∧ ¬ (∀ x, benefits rite x → targets rite x) := by
  have separate : child ≠ adversary := fun same => distinction (same ▸ enemy)
  exact ⟨⟨creation, recipient, distinction⟩, ⟨enemy, separate⟩, fun all => distinction (all child recipient)⟩

/-- IV.6. The preceding treatment of an infants sacramental profession and the quotation on exorcism qualify two predications differently. Neither identifies what is rejected with the infant’s created nature. SCTA pl-l4d6c7-d1e134. -/
theorem addressing_an_infant_as_faithful_and_rejecting_the_adversary_do_not_impute_either_a_personal_profession_or_an_evil_created_nature {Person : Type}
    (child adversary : Person)
    (signOfFaith calledFaithful actualBelief benefited targeted : Person → Prop)
    (reception : signOfFaith child)
    (sacramentalName : ∀ p, signOfFaith p → calledFaithful p)
    (immaturity : ¬ actualBelief child)
    (recipient : benefited child)
    (object : targeted adversary)
    (created : ¬ targeted child) :
    (calledFaithful child ∧ ¬ actualBelief child) ∧ (benefited child ∧ ¬ targeted child) ∧ child ≠ adversary := by
  have name := a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief child signOfFaith calledFaithful actualBelief reception immaturity sacramentalName
  exact ⟨⟨name.1, immaturity⟩, ⟨recipient, created⟩, fun same => created (same ▸ object)⟩

/-- IV.6. Combining the rule concerning a minister in error with the intention condition formerly used to interpret Ambrose excludes indiscriminate repetition as well as indiscriminate validation of external performances. SCTA pl-l4d6c2-d1e118, pl-l4d6c2-d1e121, pl-l4d6c5-d1e127. -/
theorem the_distinction_between_faith_and_baptismal_intention_preserves_the_validity_of_an_erring_ministers_solemn_act {Act : Type}
    (empty sincere : Act)
    (fullExterior mistaken intendsBaptism valid mayRepeat : Act → Prop)
    (forms : fullExterior empty ∧ fullExterior sincere)
    (error : mistaken empty ∧ mistaken sincere)
    (intentions : ¬ intendsBaptism empty ∧ intendsBaptism sincere)
    (necessary : ∀ x, valid x → intendsBaptism x)
    (sufficient : ∀ x, fullExterior x → intendsBaptism x → valid x)
    (once : ∀ x, valid x → ¬ mayRepeat x) :
    (mistaken sincere ∧ valid sincere ∧ ¬ mayRepeat sincere) ∧ (fullExterior empty ∧ ¬ valid empty) ∧ ¬ (∀ x, mistaken x → mayRepeat x) := by
  have cases := ambroses_warning_about_three_names_is_restricted_by_lombard_to_absence_of_baptismal_intention empty sincere fullExterior mistaken intendsBaptism valid forms error intentions necessary sufficient
  have noRepeat := once sincere cases.2.1.2
  exact ⟨⟨cases.2.1.1, cases.2.1.2, noRepeat⟩, ⟨forms.1, cases.1.2⟩, fun all => noRepeat (all sincere error.2)⟩

/-- IV.7. Lombard identifies the spoken component by the act in which the bishop uses it, without quoting its wording. Aquinas’s commentary distinguishes two attested wordings that preserve the relevant substance of the form. SCTA pl-l4d7c1-d1e118. -/
theorem the_rubric_identifies_the_spoken_form_without_deciding_between_two_wordings_of_the_same_signification {Words Sense : Type}
    (salvation sanctification : Words)
    (formSense : Sense)
    (means : Words → Sense)
    (substantiallyFits : Words → Prop)
    (different : salvation ≠ sanctification)
    (first : means salvation = formSense)
    (second : means sanctification = formSense)
    (criterion : ∀ words, substantiallyFits words ↔ means words = formSense) :
    (substantiallyFits salvation ∧ substantiallyFits sanctification) ∧ ¬ (∃ only, ∀ words, substantiallyFits words → words = only) := by
  have fitsFirst := (criterion salvation).2 first
  have fitsSecond := (criterion sanctification).2 second
  refine ⟨⟨fitsFirst,fitsSecond⟩,?_⟩
  rintro ⟨only,unique⟩
  exact different ((unique salvation fitsFirst).trans (unique sanctification fitsSecond).symm)

/-- IV.7. In the Sardinian letter Gregory refers to candidates for baptism. The legal and scholastic quotation twice gives a past participle instead. The common shortage of bishops and the use of forehead chrism leave this difference in the indicated recipient unresolved. SCTA pl-l4d7c3-d1e131. -/
theorem the_recipient_still_to_be_baptized_and_the_recipient_already_baptized_are_different_conditions_in_the_two_texts_of_gregory {Occasion : Type}
    (candidate baptizedCase : Occasion)
    (lacksBishop awaits already : Occasion → Prop)
    (gregorianRecipient scholasticRecipient : Occasion → Prop)
    (candidateFacts : lacksBishop candidate ∧ awaits candidate)
    (baptizedFacts : lacksBishop baptizedCase ∧ already baptizedCase)
    (stages : ∀ t, awaits t → ¬ already t)
    (epistle : ∀ t, gregorianRecipient t ↔ (lacksBishop t ∧ awaits t))
    (quotation : ∀ t, scholasticRecipient t ↔ (lacksBishop t ∧ already t)) :
    (gregorianRecipient candidate ∧ ¬ scholasticRecipient candidate) ∧ (scholasticRecipient baptizedCase ∧ ¬ gregorianRecipient baptizedCase) := by
  have preOnly : ¬ scholasticRecipient candidate := fun h => stages candidate candidateFacts.2 ((quotation candidate).1 h).2
  have postOnly : ¬ gregorianRecipient baptizedCase := fun h => stages baptizedCase ((epistle baptizedCase).1 h).2 baptizedFacts.2
  exact ⟨⟨(epistle candidate).2 candidateFacts,preOnly⟩,(quotation baptizedCase).2 baptizedFacts,postOnly⟩

/-- IV.7. The Master estimates that the concession was granted once to quiet scandal. A single authorization can apply in multiple eligible situations. The scope of the concession still differs from an ordinary office. SCTA pl-l4d7c3-d1e131. -/
theorem one_concession_for_the_distress_can_extend_to_several_occasions_without_creating_an_ordinary_presbyteral_office {Case Grant : Type}
    (first second ordinaryCase : Case)
    (letter : Grant)
    (distress lacksBishop allowed bishopAvailable : Case → Prop)
    (covers : Grant → Case → Prop)
    (distinct : first ≠ second)
    (firstNeed : distress first ∧ lacksBishop first)
    (secondNeed : distress second ∧ lacksBishop second)
    (scope : ∀ x, distress x → lacksBishop x → covers letter x)
    (authorization : ∀ x, covers letter x → allowed x)
    (ordinarySetting : bishopAvailable ordinaryCase)
    (officeRule : ∀ x, bishopAvailable x → ¬ allowed x) :
    (covers letter first ∧ covers letter second ∧ allowed first ∧ allowed second) ∧ ¬ (∀ x, allowed x) ∧ ¬ (∀ x y, covers letter x → covers letter y → x = y) := by
  have one := scope first firstNeed.1 firstNeed.2
  have two := scope second secondNeed.1 secondNeed.2
  have limited := an_exceptional_permission_to_anoint_does_not_establish_an_ordinary_presbyteral_office first ordinaryCase allowed bishopAvailable (authorization first one) ordinarySetting officeRule
  exact ⟨⟨one,two,limited.1,authorization second two⟩,limited.2, fun sole => distinct (sole first second one two)⟩

/-- IV.6. The by-clause about the attempt to prevent baptism corresponds verbally to Rabanus I.27. Augustine supplies the child/adversary contrast. The evil power is the object addressed under the rite, the infant its beneficiary, and receipt of the washing a further end. SCTA pl-l4d6c7-d1e125, pl-l4d6c7-d1e134. -/
theorem the_preparatory_purpose_in_the_rabanus_clause_can_be_real_without_an_exorcism_itself_administering_baptism {Being Rite : Type}
    (child enemy : Being)
    (adjuration baptism : Rite)
    (benefits targets : Rite → Being → Prop)
    (good : Being → Prop)
    (aimsToRemove : Rite → Being → Prop)
    (impedes : Being → Rite → Prop)
    (administers : Rite → Rite → Prop)
    (created : good child)
    (recipient : benefits adjuration child)
    (address : targets adjuration enemy)
    (innocentNature : ¬ targets adjuration child)
    (obstacle : impedes enemy baptism)
    (purpose : ∀ r x, targets r x → impedes x baptism → aimsToRemove r x)
    (preparation : ¬ administers adjuration baptism) :
    (child ≠ enemy ∧ benefits adjuration child ∧ aimsToRemove adjuration enemy) ∧ ¬ administers adjuration baptism ∧ ¬ (∀ r x, aimsToRemove r x → impedes x baptism → administers r baptism) := by
  have roles := the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed child enemy adjuration benefits targets good created recipient address innocentNature
  have removal := purpose adjuration enemy roles.2.1.1 obstacle
  exact ⟨⟨roles.2.1.2,roles.1.2.1,removal⟩,preparation,fun all => preparation (all adjuration enemy removal obstacle)⟩

/-- IV.6. Rabanus I.25 adduces Matthew 28 and Mark 16 on faith and baptism before the clay and washing of John 9. The prefiguration transfers an order of preparation. The Master also admits a valid washing without its ordinary preliminary teaching. SCTA pl-l4d6c7-d1e125, pl-l4d6c7-d1e128. -/
theorem the_order_of_clay_and_washing_in_john_can_figure_instruction_before_baptism_without_making_clay_a_baptismal_requirement {Case Sign : Type}
    (ordinary exceptional : Case)
    (clay siloam : Sign)
    (narratedAt : Sign → Nat)
    (instructed understands valid usesClay : Case → Prop)
    (sequence : narratedAt clay < narratedAt siloam)
    (teaching : instructed ordinary)
    (purpose : ∀ x, instructed x → understands x)
    (validity : valid exceptional)
    (unprepared : ¬ instructed exceptional)
    (matter : ¬ usesClay exceptional) :
    (clay ≠ siloam ∧ understands ordinary) ∧ (valid exceptional ∧ ¬ instructed exceptional ∧ ¬ usesClay exceptional) ∧ ¬ (∀ x, valid x → usesClay x) := by
  have cases := prebaptismal_instruction_can_make_the_professed_obligation_known_without_being_a_condition_of_every_valid_baptism ordinary exceptional instructed understands valid teaching purpose validity unprepared
  have distinct : clay ≠ siloam := fun eq => Nat.lt_irrefl _ (eq ▸ sequence)
  exact ⟨⟨distinct,cases.1.2⟩,⟨cases.2.1.1,cases.2.1.2,matter⟩,fun rule => matter (rule exceptional cases.2.1.1)⟩

/-- IV.6. Rabanus I.26 distinguishes hearing instruction from asking as a competens, then distinguishes the infant borne by others from the adult’s profession. The Master treats the corresponding adult and infant predications on either side of the two closing quotations. SCTA pl-l4d6c7-d1e115, pl-l4d6c7-d1e128, pl-l4d6c7-d1e134. -/
theorem the_act_of_a_sponsor_and_the_hearing_of_an_adult_are_distinct_grounds_for_the_application_of_baptismal_language {Person : Type}
    (child adult sponsor : Person)
    (signOfFaith calledFaithful personalBelief hears : Person → Prop)
    (speaksFor : Person → Person → Prop)
    (reception : signOfFaith child)
    (immature : ¬ personalBelief child)
    (nameRule : ∀ p, signOfFaith p → calledFaithful p)
    (adultCase : hears adult ∧ personalBelief adult)
    (sponsee : speaksFor sponsor child)
    (adultAct : speaksFor adult adult)
    (noChildSpeech : ¬ speaksFor child child) :
    (calledFaithful child ∧ ¬ personalBelief child ∧ speaksFor sponsor child) ∧ (hears adult ∧ speaksFor adult adult) ∧ (child ≠ adult ∧ child ≠ sponsor) ∧ ¬ (∀ p, calledFaithful p → speaksFor p p) := by
  have childCase := a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief child signOfFaith calledFaithful personalBelief reception immature nameRule
  have other : child ≠ adult := fun same => immature (same.symm ▸ adultCase.2)
  have sponsorOther : child ≠ sponsor := fun same => noChildSpeech (same.symm ▸ sponsee)
  exact ⟨⟨childCase.1,immature,sponsee⟩,⟨adultCase.1,adultAct⟩,⟨other,sponsorOther⟩,fun all => noChildSpeech (all child childCase.1)⟩

/-- IV.5. The sentence on possession of true baptism is quoted without the Corinthian examples. Augustine uses acceptance of Christ’s resurrection to correct a universal denial that the dead rise. One accepted instance suffices to contradict that denial. SCTA pl-l4d5c1-d1e131. -/
theorem an_error_about_the_dead_among_the_baptized_corinthians_can_be_corrected_by_the_truth_they_already_confess_about_christ {Person Claim : Type}
    (hearer christ : Person)
    (general : Claim)
    (died rises baptized : Person → Prop)
    (holdsJudgment : Person → Claim → Prop)
    (correct : Claim → Prop)
    (rite : baptized hearer)
    (denial : holdsJudgment hearer general)
    (claimMeaning : correct general ↔ ∀ x, died x → ¬ rises x)
    (passion : died christ)
    (resurrection : rises christ) :
    (baptized hearer ∧ holdsJudgment hearer general ∧ ¬ correct general) ∧ (∃ x, died x ∧ rises x) ∧ ¬ (∀ p j, baptized p → holdsJudgment p j → correct j) := by
  have falseDenial : ¬ correct general := fun h => (claimMeaning.1 h) christ passion resurrection
  exact ⟨⟨rite,denial,falseDenial⟩,⟨christ,passion,resurrection⟩,fun transfer => falseDenial (transfer hearer general rite denial)⟩

/-- IV.5. Augustine compares a true Gospel held under a false interpretation with true baptism held in a community whose beliefs call for correction. The norm distinguishes the thing accepted from the error requiring amendment. SCTA pl-l4d5c1-d1e131. -/
theorem a_mistaken_reading_does_not_make_a_true_gospel_false_or_require_the_correction_of_the_baptism_belonging_to_christ {Object : Type}
    (gospel baptism misreading : Object)
    (genuine correctable retain : Object → Prop)
    (gospelTrue : genuine gospel)
    (rite : genuine baptism)
    (mistake : correctable misreading)
    (preserve : ∀ x, genuine x → retain x)
    (repair : ∀ x, correctable x → ¬ retain x) :
    (retain gospel ∧ retain baptism) ∧ (misreading ≠ gospel ∧ misreading ≠ baptism) ∧ ¬ (∀ x, correctable misreading → ¬ retain x) := by
  have keepText := preserve gospel gospelTrue
  have keepRite := preserve baptism rite
  have correctError := repair misreading mistake
  exact ⟨⟨keepText,keepRite⟩,⟨fun eq => correctError (eq ▸ keepText),fun eq => correctError (eq ▸ keepRite)⟩,fun reject => reject baptism mistake keepRite⟩

/-- IV.5. Fulgentius distinguishes the complete Trinitarian sacrament already held and the life to be sought in Catholic communion. The return aims at the latter. Read together with IV.4, a conversion removing the obstacle gives an instance of fruit of the original unrepeatable baptism. SCTA pl-l4d5c1-d1e168. -/
theorem return_from_schism_preserves_the_original_baptism_while_removing_the_obstacle_to_its_saving_fruit {Stage Rite : Type}
    (separation returnToCommunion : Stage)
    (baptism : Rite)
    (held : Stage → Rite → Prop)
    (alienated reconciled repeated : Stage → Prop)
    (saves : Stage → Rite → Prop)
    (original : held separation baptism)
    (retained : held returnToCommunion baptism)
    (outside : alienated separation)
    (barrier : ∀ t, alienated t → ¬ saves t baptism)
    (returning : reconciled returnToCommunion)
    (restored : ∀ t, held t baptism → reconciled t → saves t baptism)
    (oneRite : ∀ t, held t baptism → ¬ repeated t) :
    (held separation baptism ∧ ¬ saves separation baptism) ∧ (saves returnToCommunion baptism ∧ ¬ repeated returnToCommunion) ∧ separation ≠ returnToCommunion ∧ ¬ (∀ t, held t baptism → saves t baptism) := by
  have course := when_sincerity_removes_the_impediment_the_same_baptism_can_bear_its_fruit_without_repetition separation returnToCommunion baptism held alienated reconciled saves repeated original retained outside barrier returning restored oneRite
  exact ⟨course.1,course.2.1.2,course.2.2,fun all => course.1.2 (all separation course.1.1)⟩

/-- IV.5. Fulgentius compares the saving profit of baptism and alms with the condition of communion. The following paragraph also excludes the inference from mere membership plus possession of baptism to a person’s eventual salvation. SCTA pl-l4d5c1-d1e168. -/
theorem the_ecclesial_condition_for_the_saving_benefit_of_almsgiving_and_baptism_does_not_make_every_baptized_members_life_good {Person : Type}
    (separated unrepentant : Person)
    (inChurch baptized givesAlms livesWell attainsLife profitFromAlms : Person → Prop)
    (outside : ¬ inChurch separated)
    (generous : givesAlms separated)
    (ecclesial : ∀ p, profitFromAlms p → inChurch p)
    (member : inChurch unrepentant)
    (rite : baptized unrepentant)
    (badLife : ¬ livesWell unrepentant)
    (condition : ∀ p, inChurch p → baptized p → attainsLife p → livesWell p) :
    (givesAlms separated ∧ ¬ profitFromAlms separated) ∧ (inChurch unrepentant ∧ baptized unrepentant ∧ ¬ attainsLife unrepentant) ∧ ¬ (∀ p, inChurch p → baptized p → attainsLife p) := by
  have noSavingProfit := fun h => outside (ecclesial separated h)
  have notSaved := fun h => badLife (condition unrepentant member rite h)
  exact ⟨⟨generous,noSavingProfit⟩,⟨member,rite,notSaved⟩,fun all => notSaved (all unrepentant member rite)⟩

/-- IV.5. The dove in John 1:33 teaches the Baptist that Christ would retain baptismal power. Augustine Tractate on John 5.2, 9 and 11 uses the Baptist’s prior protest in Matthew 3:14 to distinguish earlier recognition from what the sign discloses. SCTA pl-l4d5c2-d1e112, pl-l4d5c2-d1e115. -/
theorem johns_prior_recognition_of_the_lord_and_his_later_learning_of_the_reservation_of_power_concern_two_distinct_truths {Truth Stage : Type}
    (identity reservation : Truth)
    (before after : Stage)
    (known : Stage → Truth → Prop)
    (recognition : Prop)
    (protest : recognition)
    (witness : recognition → known before identity)
    (unknown : ¬ known before reservation)
    (dove : known after reservation) :
    (known before identity ∧ ¬ known before reservation ∧ known after reservation) ∧ (identity ≠ reservation ∧ before ≠ after) ∧ ¬ (∀ q, known after q → known before q) := by
  have acquainted := witness protest
  have truths : identity ≠ reservation := fun h => unknown (h ▸ acquainted)
  have stages : before ≠ after := fun h => unknown (h.symm ▸ dove)
  exact ⟨⟨acquainted,unknown,dove⟩,⟨truths,stages⟩,fun all => unknown (all reservation dove)⟩

/-- IV.5. Augustine Tractate 5.7 argues from baptism attributed to its proprietor to a plurality of baptisms if different servants were proprietors. Equal efficacy of a hypothetical servant’s baptism is distinguished from the name identifying its source. The actual reservation gives one name. SCTA pl-l4d5c2-d1e127. -/
theorem naming_each_baptism_after_its_proprietor_would_multiply_the_names_of_peter_and_paul_under_the_hypothesis_of_delegation {Agent Rite Name : Type}
    (peter paul christ : Agent)
    (first second : Rite)
    (minister actualOwner grantedOwner : Rite → Agent)
    (nameOf : Agent → Name)
    (quality : Agent → Nat)
    (distinct : peter ≠ paul)
    (ministry : minister first = peter ∧ minister second = paul)
    (actual : actualOwner first = christ ∧ actualOwner second = christ)
    (transfer : ∀ r, grantedOwner r = minister r)
    (designation : ∀ x y, nameOf x = nameOf y → x = y)
    (equalForce : quality peter = quality christ ∧ quality paul = quality christ) :
    (nameOf (actualOwner first) = nameOf (actualOwner second) ∧ minister first ≠ minister second) ∧ (nameOf (grantedOwner first) ≠ nameOf (grantedOwner second) ∧ quality (grantedOwner first) = quality (grantedOwner second)) := by
  have agents : minister first ≠ minister second := fun h => distinct (ministry.1.symm.trans (h.trans ministry.2))
  have current := one_principal_gives_equal_sacramental_quality_through_unequal_ministers first second christ actualOwner minister (fun r => nameOf (actualOwner r)) nameOf
    actual.1 actual.2 agents (fun _ => rfl)
  have grantPeter := (transfer first).trans ministry.1
  have grantPaul := (transfer second).trans ministry.2
  have names : nameOf (grantedOwner first) ≠ nameOf (grantedOwner second) := by
    intro same
    exact distinct (grantPeter.symm.trans ((designation _ _ same).trans grantPaul))
  have force : quality (grantedOwner first) = quality (grantedOwner second) := by
    rw [grantPeter, grantPaul]
    exact equalForce.1.trans equalForce.2.symm
  exact ⟨current,names,force⟩

/-- IV.5. Augustine’s Tractate 5.9 contrasts Paul’s my gospel and the unspoken my baptism. Lombard and the Pauline gloss compare differences in excellence of preaching and prudence with the invariant gift of baptism. Relative quality concerns the bestowed sacrament, not each recipient’s subsequent profit. SCTA pl-l4d5c2-d1e127. -/
theorem unequal_excellence_in_preaching_and_prudence_is_compatible_with_equal_baptism_through_the_same_principal {Act Agent : Type}
    (first second : Act)
    (peter paul christ : Agent)
    (minister principal : Act → Agent)
    (strength quality : Agent → Nat)
    (baptized : Act → Nat)
    (ministries : minister first = peter ∧ minister second = paul)
    (unequal : strength peter < strength paul)
    (common : principal first = christ ∧ principal second = christ)
    (derived : ∀ r, baptized r = quality (principal r)) :
    (strength (minister first) < strength (minister second) ∧ baptized first = baptized second) ∧ ¬ (∀ x y, strength (minister x) < strength (minister y) → baptized x < baptized y) := by
  have difference : strength (minister first) < strength (minister second) := by simpa [ministries.1,ministries.2] using unequal
  have persons : minister first ≠ minister second := fun h => Nat.lt_irrefl _ (h ▸ difference)
  have same := one_principal_gives_equal_sacramental_quality_through_unequal_ministers first second christ principal minister baptized quality common.1 common.2 persons derived
  exact ⟨⟨difference,same.1⟩,fun rule => Nat.lt_irrefl _ (same.1 ▸ rule first second difference)⟩

/-- IV.5. Lombard quotes Augustine’s example of Judas and recalls the naming of John’s baptism. The conjunction is worked through explicitly in Tractate 5.17–19. The worth of the minister and the baptism conferred are compared on different grounds. SCTA pl-l4d5c1-d1e155, pl-l4d5c2-d1e127. -/
theorem johns_excellent_person_and_judass_unworthy_ministry_do_not_determine_the_different_status_of_the_washings_they_give {Person Rite : Type}
    (john judas : Person)
    (johns christs : Rite)
    (rite : Person → Rite)
    (merit : Person → Nat)
    (stillNeedsChristianBaptism : Rite → Prop)
    (ministrations : rite john = johns ∧ rite judas = christs)
    (standing : merit judas < merit john)
    (preparatory : stillNeedsChristianBaptism johns)
    (received : ¬ stillNeedsChristianBaptism christs) :
    (merit judas < merit john ∧ stillNeedsChristianBaptism (rite john) ∧ ¬ stillNeedsChristianBaptism (rite judas)) ∧ (rite john ≠ rite judas ∧ ¬ (∀ p q, merit p < merit q → stillNeedsChristianBaptism (rite q) → stillNeedsChristianBaptism (rite p))) := by
  have further : stillNeedsChristianBaptism (rite john) := ministrations.1.symm ▸ preparatory
  have complete : ¬ stillNeedsChristianBaptism (rite judas) := ministrations.2.symm ▸ received
  have different : rite john ≠ rite judas := fun h => complete (h ▸ further)
  exact ⟨⟨standing,further,complete⟩,different,fun rule => complete (rule judas john standing further)⟩

end Lombard
