import Scholasticism.Lombard.EucharisticSignsAndParticipationArguments
namespace Lombard

/-- IV.10.1. The restriction on visible human presence is compatible with the distinct sacramental mode at the altar. SCTA pl-l4d10c1-d1e115, pl-l4d10c1-d1e121, pl-l4d10c1-d1e131, pl-l4d10c1-d1e140, pl-l4d10c1-d1e146, pl-l4d10c1-d1e152, pl-l4d10c1-d1e155, pl-l4d10c1-d1e165, pl-l4d10c1-d1e171, pl-l4d10c1-d1e174, pl-l4d10c1-d1e177. -/
theorem unique_visible_human_location_is_consistent_with_presence_under_another_appearance {Place : Type}
    (heaven altar : Place)
    (visibleHuman sacramental : Place → Prop)
    (distinct : altar ≠ heaven)
    (localization : ∀ p, visibleHuman p → p = heaven)
    (hidden : sacramental altar) :
    ¬ visibleHuman altar ∧ ¬ (∀ p, sacramental p → visibleHuman p) := by
  have invisible : ¬ visibleHuman altar := fun h => distinct (localization altar h)
  exact ⟨invisible, fun all => invisible (all altar hidden)⟩

/-- IV.10.1. Transferring the name of the signified to its sign leaves two different referents. SCTA pl-l4d10c1-d1e193, pl-l4d10c1-d1e199, pl-l4d10c1-d1e205. -/
theorem a_sign_can_take_its_objects_name_without_becoming_a_second_visible_body {Reality Name : Type}
    (species body : Reality)
    (designation : Reality → Name)
    (pointsTo : Reality → Reality → Prop)
    (different : species ≠ body)
    (sign : pointsTo species body)
    (trope : ∀ x y, pointsTo x y → designation x = designation y) :
    designation species = designation body ∧ species ≠ body := by
  exact ⟨trope species body sign, different⟩

/-- IV.10.2. The virginal conception is used as a counterinstance to a proposed universal natural restriction. SCTA pl-l4d10c2-d1e115, pl-l4d10c2-d1e121, pl-l4d10c2-d1e131, pl-l4d10c2-d1e167. -/
theorem a_divine_act_beyond_the_ordinary_order_refutes_an_ordinary_limit_on_divine_power {Event : Type}
    (conception : Event)
    (divinelyEffected ordinary : Event → Prop)
    (agency : divinelyEffected conception)
    (exception : ¬ ordinary conception) :
    ¬ (∀ x, divinelyEffected x → ordinary x) := by
  intro imposed
  exact exception (imposed conception agency)

/-- IV.11.1–2. The continuing sensible species give no inference to the persistence of the bread substance. SCTA pl-l4d11c2-d1e128, pl-l4d11c2-d1e149, pl-l4d11c2-d1e153, pl-l4d11c2-d1e180. -/
theorem the_enduring_appearance_after_consecration_does_not_make_bread_and_body_contemporaneous_substances {Stage : Type}
    (before after : Stage)
    (breadSubstance breadAppearance bodyPresent : Stage → Prop)
    (original : breadSubstance before)
    (appearance : breadAppearance after)
    (conversion : bodyPresent after)
    (exclusion : ∀ t, bodyPresent t → ¬ breadSubstance t) :
    breadSubstance before ∧ ¬ (∀ t, breadAppearance t → breadSubstance t) := by
  exact ⟨original, fun all => exclusion after conversion (all after appearance)⟩

/-- IV.11.1–2. What becomes sacramentally present need not be newly constituted as a body. SCTA pl-l4d11c1-d1e125, pl-l4d11c1-d1e128, pl-l4d11c2-d1e121. -/
theorem a_formation_of_christs_body_at_every_consecration_does_not_follow_from_the_change_of_bread {Rite : Type}
    (consecration : Rite)
    (converts alreadyFormed newlyForms : Rite → Prop)
    (change : converts consecration)
    (incarnation : alreadyFormed consecration)
    (newFormation : ∀ r, newlyForms r → ¬ alreadyFormed r) :
    converts consecration ∧ ¬ newlyForms consecration := by
  exact ⟨change, fun fresh => newFormation consecration fresh incarnation⟩

/-- IV.11.4. The comparison presupposes IV.10.2 on the whole Christ under each species. SCTA pl-l4d11c4-d1e115, pl-l4d11c4-d1e124, pl-l4d11c4-d1e146. -/
theorem two_distinct_species_do_not_double_the_person_present {Species Person : Type}
    (bread wine : Species)
    (christ : Person)
    (present : Species → Person)
    (distinct : bread ≠ wine)
    (first : present bread = christ)
    (second : present wine = christ) :
    ¬ (∀ x y, present x = present y → x = y) := by
  have one := two_species_refer_to_the_same_present_christ bread wine christ present distinct first second
  exact fun injective => one.1 (injective bread wine one.2)

/-- IV.11.5. Lombard reports the admissibility of an ignorant omission while affirming the ordinary requirement. SCTA pl-l4d11c5-d1e124, pl-l4d11c5-d1e131, pl-l4d11c5-d1e143, pl-l4d11c5-d1e146. -/
theorem the_duty_to_mix_water_with_wine_is_distinct_from_nullity_after_an_ignorant_omission {Case : Type}
    (omission : Case)
    (valid mixed required : Case → Prop)
    (report : valid omission)
    (missing : ¬ mixed omission)
    (duty : required omission) :
    required omission ∧ ¬ (∀ c, valid c → mixed c) := by
  exact ⟨duty, fun all => missing (all omission report)⟩

/-- IV.11. Several altars and one body. SCTA pl-l4d11c2-d1e174. -/
theorem the_number_of_consecrations_at_distinct_places_does_not_count_distinct_bodies {Place Body : Type}
    (first second : Place)
    (bodyAt : Place → Body)
    (oneBody : Body)
    (sites : first ≠ second)
    (firstAltar : bodyAt first = oneBody)
    (secondAltar : bodyAt second = oneBody) :
    ∃ x y, x ≠ y ∧ bodyAt x = bodyAt y := by
  exact ⟨first, second, sites, firstAltar.trans secondAltar.symm⟩

/-- IV.11. A difference between the Supper and later reception. SCTA pl-l4d11c6-d1e112. -/
theorem changing_from_passibility_to_impassibility_does_not_increase_sacramental_efficacy {Stage : Type}
    (supper later : Stage)
    (passible : Stage → Prop)
    (efficacy : Stage → Nat)
    (thenPassible : passible supper)
    (nowImpassible : ¬ passible later)
    (samePower : efficacy supper = efficacy later) :
    supper ≠ later ∧ ¬ (efficacy supper < efficacy later) := by
  constructor
  · exact fun h => nowImpassible (h ▸ thenPassible)
  · omega

/-- IV.10. Ambrose argues a fortiori from the creative word to the possibility of conversion. SCTA pl-l4d10c2-d1e115, pl-l4d10c2-d1e121. -/
theorem the_power_to_create_supports_the_possibility_of_conversion_under_ambroses_comparison {Work : Type}
    (create convert : Work)
    (noHarder : Work → Work → Prop)
    (powerOfWord : Work → Prop)
    (creative : powerOfWord create)
    (comparison : noHarder convert create)
    (power : ∀ x y, noHarder x y → powerOfWord y → powerOfWord x) :
    powerOfWord convert ∧ ¬ (powerOfWord create ∧ ¬ powerOfWord convert) := by
  have possible := power convert create comparison creative
  exact ⟨possible, fun h => h.2 possible⟩

/-- IV.10. Lombard explicitly confirms the double role of the body previously distinguished in IV.8. SCTA pl-l4d10c1-d1e180, pl-l4d10c1-d1e189. -/
theorem the_unseen_body_can_intervene_between_the_visible_sign_and_ecclesial_unity {Reality : Type}
    (species body unity : Reality)
    (pointsTo : Reality → Reality → Prop)
    (seen : Reality → Prop)
    (indicates : pointsTo species body)
    (ecclesial : pointsTo body unity)
    (appearance : seen species)
    (hidden : ¬ seen body) :
    (∃ r, pointsTo species r ∧ pointsTo r unity) ∧ species ≠ body ∧ ¬ (∀ x y, seen x → pointsTo x y → seen y) := by
  have chain := the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity species body unity pointsTo indicates ecclesial
  refine ⟨chain, fun eq => hidden (eq ▸ appearance), ?_⟩
  exact fun rule => hidden (rule species body appearance indicates)

/-- IV.11. Different species are given so that the reality may be believed while escaping direct sensory proof. SCTA pl-l4d11c3-d1e115, pl-l4d11c3-d1e121, pl-l4d11c3-d1e133. -/
theorem the_visibility_of_the_species_leaves_the_eucharistic_reality_an_unseen_object_of_faith {Object : Type}
    (species body : Object)
    (seen believed demonstrated faithCanMerit : Object → Prop)
    (grounds : Object → Object → Prop)
    (appearance : seen species)
    (hidden : ¬ seen body)
    (institution : grounds species body)
    (response : ∀ x y, seen x → grounds x y → believed y)
    (experience : ∀ x, demonstrated x → seen x)
    (rule : ∀ x, demonstrated x → ¬ faithCanMerit x) :
    (believed body ∧ ¬ seen body) ∧ species ≠ body ∧ ¬ demonstrated body ∧ (∀ x, faithCanMerit x → ¬ demonstrated x) := by
  obtain ⟨faith, different⟩ := seeing_a_sign_can_support_belief_in_something_the_senses_do_not_reach species body seen believed grounds appearance hidden institution response
  exact ⟨faith, different, fun proof => hidden (experience body proof), fun x merit proof => rule x proof merit⟩

/-- IV.11. Distinguish the reception with the disciples from the subsequent dipped bread. SCTA pl-l4d11c6-d1e115. -/
theorem the_dipped_morsel_given_to_judas_does_not_supply_the_proposed_sacramental_precedent {Occasion : Type}
    (supper morsel : Occasion)
    (judasReceivesBody servedDipped : Occasion → Prop)
    (withOthers : judasReceivesBody supper)
    (dipped : servedDipped morsel)
    (onlyBread : ¬ judasReceivesBody morsel) :
    supper ≠ morsel ∧ (∃ x, servedDipped x ∧ ¬ judasReceivesBody x) ∧ ¬ (∀ x, servedDipped x → judasReceivesBody x) := by
  exact ⟨fun same => onlyBread (same ▸ withOthers), ⟨morsel, dipped, onlyBread⟩, fun rule => onlyBread (rule morsel dipped)⟩

/-- IV.11. The two schools distinguish an account of becoming from a present-tense identity of substances. SCTA pl-l4d11c2-d1e124, pl-l4d11c2-d1e128, pl-l4d11c2-d1e131. -/
theorem what_was_bread_can_be_called_the_body_after_conversion_without_predicating_body_of_remaining_bread {Subject Time : Type}
    (gift : Subject)
    (before after : Time)
    (isBread isBody : Subject → Time → Prop)
    (breadBefore : isBread gift before)
    (bodyAfter : isBody gift after)
    (ceases : ¬ isBread gift after) :
    (∃ x, isBread x before ∧ isBody x after) ∧ ¬ (∀ x, isBody x after → isBread x after) ∧ before ≠ after := by
  exact ⟨⟨gift, breadBefore, bodyAfter⟩, fun identity => ceases (identity gift bodyAfter), fun same => ceases (same ▸ breadBefore)⟩

/-- IV.11. The reply distinguishes a new conversion from the formation of the body in the Virgin. SCTA pl-l4d11c1-d1e125, pl-l4d11c1-d1e128, pl-l4d11c2-d1e121, pl-l4d11c2-d1e131. -/
theorem conversion_toward_an_already_formed_body_differs_from_supplying_new_material_for_its_formation {Event : Type}
    (conception consecration : Event)
    (formsBody convertsGift : Event → Prop)
    (first : formsBody conception)
    (now : convertsGift consecration)
    (alreadyFormed : ¬ formsBody consecration) :
    conception ≠ consecration ∧ ¬ (∀ e, convertsGift e → formsBody e) := by
  exact ⟨fun same => alreadyFormed (same ▸ first), fun repetition => alreadyFormed (repetition consecration now)⟩

/-- IV.11. The Augustinian authority distinguishes the visible product of human hands from sanctification through the Spirit. SCTA pl-l4d11c2-d1e134. -/
theorem visible_preparation_by_a_human_minister_does_not_alone_supply_the_invisible_consecrating_agency {Gift : Type}
    (offering : Gift)
    (visiblyPrepared sanctified spiritWorks : Gift → Prop)
    (preparation : visiblyPrepared offering)
    (required : ∀ g, sanctified g → spiritWorks g) :
    visiblyPrepared offering ∧ (¬ spiritWorks offering → ¬ sanctified offering) := by
  exact ⟨preparation, fun absent holy => absent (required offering holy)⟩

/-- IV.11. Lombard reports two rival accounts of presence and determines the disputed proposition about remaining bread. SCTA pl-l4d11c2-d1e143, pl-l4d11c2-d1e146, pl-l4d11c2-d1e149, pl-l4d11c2-d1e153. -/
theorem replacement_and_coexistence_accounts_differ_on_whether_bread_remains_even_when_the_place_and_appearance_agree {Account : Type}
    (replacement coexistence : Account)
    (sameAppearance bodyHere breadHere : Account → Prop)
    (appearance : sameAppearance replacement ∧ sameAppearance coexistence)
    (presence : bodyHere replacement ∧ bodyHere coexistence)
    (removed : ¬ breadHere replacement)
    (retained : breadHere coexistence) :
    replacement ≠ coexistence ∧ ¬ (∀ a, sameAppearance a → bodyHere a → breadHere a) ∧ ¬ (∀ a, sameAppearance a → bodyHere a → ¬ breadHere a) := by
  exact ⟨fun same => removed (same ▸ retained), fun all => removed (all replacement appearance.1 presence.1), fun none => none coexistence appearance.2 presence.2 retained⟩

/-- IV.11. Ambrose combines the two Johannine bread sayings and the birth, resurrection, and ascension of the body. SCTA pl-l4d11c2-d1e156. -/
theorem the_body_taken_from_the_virgin_and_the_body_named_as_food_share_one_referent_on_the_ambrosian_reading {Body : Type}
    (bornOfVirgin offeredAsFood risen : Body)
    (sameChrist : Body → Prop)
    (nativity : sameChrist bornOfVirgin)
    (gift : sameChrist offeredAsFood)
    (paschal : sameChrist risen)
    (personalIdentity : ∀ a b, sameChrist a → sameChrist b → a = b) :
    offeredAsFood = bornOfVirgin ∧ offeredAsFood = risen := by
  exact ⟨personalIdentity offeredAsFood bornOfVirgin gift nativity, personalIdentity offeredAsFood risen gift paschal⟩

/-- IV.11. The second and third reasons for presentation under other appearances supplement the reason from faith. SCTA pl-l4d11c3-d1e115, pl-l4d11c3-d1e121, pl-l4d11c3-d1e133. -/
theorem one_mode_of_sacramental_presentation_can_avoid_both_the_sight_occasioning_revulsion_and_the_occasion_for_ridicule {Mode : Type}
    (sacramental : Mode)
    (showsRawFlesh visiblyAppearsToDrinkBlood groundsRevulsion groundsTaunt : Mode → Prop)
    (concealment : ¬ showsRawFlesh sacramental)
    (appearance : ¬ visiblyAppearsToDrinkBlood sacramental)
    (sight : ∀ m, groundsRevulsion m → showsRawFlesh m)
    (charge : ∀ m, groundsTaunt m → visiblyAppearsToDrinkBlood m) :
    ¬ groundsRevulsion sacramental ∧ ¬ groundsTaunt sacramental := by
  exact ⟨fun ground => concealment (sight sacramental ground), fun ground => appearance (charge sacramental ground)⟩

/-- IV.11. The twofold sign of redemption is distinguished from the scope of what is received under either kind. SCTA pl-l4d11c4-d1e118, pl-l4d11c4-d1e124, pl-l4d11c4-d1e146. -/
theorem both_kinds_can_protect_body_and_soul_although_their_visible_significance_is_distinguished {Kind Part : Type}
    (breadKind wineKind : Kind)
    (body soul : Part)
    (signifies protects : Kind → Part → Prop)
    (receivesWhole : Kind → Prop)
    (firstSign : signifies breadKind body)
    (secondSign : signifies wineKind soul)
    (underBread : receivesWhole breadKind)
    (underWine : receivesWhole wineKind)
    (wholeEfficacy : ∀ k, receivesWhole k → protects k body ∧ protects k soul) :
    (signifies breadKind body ∧ signifies wineKind soul) ∧ (protects breadKind body ∧ protects breadKind soul) ∧ (protects wineKind body ∧ protects wineKind soul) := by
  exact ⟨⟨firstSign, secondSign⟩, wholeEfficacy breadKind underBread, wholeEfficacy wineKind underWine⟩

/-- IV.11. Lombard distinguishes a single sacrament received under two kinds from repetition of a blessing. SCTA pl-l4d11c4-d1e146. -/
theorem two_different_consecrated_species_do_not_repeat_the_blessing_of_one_and_the_same_species {Blessing Kind : Type}
    (overBread overWine : Blessing)
    (kind : Blessing → Kind)
    (bread wine : Kind)
    (first : kind overBread = bread)
    (second : kind overWine = wine)
    (distinct : bread ≠ wine) :
    kind overBread ≠ kind overWine ∧ overBread ≠ overWine := by
  have different : kind overBread ≠ kind overWine := fun h => distinct (first.symm.trans (h.trans second))
  exact ⟨different, fun same => different (congrArg kind same)⟩

/-- IV.11. Gregory and the manna comparison distinguish measure of the portion from the whole Christ received. SCTA pl-l4d11c2-d1e174, pl-l4d11c4-d1e124, pl-l4d11c4-d1e137. -/
theorem unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients {Recipient Body : Type}
    (first second : Recipient)
    (portion : Recipient → Nat)
    (receivedBody : Recipient → Body)
    (christ : Body)
    (quantities : portion first ≠ portion second)
    (firstWhole : receivedBody first = christ)
    (secondWhole : receivedBody second = christ) :
    receivedBody first = receivedBody second ∧ ¬ (∀ p q, receivedBody p = receivedBody q → portion p = portion q) := by
  have same := firstWhole.trans secondWhole.symm
  exact ⟨same, fun measure => quantities (measure first second same)⟩

/-- IV.11. The canon interprets the wine and water in the cup as bearing different significations. SCTA pl-l4d11c5-d1e115, pl-l4d11c5-d1e118. -/
theorem the_unmixed_wine_can_signify_the_blood_without_displaying_the_distinct_sign_of_the_people_joined_to_christ {Cup : Type}
    (wineAlone mixedCup : Cup)
    (wine water signsBlood signifiesPeopleJoined : Cup → Prop)
    (one : wine wineAlone)
    (noWater : ¬ water wineAlone)
    (both : wine mixedCup ∧ water mixedCup)
    (blood : ∀ c, wine c → signsBlood c)
    (unionSign : ∀ c, signifiesPeopleJoined c ↔ wine c ∧ water c) :
    (signsBlood wineAlone ∧ ¬ signifiesPeopleJoined wineAlone) ∧ signifiesPeopleJoined mixedCup := by
  exact ⟨⟨blood wineAlone one, fun h => noWater ((unionSign wineAlone).1 h).2⟩, (unionSign mixedCup).2 both⟩

/-- IV.11. The mode of excuse for omitting water does not invert the material condition involving wine. SCTA pl-l4d11c5-d1e124, pl-l4d11c5-d1e131, pl-l4d11c5-d1e143, pl-l4d11c5-d1e146. -/
theorem the_reported_exception_for_an_ignorant_omission_of_water_does_not_make_water_alone_sufficient {Case : Type}
    (accidentalWineOnly waterOnly : Case)
    (valid mixed required containsWine : Case → Prop)
    (report : valid accidentalWineOnly)
    (missing : ¬ mixed accidentalWineOnly)
    (duty : required accidentalWineOnly)
    (wineRequirement : ∀ c, valid c → containsWine c)
    (noWine : ¬ containsWine waterOnly) :
    (required accidentalWineOnly ∧ ¬ (∀ c, valid c → mixed c)) ∧ ¬ valid waterOnly := by
  exact ⟨the_duty_to_mix_water_with_wine_is_distinct_from_nullity_after_an_ignorant_omission accidentalWineOnly valid mixed required report missing duty, fun h => noWine (wineRequirement waterOnly h)⟩

/-- IV.11. Cyprian distinguishes the uninstructed predecessor from those who have received instruction. SCTA pl-l4d11c5-d1e131, pl-l4d11c5-d1e137, pl-l4d11c5-d1e143. -/
theorem instruction_removes_the_specific_excuse_from_ignorance_while_leaving_the_question_of_validity_distinct {Minister : Type}
    (earlier informed : Minister)
    (knowsRule ignorantlyOmits mayClaimIgnorance : Minister → Prop)
    (ignorance : ignorantlyOmits earlier)
    (leniency : ∀ p, ignorantlyOmits p → mayClaimIgnorance p)
    (instruction : knowsRule informed)
    (excludes : ∀ p, knowsRule p → ¬ mayClaimIgnorance p) :
    mayClaimIgnorance earlier ∧ ¬ mayClaimIgnorance informed ∧ earlier ≠ informed := by
  have excuse := leniency earlier ignorance
  have noExcuse := excludes informed instruction
  exact ⟨excuse, noExcuse, fun same => noExcuse (same ▸ excuse)⟩

/-- IV.10. The Eucharistic use of the same analogy quoted at III.6 c.3 distinguishes appearance under the species from the presence of the body. The premise naming both constituents is supplied in the testimony. SCTA pl-l4d10c1-d1e177, pl-l4d10c1-d1e180, pl-l4d10c1-d1e189. -/
theorem the_reality_of_the_eucharistic_body_under_a_visible_species_does_not_require_its_own_form_to_appear {Offering Reality : Type}
    (sacrifice : Offering)
    (species body : Reality)
    (constitutes realIn : Reality → Offering → Prop)
    (seen : Reality → Prop)
    (elements : constitutes species sacrifice ∧ constitutes body sacrifice)
    (maxim : ∀ x s, constitutes x s → realIn x s)
    (appearance : seen species ∧ ¬ seen body) :
    (realIn species sacrifice ∧ realIn body sacrifice) ∧ species ≠ body ∧ ¬ (∀ x, realIn x sacrifice → seen x) := by
  have two := the_reality_of_two_distinguishable_constituents_can_be_affirmed_of_one_subject sacrifice species body constitutes realIn seen elements maxim appearance
  exact ⟨two.1, two.2.1, fun visible => appearance.2 (visible body two.1.2)⟩

/-- IV.10. The words of institution supply affirmative testimony; the creative word supplies the a fortiori answer to the alleged impossibility. Each bears a different part of the inference. SCTA pl-l4d10c2-d1e118, pl-l4d10c2-d1e121, pl-l4d10c2-d1e152, pl-l4d10c2-d1e161. -/
theorem the_institution_supplies_the_claim_of_actual_presence_distinct_from_ambroses_argument_for_its_possibility {Work Gift : Type}
    (create convert : Work)
    (given body : Gift)
    (noHarder : Work → Work → Prop)
    (powerOfWord : Work → Prop)
    (namedByChrist presentAs : Gift → Gift → Prop)
    (creation : powerOfWord create)
    (comparison : noHarder convert create)
    (power : ∀ x y, noHarder x y → powerOfWord y → powerOfWord x)
    (institution : namedByChrist given body)
    (veracity : ∀ x y, namedByChrist x y → presentAs x y) :
    (powerOfWord convert ∧ presentAs given body) ∧ ¬ (powerOfWord create ∧ ¬ powerOfWord convert) := by
  have possibility := the_power_to_create_supports_the_possibility_of_conversion_under_ambroses_comparison create convert noHarder powerOfWord creation comparison power
  exact ⟨⟨possibility.1, veracity given body institution⟩, possibility.2⟩

/-- IV.10. Ambrose compares the naming before and after consecration, then distinguishes saying Amen from giving the assent that the response requires. SCTA pl-l4d10c2-d1e137. -/
theorem the_amen_of_the_recipient_calls_for_interior_assent_to_the_changed_designation_after_blessing {Stage Claim : Type}
    (before after : Stage)
    (priorWord laterWord : Claim)
    (names : Stage → Claim)
    (saysAmen interiorAssent faithfulResponse : Claim → Prop)
    (former : names before = priorWord)
    (latter : names after = laterWord)
    (different : priorWord ≠ laterWord)
    (response : saysAmen laterWord)
    (profession : ∀ q, faithfulResponse q ↔ saysAmen q ∧ interiorAssent q) :
    names before ≠ names after ∧ saysAmen laterWord ∧ (faithfulResponse laterWord ↔ interiorAssent laterWord) := by
  have changed : names before ≠ names after := fun equal => different (former.symm.trans (equal.trans latter))
  exact ⟨changed, response, ⟨fun faithful => ((profession laterWord).mp faithful).2, fun assent => (profession laterWord).mpr ⟨response, assent⟩⟩⟩

/-- IV.10. The quotation ascribed to Augustine reproduces Lanfranc’s specific Eucharistic reply to a general Augustinian principle invoked by Berengar. SCTA pl-l4d10c2-d1e143. -/
theorem the_honoring_of_an_unseen_reality_under_a_visible_sign_requires_a_further_premise_to_identify_it_as_the_body {Object : Type}
    (sign body other :  Object)
    (visible invisible honored :  Object → Prop)
    (pointsTo : Object → Object → Prop)
    (species : visible sign)
    (referent : pointsTo sign body ∧ invisible body)
    (general : ∀ x y, visible x → pointsTo x y → invisible y → honored y)
    (another : invisible other ∧ ¬ pointsTo sign other) :
    (honored body ∧ pointsTo sign body) ∧ ¬ (∀ y, invisible y → pointsTo sign y) := by
  have honor := general sign body species referent.1 referent.2
  exact ⟨⟨honor, referent.1⟩, fun generalization => another.2 (generalization other another.1)⟩

/-- IV.10. The Augustinian attribution here transmits Radbertuss distinction of exterior figure and interior truth. Both may be affirmed of one rite in their different respects. SCTA pl-l4d10c2-d1e167. -/
theorem the_interior_truth_and_the_outward_figure_of_one_eucharistic_action_can_coexist_on_radbertuss_account {Rite : Type}
    (celebration : Rite)
    (outwardFigure bodyBySpirit figure trueGift : Rite → Prop)
    (outward : outwardFigure celebration)
    (consecration : bodyBySpirit celebration)
    (figureRule : ∀ x, outwardFigure x → figure x)
    (truthRule : ∀ x, bodyBySpirit x → trueGift x) :
    (figure celebration ∧ trueGift celebration) ∧ ¬ (∀ x, figure x → ¬ trueGift x) := by
  have sign := figureRule celebration outward
  have reality := truthRule celebration consecration
  exact ⟨⟨sign, reality⟩, fun exclusive => exclusive celebration sign reality⟩

/-- IV.11. The Master excludes a formal change on his stated sensory criterion while leaving open the exhaustive division and reporting the substantial explanation as a proposal. SCTA pl-l4d11c1-d1e115, pl-l4d11c1-d1e118, pl-l4d11c1-d1e121. -/
theorem the_continuity_of_appearance_taste_and_weight_excludes_formal_change_in_the_specified_sense_without_deciding_every_alternative {Mode : Type}
    (actual formal substantial other : Mode)
    (sameSensible : Mode → Prop)
    (continuity : sameSensible actual)
    (formalChange : ¬ sameSensible formal)
    (remaining : actual = formal ∨ actual = substantial ∨ actual = other) :
    actual ≠ formal ∧ (actual = substantial ∨ actual = other) ∧ (actual ≠ other → actual = substantial) := by
  have different : actual ≠ formal := fun h => formalChange (h ▸ continuity)
  have cases := remaining.resolve_left different
  exact ⟨different, cases, fun excluded => cases.resolve_right excluded⟩

/-- IV.10. The homily transmitted as Eusebius assigns the working to an invisible priest and the change to the visible gifts. A cause and the subject changed must have different roles in that inference. SCTA pl-l4d10c2-d1e177. -/
theorem the_invisible_priest_can_effect_a_change_in_the_visible_gift_without_being_what_is_seen {Entity : Type}
    (priest gift : Entity)
    (hidden seen changed : Entity → Prop)
    (effectsChange : Entity → Entity → Prop)
    (author : hidden priest)
    (species : seen gift)
    (agency : effectsChange priest gift)
    (efficacy : ∀ x y, effectsChange x y → changed y)
    (visibility : ∀ x, hidden x → ¬ seen x) :
    (changed gift ∧ ¬ seen priest ∧ priest ≠ gift) ∧ ¬ (∀ x y, effectsChange x y → seen x) := by
  have unseen := visibility priest author
  have distinct : priest ≠ gift := fun h => unseen (h ▸ species)
  exact ⟨⟨efficacy priest gift agency, unseen, distinct⟩, fun all => unseen (all priest gift agency)⟩

/-- IV.11. The hearing of the priestly voice and Gregory’s testimony to the angels’ presence give distinct grounds for referring visible and invisible ministers to one celebration. SCTA pl-l4d11c2-d1e165. -/
theorem the_visible_minister_and_the_unseen_angels_belong_to_one_celebration_without_becoming_one_minister {Minister Rite : Type}
    (priest angel : Minister)
    (celebration : Rite)
    (perceived : Minister → Prop)
    (speaksAt attends : Minister → Rite → Prop)
    (priestly : speaksAt priest celebration)
    (eachSpeaker : ∀ x s, speaksAt x s → attends x s)
    (choir : attends angel celebration)
    (seen : perceived priest)
    (unseen : ¬ perceived angel) :
    (attends priest celebration ∧ attends angel celebration ∧ priest ≠ angel) ∧ ¬ (∀ x, attends x celebration → perceived x) := by
  have ministry := eachSpeaker priest celebration priestly
  exact ⟨⟨ministry,choir,fun eq => unseen (eq ▸ seen)⟩,fun all => unseen (all angel choir)⟩

/-- IV.11. The context of the citation uses Romans 6:9 and the imitation of the passion to distinguish being offered in the mystery from another physical death. SCTA pl-l4d11c2-d1e165. -/
theorem gregorys_incorruptible_living_victim_excludes_a_new_bodily_death_in_the_rite {Occasion : Type}
    (passion ritual : Occasion)
    (physicallyDies sacramentallyOffered risen : Occasion → Prop)
    (historical : physicallyDies passion)
    (romans : ∀ t, risen t → ¬ physicallyDies t)
    (now : risen ritual)
    (offering : sacramentallyOffered ritual) :
    (sacramentallyOffered ritual ∧ ¬ physicallyDies ritual) ∧ passion ≠ ritual ∧ ¬ (∀ t, sacramentallyOffered t → physicallyDies t) := by
  have living := romans ritual now
  exact ⟨⟨offering,living⟩,fun eq => living (eq ▸ historical),fun every => living (every ritual offering)⟩

/-- IV.11. The words transmitted under Gregory’s name join the two places in one moment. The priest sees the consecrated offering while the Lord’s bodily place in his own appearance is heaven. SCTA pl-l4d11c2-d1e174. -/
theorem the_offering_seen_at_the_altar_does_not_require_the_body_to_leave_its_heavenly_location {Place : Type}
    (heaven altar : Place)
    (visibleHuman sacramental speciesSeen remainsThere : Place → Prop)
    (distinct : altar ≠ heaven)
    (localization : ∀ p, visibleHuman p → p = heaven)
    (hidden : sacramental altar)
    (perception : speciesSeen altar)
    (continued : remainsThere heaven) :
    (speciesSeen altar ∧ sacramental altar ∧ ¬ visibleHuman altar) ∧ remainsThere heaven ∧ ¬ (∀ p, speciesSeen p → visibleHuman p) := by
  have limits := unique_visible_human_location_is_consistent_with_presence_under_another_appearance heaven altar visibleHuman sacramental distinct localization hidden
  exact ⟨⟨perception,hidden,limits.1⟩,continued,fun all => limits.1 (all altar perception)⟩

/-- IV.11. The Mass exposition interprets the liturgy’s high altar as the united rational creation and distinguishes union by faith in the present from union in contemplation in the future. SCTA pl-l4d11c2-d1e174. -/
theorem the_ecclesial_reading_of_the_heavenly_altar_distinguishes_present_union_by_faith_from_future_union_by_vision {Stage : Type}
    (present future : Stage)
    (joinedByFaith joinedInVision joined : Stage → Prop)
    (pilgrimage : joinedByFaith present)
    (unseen : ¬ joinedInVision present)
    (hope : joinedInVision future)
    (faithJoins : ∀ t, joinedByFaith t → joined t)
    (visionJoins : ∀ t, joinedInVision t → joined t) :
    (joined present ∧ joined future ∧ present ≠ future) ∧ ¬ (∀ t, joined t → joinedInVision t) := by
  have earlier := faithJoins present pilgrimage
  have later := visionJoins future hope
  exact ⟨⟨earlier,later,fun eq => unseen (eq ▸ hope)⟩,fun all => unseen (all present earlier)⟩

/-- IV.11. Ivo Panormia I.128 transmits the maxim under Augustine in Prosper. The Master continues to compare hypotheses: the limit concerns the full mode, while continuity of sensible features already supplies a reason for excluding one proposal. SCTA pl-l4d11c2-d1e115. -/
theorem the_unsettled_mode_of_the_eucharistic_change_does_not_suspend_assent_or_make_every_proposed_mode_possible {Mode : Type}
    (actual formal substantial other : Mode)
    (sameSensible : Mode → Prop)
    (assentsToChange determinesAll : Prop)
    (faith : assentsToChange)
    (limit : ¬ determinesAll)
    (continuity : sameSensible actual)
    (formalChange : ¬ sameSensible formal)
    (alternatives : actual = formal ∨ actual = substantial ∨ actual = other) :
    (assentsToChange ∧ ¬ determinesAll ∧ actual ≠ formal) ∧ (actual = substantial ∨ actual = other) ∧ ¬ (assentsToChange → determinesAll) := by
  have scope := the_continuity_of_appearance_taste_and_weight_excludes_formal_change_in_the_specified_sense_without_deciding_every_alternative actual formal substantial other sameSensible continuity formalChange alternatives
  exact ⟨⟨faith,limit,scope.1⟩,scope.2.1,fun rule => limit (rule faith)⟩

/-- IV.11. Ambrosiaster on 1 Corinthians 11:26 explains the chalice protecting body and soul by redemption of the whole person, then assigns flesh and blood different representative roles. The Master extends whole protection to both species using Christ’s complete presence under each. SCTA pl-l4d11c4-d1e118, pl-l4d11c4-d1e124. -/
theorem ambrosiasters_whole_person_argument_explains_the_double_benefit_of_the_chalice_before_distinguishing_the_two_significations {Kind Part : Type}
    (breadKind cupKind : Kind)
    (bodyPart soulPart : Part)
    (signifies protects : Kind → Part → Prop)
    (receivesWhole : Kind → Prop)
    (redeemsWhole : Prop)
    (breadSign : signifies breadKind bodyPart)
    (cupSign : signifies cupKind soulPart)
    (underBread : receivesWhole breadKind)
    (underCup : receivesWhole cupKind)
    (redemption : redeemsWhole)
    (universalScope : redeemsWhole → ∀ k, receivesWhole k → protects k bodyPart ∧ protects k soulPart)
    (distinctParts : bodyPart ≠ soulPart) :
    (signifies cupKind soulPart ∧ protects cupKind bodyPart ∧ protects cupKind soulPart) ∧ (signifies breadKind bodyPart ∧ protects breadKind bodyPart ∧ protects breadKind soulPart) ∧ ¬ (∀ k p q, signifies k p → protects k q → q = p) := by
  have scope := both_kinds_can_protect_body_and_soul_although_their_visible_significance_is_distinguished breadKind cupKind bodyPart soulPart signifies protects receivesWhole breadSign cupSign underBread underCup (universalScope redemption)
  exact ⟨⟨scope.1.2,scope.2.2⟩,⟨scope.1.1,scope.2.1⟩,fun all => distinctParts (all cupKind soulPart bodyPart scope.1.2 scope.2.2.1)⟩

/-- IV.11. Ambrosiaster uses Leviticus 17:11 and the prohibition on eating blood, then argues that the law’s figure and its Christian fulfillment can testify to one another. The Sentences retains the first comparison and does not reproduce the anti-heretical conclusion. SCTA pl-l4d11c4-d1e124. -/
theorem the_earlier_mosaic_sign_can_testify_to_the_later_gift_without_being_the_same_rite_as_its_fulfillment {Rite Good : Type}
    (older later : Rite)
    (lifeGift : Good)
    (figures attests : Rite → Good → Prop)
    (alreadyManifests : Rite → Good → Prop)
    (forbidsTakingBlood : Rite → Prop)
    (leviticus : figures older lifeGift)
    (appears : alreadyManifests later lifeGift)
    (earlier : ¬ alreadyManifests older lifeGift)
    (testimony : ∀ r x, figures r x → attests r x)
    (manifestation : ∀ r x, alreadyManifests r x → attests r x)
    (discipline : forbidsTakingBlood older) :
    (older ≠ later ∧ forbidsTakingBlood older) ∧ (attests older lifeGift ∧ attests later lifeGift) ∧ ¬ (∀ r s x, attests r x → attests s x → r = s) := by
  have first := testimony older lifeGift leviticus
  have second := manifestation later lifeGift appears
  have various : older ≠ later := fun eq => earlier (eq.symm ▸ appears)
  exact ⟨⟨various,discipline⟩,⟨first,second⟩,fun rule => various (rule older later lifeGift first second)⟩

/-- IV.11. Gratian De cons. D.2 c.78 transmits the manna comparison under Hilary. Lombard’s own reading of 2 Corinthians 8:15 explains the sufficiency of a shared measure by the surplus reaching the person in need. The Eucharistic application separately assumes the whole body under each portion. SCTA pl-l4d11c4-d1e137. -/
theorem the_manna_comparison_concerns_sufficiency_after_distribution_while_unequal_sacramental_portions_have_the_same_whole_referent {Recipient Body : Type}
    (first second : Recipient)
    (gathered allocated portion : Recipient → Nat)
    (measure : Nat)
    (receivedBody : Recipient → Body)
    (christ : Body)
    (harvest : gathered first ≠ gathered second)
    (shared : allocated first = measure ∧ allocated second = measure)
    (amount : portion first ≠ portion second)
    (firstWhole : receivedBody first = christ)
    (secondWhole : receivedBody second = christ) :
    (allocated first = allocated second ∧ gathered first ≠ gathered second) ∧ (receivedBody first = receivedBody second ∧ portion first ≠ portion second) ∧ ¬ (∀ p q, receivedBody p = receivedBody q → portion p = portion q) := by
  have one := unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients first second portion receivedBody christ amount firstWhole secondWhole
  exact ⟨⟨shared.1.trans shared.2.symm,harvest⟩,⟨one.1,amount⟩,one.2⟩

/-- IV.11. Cyprian’s earlier ignorant minister omits wine in a letter against offering water alone. The Master applies the forgiveness quotation to an omission of water and tentatively infers validity. The personal excuse and the material requirements must be distinguished. SCTA pl-l4d11c5-d1e137, pl-l4d11c5-d1e143. -/
theorem a_predecessors_ignorance_in_the_water_only_case_does_not_supply_the_missing_wine_or_decide_the_wine_only_case {Minister Case : Type}
    (predecessor informed : Minister)
    (waterOnly wineOnly : Case)
    (knowsRule ignorantlyOmits mayClaimIgnorance : Minister → Prop)
    (served : Minister → Case → Prop)
    (containsWine valid : Case → Prop)
    (ignorance : ignorantlyOmits predecessor)
    (leniency : ∀ p, ignorantlyOmits p → mayClaimIgnorance p)
    (instruction : knowsRule informed)
    (excludes : ∀ p, knowsRule p → ¬ mayClaimIgnorance p)
    (historical : served predecessor waterOnly)
    (water : ¬ containsWine waterOnly)
    (wine : containsWine wineOnly)
    (necessity : ∀ x, valid x → containsWine x) :
    (mayClaimIgnorance predecessor ∧ ¬ mayClaimIgnorance informed ∧ predecessor ≠ informed) ∧ (waterOnly ≠ wineOnly ∧ ¬ valid waterOnly) ∧ ¬ (∀ p x, mayClaimIgnorance p → served p x → valid x) := by
  have agents := instruction_removes_the_specific_excuse_from_ignorance_while_leaving_the_question_of_validity_distinct predecessor informed knowsRule ignorantlyOmits mayClaimIgnorance ignorance leniency instruction excludes
  have cases : waterOnly ≠ wineOnly := fun eq => water (eq.symm ▸ wine)
  have noRite : ¬ valid waterOnly := fun h => water (necessity waterOnly h)
  exact ⟨agents,⟨cases,noRite⟩,fun all => noRite (all predecessor waterOnly agents.1 historical)⟩

/-- IV.11. Lombard reports what is said of a Greek church. Aquinas’s commentary expressly cites the Master and adds valid consecration as a premise. Trullo c.32 locates the reported wine-only practice in Armenian regions and gives a distinct disciplinary norm for the mixed cup. SCTA pl-l4d11c5-d1e131. -/
theorem a_report_of_an_unmixed_practice_and_a_judgment_that_it_confects_are_separate_premises_of_the_greek_example {Case : Type}
    (reported prescribed : Case)
    (containsWine mixed valid prescribedMixture : Case → Prop)
    (wine : containsWine reported)
    (omission : ¬ mixed reported)
    (canonicalForm : mixed prescribed ∧ prescribedMixture prescribed)
    (validCase : valid reported) :
    (reported ≠ prescribed ∧ containsWine reported ∧ ¬ mixed reported) ∧ (mixed prescribed ∧ prescribedMixture prescribed) ∧ (∃ x, valid x ∧ ¬ mixed x) ∧ ¬ (∀ x, valid x → mixed x) := by
  have difference : reported ≠ prescribed := fun eq => omission (eq.symm ▸ canonicalForm.1)
  exact ⟨⟨difference,wine,omission⟩,canonicalForm,⟨reported,validCase,omission⟩,fun all => omission (all reported validCase)⟩

/-- IV.11. Trullo c.32 distinguishes substituting water for wine from adding water to wine in its explanation of Chrysostom on Matthew 26:29. The Master likewise gives different judgments about the two omissions. SCTA pl-l4d11c5-d1e118, pl-l4d11c5-d1e124, pl-l4d11c5-d1e131. -/
theorem chrysostoms_argument_against_water_instead_of_wine_does_not_rule_out_water_added_to_wine {Cup : Type}
    (mixedCup waterOnly : Cup)
    (containsWine containsWater accordsWithFruitOfVine : Cup → Prop)
    (wine : containsWine mixedCup)
    (water : containsWater mixedCup)
    (substitution : containsWater waterOnly ∧ ¬ containsWine waterOnly)
    (vine : ∀ c, containsWine c → accordsWithFruitOfVine c)
    (presupposition : ∀ c, accordsWithFruitOfVine c → containsWine c) :
    (accordsWithFruitOfVine mixedCup ∧ containsWater mixedCup) ∧ (¬ accordsWithFruitOfVine waterOnly ∧ mixedCup ≠ waterOnly) ∧ ¬ (∀ c, accordsWithFruitOfVine c → ¬ containsWater c) := by
  have conforms := vine mixedCup wine
  have excluded : ¬ accordsWithFruitOfVine waterOnly := fun h => substitution.2 (presupposition waterOnly h)
  have distinct : mixedCup ≠ waterOnly := fun eq => substitution.2 (eq ▸ wine)
  exact ⟨⟨conforms,water⟩,⟨excluded,distinct⟩,fun all => all mixedCup conforms water⟩

/-- IV.11. Lombard draws apart a rule of prescription and the stronger necessity of the ingredients in the bread. Aquinas’s ensuing commentary makes the respect explicit: water belongs to the making of bread but does not belong to the substance of wine. SCTA pl-l4d11c5-d1e124, pl-l4d11c5-d1e131, pl-l4d11c5-d1e143, pl-l4d11c5-d1e146. -/
theorem water_needed_to_make_bread_and_water_prescribed_for_the_chalice_enter_the_comparison_under_different_respects {Case : Type}
    (wineOnly waterOnly flourOnly : Case)
    (valid mixed required containsWine isBread bakedFromFlourAndWater : Case → Prop)
    (report : valid wineOnly)
    (missing : ¬ mixed wineOnly)
    (duty : required wineOnly)
    (wineRequirement : ∀ c, valid c → containsWine c)
    (noWine : ¬ containsWine waterOnly)
    (recipe : ∀ c, isBread c → bakedFromFlourAndWater c)
    (flour : ¬ bakedFromFlourAndWater flourOnly) :
    (required wineOnly ∧ valid wineOnly ∧ ¬ mixed wineOnly) ∧ (¬ valid waterOnly ∧ ¬ isBread flourOnly) ∧ ¬ (∀ c, valid c → mixed c) := by
  have cases := the_reported_exception_for_an_ignorant_omission_of_water_does_not_make_water_alone_sufficient wineOnly waterOnly valid mixed required containsWine report missing duty wineRequirement noWine
  have noBread : ¬ isBread flourOnly := fun h => flour (recipe flourOnly h)
  exact ⟨⟨cases.1.1,report,missing⟩,⟨cases.2,noBread⟩,cases.1.2⟩

/-- IV.10. Augustine Tractate 30.1 allows one place with potest. Gerhoh explicitly reports both readings. The transmitted oportet in the objection strengthens the modal claim if it is read as a necessary restriction. SCTA pl-l4d10c1-d1e131. -/
theorem the_possibility_of_one_bodily_location_does_not_by_itself_entail_the_necessity_claim_in_the_scholastic_objection {Case : Type}
    (single alternative : Case)
    (admissible restrictedToOne : Case → Prop)
    (first : admissible single ∧ restrictedToOne single)
    (comparison : admissible alternative ∧ ¬ restrictedToOne alternative) :
    (∃ c, admissible c ∧ restrictedToOne c) ∧ ¬ (∀ c, admissible c → restrictedToOne c) ∧ single ≠ alternative := by
  have separate : single ≠ alternative := fun eq => comparison.2 (eq ▸ first.2)
  exact ⟨⟨single,first⟩,fun required => comparison.2 (required alternative comparison.1),separate⟩

/-- IV.10. Lombard distinguishes truth as divinity everywhere and truth as the true body present wherever the rite is celebrated. Augustine’s letter to Dardanus supplies the personal predication according to different natures. SCTA pl-l4d10c1-d1e131, pl-l4d10c1-d1e140, pl-l4d10c1-d1e171, pl-l4d10c1-d1e177. -/
theorem the_universality_of_divine_truth_and_the_presence_of_the_true_body_at_celebrating_altars_have_different_conditions {Place : Type}
    (heaven altar elsewhere : Place)
    (visibleHuman sacramental divineTruth celebrates : Place → Prop)
    (distinct : altar ≠ heaven)
    (visible : ∀ p, visibleHuman p → p = heaven)
    (celebration : celebrates altar)
    (rite : ∀ p, celebrates p → sacramental p)
    (divinity : ∀ p, divineTruth p)
    (outside : ¬ celebrates elsewhere) :
    (divineTruth altar ∧ sacramental altar ∧ ¬ visibleHuman altar) ∧ (divineTruth elsewhere ∧ ¬ celebrates elsewhere) ∧ ¬ (∀ p, sacramental p → visibleHuman p) ∧ ¬ (∀ p, divineTruth p → celebrates p) := by
  have atAltar := rite altar celebration
  have localized := unique_visible_human_location_is_consistent_with_presence_under_another_appearance heaven altar visibleHuman sacramental distinct visible atAltar
  exact ⟨⟨divinity altar,atAltar,localized.1⟩,⟨divinity elsewhere,outside⟩,localized.2,fun all => outside (all elsewhere (divinity elsewhere))⟩

/-- IV.10. The Master places Augustine’s Tractate 27.6 and his exposition of Psalm 98.9 next to each other. A carnal reading changes the hearer’s benefit without changing the character of Christ’s words. SCTA pl-l4d10c1-d1e121, pl-l4d10c1-d1e152. -/
theorem one_life_giving_discourse_can_retain_its_character_when_the_hearer_who_reads_it_carnally_fails_to_benefit {Hearer Saying : Type}
    (faithful carnal : Hearer)
    (words : Saying)
    (lifeGiving : Saying → Prop)
    (spiritual receivesFruit : Hearer → Saying → Prop)
    (utterance : lifeGiving words)
    (hears : spiritual faithful words)
    (misreads : ¬ spiritual carnal words)
    (benefit : ∀ h s, lifeGiving s → (receivesFruit h s ↔ spiritual h s)) :
    (lifeGiving words ∧ receivesFruit faithful words ∧ ¬ receivesFruit carnal words) ∧ faithful ≠ carnal ∧ ¬ (∀ s, lifeGiving s → ∀ h, receivesFruit h s) := by
  have rule := fun h => benefit h words utterance
  have failure : ¬ receivesFruit carnal words := fun f => misreads ((rule carnal).1 f)
  exact ⟨⟨utterance,(rule faithful).2 hears,failure⟩,fun eq => misreads (eq ▸ hears),fun all => failure (all words utterance carnal)⟩

/-- IV.10. In the fuller source of the Psalm quotation the earthly flesh assumed by the Word explains both the footstool and the adoration preceding reception. The end of the worship is the divine person. SCTA pl-l4d10c1-d1e121, pl-l4d10c1-d1e165. -/
theorem the_psalms_footstool_can_be_adored_before_communion_without_making_earth_considered_alone_the_end_of_worship {Person Act : Type}
    (word : Person)
    (adoration : Act)
    (target : Act → Person)
    (creator merelyCreated : Person → Prop)
    (idolatrousOnTheseGrounds : Act → Prop)
    (believer : Person)
    (receives adoresBefore : Person → Prop)
    (directed : target adoration = word)
    (deity : creator word)
    (division : ∀ p, creator p → ¬ merelyCreated p)
    (objection : ∀ x, idolatrousOnTheseGrounds x → merelyCreated (target x))
    (eats : receives believer)
    (priorWorship : ∀ p, receives p → adoresBefore p) :
    (creator (target adoration) ∧ ¬ idolatrousOnTheseGrounds adoration) ∧ adoresBefore believer ∧ ¬ (∀ x, target x = word → idolatrousOnTheseGrounds x) := by
  have ground := the_creature_only_objection_depends_on_the_recipient_being_the_created_nature_alone word adoration target creator merelyCreated idolatrousOnTheseGrounds directed deity division objection
  exact ⟨ground,priorWorship believer eats,fun rule => ground.2 (rule adoration directed)⟩

/-- IV.10. Augustine Tractate 50.12–13 reads John 12:8 first with reference to Judas and the faithful, then of Christ’s bodily departure. Lombard uses the latter reading against an unrestricted loss of presence. SCTA pl-l4d10c1-d1e146, pl-l4d10c1-d1e174. -/
theorem the_warning_to_judas_and_the_departure_from_the_disciples_visible_company_supply_two_readings_of_not_always_having_christ {Person Stage : Type}
    (disciple judas : Person)
    (before after : Stage)
    (company : Person → Stage → Prop)
    (holdsByFaith finallyHas outwardlyParticipates : Person → Prop)
    (earth : company disciple before)
    (ascension : ¬ company disciple after)
    (believer : holdsByFaith disciple ∧ finallyHas disciple)
    (table : outwardlyParticipates judas)
    (warning : ¬ finallyHas judas) :
    (company disciple before ∧ ¬ company disciple after ∧ holdsByFaith disciple) ∧ (outwardlyParticipates judas ∧ ¬ finallyHas judas) ∧ ¬ (∀ p, ¬ company p after → ¬ finallyHas p) ∧ ¬ (∀ p, outwardlyParticipates p → finallyHas p) := by
  exact ⟨⟨earth,ascension,believer.1⟩,⟨table,warning⟩,fun loss => loss disciple ascension believer.2,fun secure => warning (secure judas table)⟩

/-- IV.10. The first concluding objection asks who would dare to eat his Lord. Its wording recurs with a reply in IV.12 and Augustine’s Sermon 132/A. The master of the meal gives himself and invites his servants. Reverence can coexist with accepting the invitation under its conditions. SCTA pl-l4d10c1-d1e217. -/
theorem the_lords_invitation_to_his_own_table_excludes_the_claim_that_no_servant_may_approach_him_as_food {Person : Type}
    (communicant : Person)
    (servant called prepared permitted : Person → Prop)
    (offersSelf : Prop)
    (host : offersSelf)
    (disciple : servant communicant)
    (invitation : ∀ p, servant p → called p)
    (ready : prepared communicant)
    (authority : ∀ p, offersSelf → called p → prepared p → permitted p) :
    (servant communicant ∧ called communicant ∧ permitted communicant) ∧ ¬ (∀ p, servant p → ¬ permitted p) ∧ (∀ p, servant p → prepared p → permitted p) := by
  have summoned := invitation communicant disciple
  have allowed := authority communicant host summoned ready
  exact ⟨⟨disciple,summoned,allowed⟩,fun ban => ban communicant disciple allowed,fun p subject aptitude => authority p host (invitation p subject) aptitude⟩

/-- IV.11. IV.11 answers the second question with which IV.10 c.1 closed: conversion of what is offered into an already formed body does not mean generating the body afresh. The personal invitation provides an answer to the first question. These depend on different premises. SCTA pl-l4d11c1-d1e125, pl-l4d11c1-d1e128. -/
theorem accepting_the_lords_invitation_and_converting_the_gift_do_not_require_producing_another_body_from_the_daily_offerings {Person Event : Type}
    (recipient : Person)
    (conception consecration : Event)
    (servant called prepared permitted : Person → Prop)
    (formsBody convertsGift : Event → Prop)
    (offersSelf : Prop)
    (host : offersSelf)
    (disciple : servant recipient)
    (invitation : ∀ p, servant p → called p)
    (ready : prepared recipient)
    (authority : ∀ p, offersSelf → called p → prepared p → permitted p)
    (birth : formsBody conception)
    (change : convertsGift consecration)
    (prior : ¬ formsBody consecration) :
    (permitted recipient ∧ ¬ (∀ p, servant p → ¬ permitted p)) ∧ (convertsGift consecration ∧ ¬ formsBody consecration ∧ conception ≠ consecration) ∧ ¬ (∀ e, convertsGift e → formsBody e) := by
  have table := the_lords_invitation_to_his_own_table_excludes_the_claim_that_no_servant_may_approach_him_as_food recipient servant called prepared permitted offersSelf host disciple invitation ready authority
  have formation := conversion_toward_an_already_formed_body_differs_from_supplying_new_material_for_its_formation conception consecration formsBody convertsGift birth change prior
  exact ⟨⟨table.1.2.2,table.2.1⟩,⟨change,prior,formation.1⟩,formation.2⟩

end Lombard
