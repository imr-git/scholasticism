import Scholasticism.Aquinas.TheEndsAndDistinctionsOfMosaicOfferings

namespace Aquinas.TheSanctuaryItsSignsAndTheSacredCalendar

/-- I-II.102.4, arg. 1. Acts 17:24 supplies the negative premise about containment. The objection adds a claim about the necessary purpose of a designated building. -/
theorem pauls_denial_that_god_dwells_in_handmade_temples_excludes_a_sanctuary_only_if_every_use_for_worship_requires_such_containment
    {B : Type}
    (temple : B)
    (containsGod orderedToWorship : B → Prop)
    (acts : ¬ containsGod temple)
    (purpose : ∀ b, orderedToWorship b → containsGod b) :
    ¬ orderedToWorship temple := fun h => acts (purpose temple h)

/-- I-II.102.4, ad 1. First Kings 8 joins a denial of containment with a petition concerning prayers offered there. A place addressed to embodied worshippers can serve its end without enclosing its divine object. -/
theorem solomons_appeal_to_the_name_and_to_prayer_in_the_dedicated_house_is_compatible_with_the_inability_of_heaven_to_contain_god
    {B : Type}
    (temple heaven : B)
    (containsGod manifestsName gathersPrayer servesWorship : B → Prop)
    (solomon : ¬ containsGod heaven ∧ ¬ containsGod temple)
    (nameAndPrayer : manifestsName temple ∧ gathersPrayer temple)
    (purpose : ∀ b, manifestsName b → gathersPrayer b → servesWorship b) :
    (servesWorship temple ∧ ¬ containsGod temple) ∧ ¬ containsGod heaven ∧ ¬ (∀ b, servesWorship b → containsGod b) := by
  have service := purpose temple nameAndPrayer.1 nameAndPrayer.2
  exact ⟨⟨service,solomon.2⟩,solomon.1,fun all => solomon.2 (all temple service)⟩

/-- I-II.102.4, arg. 2. The tent signifies the old state. The objection assumes every replacement of the sign brings the state it signifies to its fulfillment. -/
theorem the_claim_that_no_temple_should_replace_the_tent_before_christ_depends_on_identifying_a_change_of_housing_with_fulfillment_of_the_law
    {T : Type}
    (timeOfSolomon : T)
    (fulfilled replacedTent : T → Prop)
    (beforeChrist : ¬ fulfilled timeOfSolomon)
    (transfer : ∀ t, replacedTent t → fulfilled t) :
    ¬ replacedTent timeOfSolomon := fun h => beforeChrist (transfer timeOfSolomon h)

/-- I-II.102.4, ad 2. The historical condition of the people can change without consummating the law. The mobile and lasting buildings also support a typology of present pilgrimage and settled future life. -/
theorem a_change_from_journey_to_settlement_can_explain_the_temple_before_fulfillment_of_the_law_in_christ
    {T : Type}
    (wilderness solomon : T)
    (settled permanentHouse fulfilled : T → Prop)
    (journey : ¬ settled wilderness)
    (rest : settled solomon)
    (thenBuild : ∀ t, settled t → permanentHouse t)
    (beforeChrist : ¬ fulfilled solomon) :
    (permanentHouse solomon ∧ ¬ fulfilled solomon) ∧ wilderness ≠ solomon ∧ ¬ (∀ t, permanentHouse t → fulfilled t) := by
  have house := thenBuild solomon rest
  exact ⟨⟨house,beforeChrist⟩,fun e => journey (e.symm ▸ rest),fun all => beforeChrist (all solomon house)⟩

/-- I-II.102.4, arg. 3. The objection reasons that more places advance the same divine worship. The institutional setting changes between its example and its conclusion. -/
theorem the_inference_from_many_christian_altars_to_many_ancient_sanctuaries_needs_the_same_rule_of_increase_in_both_covenants
    {C : Type}
    (older newer : C)
    (promotes allowsMany : C → Prop)
    (endDatum : promotes older ∧ promotes newer)
    (christian : allowsMany newer)
    (transfer : ∀ x y, promotes x → promotes y → allowsMany x → allowsMany y) :
    allowsMany older := transfer newer older endDatum.2 endDatum.1 christian

/-- I-II.102.4, ad 3. The reply distinguishes the earlier distribution between altar and synagogues from the Christian place combining sacrifice and instruction. Two distinct places for teaching rule out transferring the temple’s uniqueness to all worship. -/
theorem one_ancient_sacrificial_sanctuary_can_coexist_with_several_synagogues_for_instruction_and_prayer
    {B : Type}
    (temple synagogue other : B)
    (sacrifices teaches prays : B → Prop)
    (altar : sacrifices temple)
    (onlyAltar : ∀ b, sacrifices b → b = temple)
    (gatherings : (teaches synagogue ∧ prays synagogue) ∧ (teaches other ∧ prays other))
    (two : synagogue ≠ other) :
    (∀ a b, sacrifices a → sacrifices b → a = b) ∧ (∃ a b, teaches a ∧ prays a ∧ teaches b ∧ prays b ∧ a ≠ b) ∧ sacrifices temple := ⟨fun a b ha hb => (onlyAltar a ha).trans (onlyAltar b hb).symm,⟨synagogue,other,gatherings.1.1,gatherings.1.2,gatherings.2.1,gatherings.2.2,two⟩,altar⟩

/-- I-II.102.4, arg. 4. The objection moves from a predicate of God to an architectural predicate of the sign. -/
theorem divine_simplicity_excludes_a_divided_tabernacle_only_if_a_building_that_honors_a_simple_object_must_be_structurally_simple
    {B : Type}
    (tent : B)
    (honorsSimple undivided : B → Prop)
    (objectDatum : honorsSimple tent)
    (transfer : ∀ b, honorsSimple b → undivided b) :
    undivided tent := transfer tent objectDatum

/-- I-II.102.4, ad 4. The inner and outer sanctuaries figure spiritual substances and the corporeal world in one reading, heavenly glory and the condition of the old law in another. The distinction belongs to what God governs. -/
theorem one_sanctuary_can_profess_divine_unity_while_its_distinct_parts_represent_a_division_among_things_subject_to_god
    {B T : Type}
    (sanctuary inner outer : B)
    (spiritual corporeal : T)
    (professesUnity partOfSanctuary : B → Prop)
    (refersTo : B → T)
    (divided : B → Prop)
    (wholeDatum : professesUnity sanctuary)
    (parts : partOfSanctuary inner ∧ partOfSanctuary outer)
    (reference : refersTo inner = spiritual ∧ refersTo outer = corporeal)
    (different : spiritual ≠ corporeal)
    (distinction : ∀ a b, partOfSanctuary a → partOfSanctuary b → a ≠ b → divided sanctuary) :
    (professesUnity sanctuary ∧ divided sanctuary) ∧ inner ≠ outer := by
  have h : inner ≠ outer := by
    intro e
    exact different (reference.1.symm.trans ((congrArg refersTo e).trans reference.2))
  exact ⟨⟨wholeDatum,distinction inner outer parts.1 parts.2 h⟩,h⟩

/-- I-II.102.4, arg. 5. The first-mover argument takes its astronomy from Aquinas’s setting. It assumes worship should face the point where the effect first appears. -/
theorem the_eastern_appearance_of_the_first_motion_implies_an_eastward_orientation_only_under_a_rule_of_facing_its_visible_sign
    {D : Type}
    (east : D)
    (displaysFirstMotion shouldFace : D → Prop)
    (cosmology : displaysFirstMotion east)
    (orientation : ∀ d, displaysFirstMotion d → shouldFace d) :
    shouldFace east := orientation east cosmology

/-- I-II.102.4, ad 5. Ezekiel 8 supplies the direction of the prohibited worship. Aquinas adds a figural reading by relating the setting sun to Christ’s death. -/
theorem ezekiels_worshippers_face_sunrise_with_their_backs_to_the_temple_which_explains_the_contrary_orientation_under_the_ancient_rule
    {D : Type}
    (east west : D)
    (facesSun marksPassion fitting : D → Prop)
    (ezekiel : facesSun east)
    (correction : ∀ d, facesSun d → ¬ fitting d)
    (sunset : marksPassion west)
    (figure : ∀ d, marksPassion d → fitting d) :
    (¬ fitting east ∧ fitting west) ∧ east ≠ west := by
  have noEast := correction east ezekiel
  have yesWest := figure west sunset
  exact ⟨⟨noEast,yesWest⟩,fun e => noEast (e.symm ▸ yesWest)⟩

/-- I-II.102.4, arg. 6. The objection places Exodus 20 next to the sculpted cherubim of Exodus 25. Both texts must fit the proposed scope of the first precept. -/
theorem the_commanded_sculpture_in_the_ark_contradicts_a_reading_of_exodus_twenty_that_prohibits_every_sculpture_whatever_its_use
    {I : Type}
    (cherub : I)
    (sculpted commanded prohibited : I → Prop)
    (ark : sculpted cherub ∧ commanded cherub)
    (consistency : ∀ i, commanded i → ¬ prohibited i) :
    ¬ (∀ i, sculpted i → prohibited i) := fun all => consistency cherub ark.2 (all cherub ark.1)

/-- I-II.102.4, ad 6. Exodus gives cherubim and Isaiah gives seraphim. Aquinas moves between the two names in this reply. The earlier proof on the prohibition of images supplies their noncultic use. The new conclusion identifies their ministry and the invisibility of the one seated. -/
theorem the_two_figures_beside_the_mercy_seat_indicate_ministering_spirits_and_supply_no_image_of_the_incomprehensible_god
    {I N : Type}
    (invented portrait figure : I)
    (seraphim cherubim : N)
    (model worshipped prohibited represented commanded minister imagesGod : I → Prop)
    (named : N → I → Prop)
    (invention : ¬ model invented)
    (likeness : model portrait)
    (firstCult : worshipped invented)
    (secondCult : worshipped portrait)
    (law : ∀ x, worshipped x → prohibited x)
    (ark : commanded figure)
    (image : represented figure)
    (coherent : ∀ x, commanded x → ¬ prohibited x)
    (isaiah : named seraphim figure)
    (exodus : named cherubim figure)
    (terms : seraphim ≠ cherubim)
    (place : minister figure)
    (invisible : ∀ x, minister x → ¬ imagesGod x) :
    (minister figure ∧ ¬ imagesGod figure ∧ ¬ worshipped figure) ∧ (named cherubim figure ∧ named seraphim figure) ∧ ¬ (∀ x, represented x → prohibited x) := by
  have signs := Aquinas.TheNumberingOfTheTenWordsAndTheImagesOfTheSanctuary.the_sanctuary_image_named_differently_in_aquinas_and_exodus_still_supplies_a_counterexample_to_prohibiting_all_representation invented portrait figure seraphim cherubim model worshipped prohibited represented commanded named invention likeness firstCult secondCult law ark image coherent isaiah exodus terms
  exact ⟨⟨place,invisible figure place,signs.2.1⟩,⟨signs.1.2.1,signs.1.1⟩,signs.2.2⟩

/-- I-II.102.4, arg. 7. The objection places the altar in Exodus 20 beside the wood covered in metal in Exodus 27 and 30. It further asks about the prohibition of steps. -/
theorem the_alleged_contradiction_between_two_altars_requires_the_first_material_prescription_to_bind_every_later_setting
    {B : Type}
    (tabernacleAltar : B)
    (altar madeOfEarth : B → Prop)
    (structureDatum : altar tabernacleAltar ∧ ¬ madeOfEarth tabernacleAltar) :
    ¬ (∀ b, altar b → madeOfEarth b) := fun all => structureDatum.2 (all tabernacleAltar structureDatum.1)

/-- I-II.102.4, ad 7. The reply distinguishes the first institution from the tabernacle and distinguishes the two altars within it. The rule of avoiding misleading public display can hold while a gold altar remains in priestly view. -/
theorem the_public_bronze_altar_and_the_gold_altar_seen_by_priests_have_different_audiences_under_a_common_precaution_about_idolatry
    {B : Type}
    (bronze gold : B)
    (publicView goldSurface priestView : B → Prop)
    (outside : publicView bronze ∧ ¬ goldSurface bronze)
    (inside : priestView gold ∧ goldSurface gold)
    (precaution : ∀ b, publicView b → ¬ goldSurface b) :
    (publicView bronze ∧ priestView gold ∧ ¬ publicView gold) ∧ bronze ≠ gold ∧ ¬ (∀ b, priestView b → publicView b) := by
  have hiddenGold := fun (h : publicView gold) => precaution gold h inside.2
  exact ⟨⟨outside.1,inside.1,hiddenGold⟩,fun e => hiddenGold (e ▸ outside.1),fun all => hiddenGold (all gold inside.1)⟩

/-- I-II.102.4, arg. 8. The objector treats the need to cover the building as an exhaustive criterion, then applies the principle that the divine work has nothing superfluous. -/
theorem one_covering_sufficient_for_shelter_makes_additional_coverings_superfluous_only_if_shelter_is_the_whole_purpose
    {L : Type}
    (added : L)
    (requiredForShelter servesFurtherEnd : L → Prop)
    (sufficient : ¬ requiredForShelter added)
    (singleEnd : ∀ l, servesFurtherEnd l → requiredForShelter l) :
    ¬ servesFurtherEnd added := fun h => sufficient (singleEnd added h)

/-- I-II.102.4, ad 8. The curtains adorn the interior and the outer fabric meets weather. The reply also reads the coverings as virtues of the faithful and qualities required in teachers. -/
theorem an_interior_hanging_can_serve_ornament_while_an_exterior_cover_serves_protection_so_one_sheltering_layer_does_not_exhaust_the_design
    {L : Type}
    (hanging outerCover : L)
    (adorns shieldsWeather useful : L → Prop)
    (interior : adorns hanging ∧ ¬ shieldsWeather hanging)
    (exterior : shieldsWeather outerCover)
    (aims : ∀ l, adorns l ∨ shieldsWeather l → useful l) :
    (useful hanging ∧ useful outerCover) ∧ hanging ≠ outerCover ∧ ¬ (∀ l, useful l → shieldsWeather l) := by
  have a := aims hanging (Or.inl interior.1)
  exact ⟨⟨a,aims outerCover (Or.inr exterior)⟩,fun e => interior.2 (e.symm ▸ exterior),fun all => interior.2 (all hanging a)⟩

/-- I-II.102.4, arg. 9. An inanimate vessel cannot have the holiness of a person. The objection identifies the sign’s subject with the bearer of the interior perfection. -/
theorem the_absence_of_a_soul_from_a_vessel_excludes_its_consecration_if_the_sign_itself_must_possess_the_interior_holiness_it_signifies
    {B : Type}
    (vessel : B)
    (living hasInteriorHoliness consecrated : B → Prop)
    (objectDatum : ¬ living vessel)
    (subjectRule : ∀ b, hasInteriorHoliness b → living b)
    (sameSubject : ∀ b, consecrated b → hasInteriorHoliness b) :
    ¬ consecrated vessel := fun h => objectDatum (subjectRule vessel (sameSubject vessel h))

/-- I-II.102.4, ad 9. The earlier proof from the two verbs for the vessels distinguishes dedication for worship from being sacrificed. Aquinas assigns interior sanctification to the living temple of the faithful. -/
theorem the_tabernacle_vessel_can_be_dedicated_while_the_living_church_is_the_subject_of_the_sanctification_it_figures
    {B : Type}
    (vessel offering people : B)
    (dedicated sacred instrument sacrificed living inward : B → Prop)
    (figures : B → B → Prop)
    (tabernacle : dedicated vessel ∧ instrument vessel)
    (oblation : sacrificed offering)
    (lexical : ∀ b, dedicated b → sacred b)
    (division : ∀ b, instrument b → ¬ sacrificed b)
    (lifeless : ¬ living vessel)
    (livingTemple : inward people)
    (seat : ∀ b, inward b → living b)
    (typeDatum : figures vessel people) :
    (sacred vessel ∧ ¬ sacrificed vessel ∧ ¬ inward vessel) ∧ (figures vessel people ∧ living people ∧ vessel ≠ people) := by
  have frame := Aquinas.TheMultiplicityAndOfficesOfCeremonialPrecepts.the_alternative_verbs_for_the_tabernacle_vessels_support_their_dedication_without_making_each_vessel_a_sacrificial_offering vessel offering dedicated sacred instrument sacrificed tabernacle oblation lexical division
  have life := seat people livingTemple
  exact ⟨⟨frame.1.1,frame.1.2,fun h => lifeless (seat vessel h)⟩,⟨typeDatum,life,fun e => lifeless (e.symm ▸ life)⟩⟩

/-- I-II.102.4, arg. 10. Psalm 33:2 supplies the universal duty to praise. The objection transfers universality from the duty to the status of days. -/
theorem the_psalmists_continual_praise_eliminates_distinguished_festival_days_only_if_all_times_for_praise_are_alike_in_calendar_status
    {D : Type}
    (sabbath weekday : D)
    (forPraise feast : D → Prop)
    (psalm : ∀ d, forPraise d)
    (fixed : feast sabbath)
    (uniform : ∀ a b, forPraise a → forPraise b → feast a → feast b) :
    feast weekday := uniform sabbath weekday (psalm sabbath) (psalm weekday) fixed

inductive Festival where
  | daily | sabbath | newMoon | passover | pentecost | trumpets | expiation | booths | assembly
  deriving DecidableEq
inductive Interval where
  | continual | weekly | monthly | annual
  deriving DecidableEq
def periodicList : List Festival := [.sabbath, .newMoon, .passover, .pentecost, .trumpets, .expiation, .booths]
def frequency : Festival → Interval
  | .daily => .continual
  | .sabbath => .weekly
  | .newMoon => .monthly
  | _ => .annual

/-- I-II.102.4, ad 10. The explicit enumeration gives seven periodic solemnities and one continual observance. Aquinas subsequently calls the eighth-day assembly another feast. The proof tracks the boundary of his seven-item enumeration. -/
theorem the_seven_periodic_solemnities_counted_in_the_reply_have_one_weekly_one_monthly_and_five_yearly_members_apart_from_the_continual_offering_and_the_appended_assembly :
    periodicList.length = 7 ∧
    periodicList.map frequency = [.weekly, .monthly, .annual, .annual, .annual, .annual, .annual] ∧
    Festival.daily ∉ periodicList ∧ Festival.assembly ∉ periodicList ∧
    frequency .daily = .continual ∧ frequency .assembly = .annual := by decide

/-- I-II.102.4, s. c.. Hebrews 8 cites the instruction to Moses in Exodus 25. The argument passes from construction according to the pattern to intelligibility as its image. -/
theorem the_instruction_to_follow_the_pattern_on_the_mountain_gives_the_sanctuary_a_reason_in_its_relation_to_heavenly_things
    {B P : Type}
    (sanctuary : B)
    (pattern : P)
    (follows images : B → P → Prop)
    (heavenlyPattern : P → Prop)
    (hasReason : B → Prop)
    (exodus : follows sanctuary pattern)
    (hebrews : heavenlyPattern pattern)
    (model : ∀ b p, follows b p → heavenlyPattern p → images b p)
    (intelligibility : ∀ b p, images b p → hasReason b) :
    images sanctuary pattern ∧ hasReason sanctuary := by
  have image := model sanctuary pattern exodus hebrews
  exact ⟨image,intelligibility sanctuary pattern image⟩

/-- I-II.102.4, co.. The human response to a distinguished object supplies one ground of designation. Representing a determinate likeness supplies a further ground. The same reasoning pertains to times, places, vessels and ministers. -/
theorem reverence_for_a_set_apart_site_and_a_determinate_resemblance_to_what_it_figures_give_independent_purposes_for_designating_the_sanctuary
    {B T : Type}
    (sanctuary : B)
    (mystery : T)
    (setApart evokesReverence hasFiguralReason : B → Prop)
    (resembles figures : B → T → Prop)
    (distinction : setApart sanctuary)
    (disposition : ∀ b, setApart b → evokesReverence b)
    (intended : figures sanctuary mystery)
    (determination : ∀ b t, figures b t → resembles b t)
    (typology : ∀ b t, figures b t → resembles b t → hasFiguralReason b) :
    evokesReverence sanctuary ∧ resembles sanctuary mystery ∧ hasFiguralReason sanctuary := by
  have form := determination sanctuary mystery intended
  exact ⟨disposition sanctuary distinction,form,typology sanctuary mystery intended form⟩

end Aquinas.TheSanctuaryItsSignsAndTheSacredCalendar
