import Scholasticism.Aquinas.TertiaEucharisticParticipation
import Scholasticism.Aquinas.ThoseForWhomOneOffersAndTheTwoEffectsInReception

namespace Aquinas.TheSignAloneAndUnionByFaithOrVision

/-- III.80.1, arg. 1. The objector brings John 3 and John 6 together. Calling both gifts spiritual yields his conclusion only under a rule transferring distinctions of use from one rite to the other. -/
theorem the_inference_from_spiritual_rebirth_to_spiritual_food_presupposes_that_the_two_rites_have_the_same_distinctions_of_use
    {R : Type}
    (baptism eucharist : R)
    (spiritual admitsTwo : R → Prop)
    (rebirth : spiritual baptism)
    (food : spiritual eucharist)
    (precedent : ¬ admitsTwo baptism)
    (parallel : ∀ r s, spiritual r → spiritual s → admitsTwo r → admitsTwo s) :
    ¬ admitsTwo eucharist := fun h => precedent (parallel _ _ food rebirth h)

/-- III.80.1, ad 1. Aquinas grants a difference between sign alone and its full effect also at baptism. Even a recipient who lacks the final reality can receive a character. For the Eucharist consecration precedes either use. -/
theorem receiving_a_baptismal_character_and_attaining_the_full_effect_of_the_rite_have_different_extensions
    {P : Type}
    (baptized : P)
    (received imprinted graced : P → Prop)
    (washing : received baptized)
    (character : ∀ p, received p → imprinted p)
    (obstacle : ¬ graced baptized) :
    imprinted baptized ∧ ¬ (∀ p, imprinted p → graced p) := ⟨character _ washing,fun h => obstacle (h _ (character _ washing))⟩

/-- III.80.1, arg. 2. The objector takes specification from the end to preclude a division. The inferential burden falls on passing from being ordered to the end to attaining it. -/
theorem taking_every_sacramental_eating_as_attaining_its_end_would_exclude_a_case_of_merely_outward_eating
    {P : Type}
    (outward ordered attains : P → Prop)
    (finality : ∀ p, outward p → ordered p)
    (success : ∀ p, ordered p → attains p) :
    ¬ (∃ p, outward p ∧ ¬ attains p) := fun ⟨_,e,h⟩ => h (success _ (finality _ e))

/-- III.80.1, ad 2. The opposed term in the division is restricted to the imperfect use. The outward act that attains the end falls within the successful class. -/
theorem successful_outward_reception_belongs_to_spiritual_eating_while_outward_reception_alone_excludes_it
    {P : Type}
    (outward spiritual : P → Prop)
    (successful signAlone : P → Prop)
    (fruitful : ∀ p, successful p ↔ outward p ∧ spiritual p)
    (imperfect : ∀ p, signAlone p ↔ outward p ∧ ¬ spiritual p) :
    (∀ p, successful p → spiritual p) ∧ (∀ p, signAlone p → ¬ successful p) := ⟨fun p h => ((fruitful p).mp h).2,fun p h k => ((imperfect p).mp h).2 (((fruitful p).mp k).2)⟩

/-- III.80.1, arg. 3. The objection treats the fathers before institution as a reductio and asks why the actual rite would still be needed. Its first conclusion depends on the necessity claim. -/
theorem a_case_of_earlier_spiritual_eating_would_be_excluded_by_the_claim_that_such_eating_requires_the_instituted_rite
    {P : Type}
    (father : P)
    (outward spiritual : P → Prop)
    (earlier : ¬ outward father)
    (requirement : ∀ p, spiritual p → outward p) :
    ¬ spiritual father := fun h => earlier (requirement _ h)

/-- III.80.1, ad 3. Aquinas distinguishes the fathers under a figure from a person desiring an instituted sacrament. The latter supplies the specific proof. Actual reception can still bring the effect more fully. -/
theorem spiritual_nourishment_of_a_person_desiring_reception_before_the_meal_supplies_one_witness_against_the_universal_necessity_claim
    {P : Type}
    (candidate : P)
    (desires incorporated nourished orally : P → Prop)
    (desire : desires candidate)
    (incorporation : ∀ p, desires p → incorporated p)
    (food : ∀ p, incorporated p → nourished p)
    (earlier : ¬ orally candidate) :
    (incorporated candidate ∧ nourished candidate) ∧ ¬ (∀ p, nourished p → orally p) := Aquinas.TheNecessaryUnityAndTheChildBeforeTheFirstCommunion.incorporation_into_christ_by_desire_supplies_a_way_of_nourishment_that_corporeal_ingestion_does_not_model candidate desires incorporated nourished orally desire incorporation food earlier

/-- III.80.1, s. c.. The gloss on 1 Corinthians 11 distinguishes two modes. Lombard gives the positive and adverse instances that show why neither description universally entails the other. -/
theorem the_glosss_two_modes_make_room_for_both_directions_of_difference_between_outward_eating_and_its_spiritual_effect
    {P : Type}
    (member unworthy : P)
    (sacramental spiritual : P → Prop)
    (joined : spiritual member)
    (absent : ¬ sacramental member)
    (external : sacramental unworthy)
    (discord : ¬ spiritual unworthy) :
    ¬ (∀ p, spiritual p → sacramental p) ∧ ¬ (∀ p, sacramental p → spiritual p) := Lombard.the_two_senses_of_eating_allow_the_apparent_contradiction_in_both_directions member unworthy sacramental spiritual joined absent external discord

/-- III.80.1, co.. Perfect reception joins the rite to its fruit in faith and charity. The obstacle in the second recipient separates the actual use from that fruit. -/
theorem two_people_can_both_receive_the_rite_while_only_one_is_joined_to_christ_in_the_manner_signified
    {P : Type}
    (first second : P)
    (eats faith charity united : P → Prop)
    (common : eats first ∧ eats second)
    (disposition : faith first ∧ charity first)
    (meaning : ∀ p, united p ↔ faith p ∧ charity p)
    (obstacle : ¬ charity second) :
    (eats first ∧ united first) ∧ (eats second ∧ ¬ united second) ∧ first ≠ second := by
  have yes := (meaning first).mpr disposition
  have no : ¬ united second := fun h => obstacle (((meaning second).mp h).2)
  exact ⟨⟨common.1,yes⟩,⟨common.2,no⟩,fun h => no (h ▸ yes)⟩

/-- III.80.2, arg. 1. The Psalm names angelic bread. The gloss identifies the bread with Christ. These claims determine what is eaten without yet specifying the sacramental mode. -/
theorem the_name_bread_of_angels_supports_angelic_nourishment_given_the_christological_reading_of_the_psalm
    {A F : Type}
    (angel : A)
    (bread christ : F)
    (nourishes : F → A → Prop)
    (psalm : nourishes bread angel)
    (gloss : bread = christ) :
    nourishes christ angel := gloss ▸ psalm

/-- III.80.2, ad 1. Aquinas treats open enjoyment of Christ as the final cause of human reception under the sign, and explains the priority of the name bread of angels. -/
theorem the_shared_object_of_beatific_enjoyment_and_sacramental_reception_does_not_identify_their_respective_modes
    {M G : Type}
    (vision sign : M)
    (christ : G)
    (objectOf : M → G)
    (orderedTo : M → M → Prop)
    (glory : objectOf vision = christ)
    (way : objectOf sign = christ)
    (finality : orderedTo sign vision)
    (asymmetry : ¬ orderedTo vision sign) :
    objectOf sign = objectOf vision ∧ sign ≠ vision := ⟨way.trans glory.symm,fun h => asymmetry (h ▸ finality)⟩

/-- III.80.2, arg. 2. Augustine explains the food as fellowship of Christ and his members. The objector includes angels in that body, then draws a conclusion about spiritual eating. -/
theorem including_angels_in_the_fellowship_denoted_by_the_meal_gives_the_objection_only_on_a_uniform_reading_of_participation
    {P : Type}
    (angel : P)
    (fellowship eats : P → Prop)
    (member : fellowship angel)
    (transfer : ∀ p, fellowship p → eats p) :
    eats angel := transfer _ member

/-- III.80.2, ad 2. Aquinas distinguishes the pilgrim’s faith, seeing in a mirror, from the blessed angel’s open vision. The common body does not erase this difference. -/
theorem a_shared_fellowship_accessible_by_faith_or_by_vision_does_not_require_sacramental_signs_for_all_its_members
    {P : Type}
    (pilgrim angel : P)
    (member believes beholds usesSigns : P → Prop)
    (both : member pilgrim ∧ member angel)
    (way : believes pilgrim)
    (sacrament : ∀ p, believes p → usesSigns p)
    (sight : beholds angel)
    (immediate : ∀ p, beholds p → ¬ usesSigns p) :
    (member pilgrim ∧ usesSigns pilgrim) ∧ (member angel ∧ ¬ usesSigns angel) ∧ ¬ (∀ p, member p → usesSigns p) := by
  have no := immediate _ sight
  exact ⟨⟨both.1,sacrament _ way⟩,⟨both.2,no⟩,fun h => no (h _ both.2)⟩

/-- III.80.2, arg. 3. The inference from John 6 is valid for a sense of eating defined by mutual abiding in Christ. Its relation to the sacramental mode remains to be determined. -/
theorem mutual_abiding_in_charity_applies_to_angels_under_the_johannine_description_of_spiritual_eating
    {P : Type}
    (angel : P)
    (abidesInChrist christAbides eats : P → Prop)
    (union : abidesInChrist angel ∧ christAbides angel)
    (reading : ∀ p, abidesInChrist p → christAbides p → eats p) :
    eats angel := reading _ union.1 union.2

/-- III.80.2, ad 3. The reply distinguishes the condition by which Christ abides in each. The common relation cannot by itself establish a common mode. -/
theorem the_same_mutual_abiding_can_hold_in_two_persons_while_its_mode_differs_between_faith_and_open_vision
    {P M : Type}
    (pilgrim angel : P)
    (faith vision : M)
    (mode : P → M)
    (united : P → Prop)
    (both : united pilgrim ∧ united angel)
    (way : mode pilgrim = faith)
    (glory : mode angel = vision)
    (distinct : faith ≠ vision) :
    ¬ (∀ p q, united p → united q → mode p = mode q) := fun h => distinct (way.symm.trans ((h _ _ both.1 both.2).trans glory))

/-- III.80.2, s. c.. Aquinas supplies the premise that angels do not approach the altar as prospective recipients. The conclusion concerns this mode of spiritual eating. -/
theorem augustines_exhortation_to_approach_the_altar_with_innocence_has_a_scope_that_excludes_angelic_communion_at_the_altar
    {P : Type}
    (angel : P)
    (comesToReceive eatsFromAltar : P → Prop)
    (angelic : ¬ comesToReceive angel)
    (localSense : ∀ p, eatsFromAltar p → comesToReceive p) :
    ¬ eatsFromAltar angel := fun h => angelic (localSense _ h)

/-- III.80.2, co.. Once open vision supplies union in perfected charity, the sacramental mode of faith and desire no longer conditions angelic enjoyment. The narrower predicate eating this sacrament therefore has a different extension. -/
theorem the_angel_who_feeds_on_christ_by_vision_is_a_counterexample_to_requiring_a_sacramental_sign_of_every_spiritual_eater
    {P : Type}
    (angel : P)
    (vision feeds sign : P → Prop)
    (openSight : vision angel)
    (enjoyment : ∀ p, vision p → feeds p)
    (immediacy : ∀ p, vision p → ¬ sign p) :
    feeds angel ∧ ¬ (∀ p, feeds p → sign p) := by
  have witness :=  Aquinas.Tertia.angelic_participation_in_christ_does_not_require_belief_under_sensible_signs P angel vision feeds sign openSight enjoyment immediacy
  exact ⟨witness.1,fun h => witness.2 (h _ witness.1)⟩

end Aquinas.TheSignAloneAndUnionByFaithOrVision
