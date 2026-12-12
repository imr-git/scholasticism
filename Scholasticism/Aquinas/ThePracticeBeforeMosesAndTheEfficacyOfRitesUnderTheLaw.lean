import Scholasticism.Lombard.OathObligationAndGraceArguments
import Scholasticism.Aquinas.TheProfessionOfAbrahamAndTheInterpretationOfItsSign
import Scholasticism.Aquinas.MoralCeremonialObligation
import Scholasticism.Aquinas.MoralObligationRemembranceAndTheUsesOfCeremonialObservance

namespace Aquinas.ThePracticeBeforeMosesAndTheEfficacyOfRitesUnderTheLaw

/-- I-II.103.1, arg. 1. Genesis 4, 8 and 22 give offerings by Cain, Abel, Noah and Abraham. Existence of sacrifices before the law is the first step of the objection; identity of their legislative ground remains to be shown. -/
theorem four_premosaic_offerers_supply_instances_of_sacrifice_before_any_mosaic_prescription_of_their_acts
    {P : Type}
    (cain abel noah abraham : P)
    (earlier offersFruit offersFlock burntOffering sacrifices : P → Prop)
    (genesisFour : (earlier cain ∧ offersFruit cain) ∧ (earlier abel ∧ offersFlock abel))
    (genesisEight : earlier noah ∧ burntOffering noah)
    (genesisTwentyTwo : earlier abraham ∧ burntOffering abraham)
    (classification : ∀ p, offersFruit p ∨ offersFlock p ∨ burntOffering p → sacrifices p) :
    (earlier cain ∧ sacrifices cain) ∧ (earlier abel ∧ sacrifices abel) ∧ (earlier noah ∧ sacrifices noah) ∧ (earlier abraham ∧ sacrifices abraham) := ⟨⟨genesisFour.1.1,classification cain (Or.inl genesisFour.1.2)⟩,⟨genesisFour.2.1,classification abel (Or.inr (Or.inl genesisFour.2.2))⟩,⟨genesisEight.1,classification noah (Or.inr (Or.inr genesisEight.2))⟩,⟨genesisTwentyTwo.1,classification abraham (Or.inr (Or.inr genesisTwentyTwo.2))⟩⟩

/-- I-II.103.1, ad 1. The patriarchs offered from what they received, acknowledging God as source and end. The earlier distinction between worship and a Mosaic precept applies to their voluntary offerings. -/
theorem gratitude_for_what_the_patriarchs_received_can_explain_their_offering_by_devotion_before_a_positive_law_prescribes_it
    {R : Type}
    (gift : R)
    (recognizesGiver worship prescribed mosaic : R → Prop)
    (receipt : recognizesGiver gift)
    (devotion : ∀ r, recognizesGiver r → worship r)
    (history : ¬ prescribed gift)
    (legislation : ∀ r, mosaic r → prescribed r) :
    (recognizesGiver gift ∧ worship gift) ∧ ¬ mosaic gift := by
  have frame := Aquinas.MoralCeremonialObligation.worship_can_precede_ceremonial_legislation worship prescribed mosaic gift (devotion gift receipt) history legislation
  exact ⟨⟨receipt,frame.1⟩,frame.2⟩

/-- I-II.103.1, arg. 2. Genesis 13 and 28 give two distinct acts falling under the later class of sacred things. Their chronology supplies the objection’s witness. -/
theorem abrahams_altar_and_jacobs_anointed_stone_witness_the_dedication_of_places_of_worship_before_sinai
    {R : Type}
    (abraham jacob : R)
    (beforeMoses altar anointed sacred : R → Prop)
    (abrahamDatum : beforeMoses abraham ∧ altar abraham)
    (jacobDatum : beforeMoses jacob ∧ anointed jacob)
    (classification : ∀ r, altar r ∨ anointed r → sacred r) :
    (beforeMoses abraham ∧ sacred abraham) ∧ (beforeMoses jacob ∧ sacred jacob) := ⟨⟨abrahamDatum.1,classification abraham (Or.inl abrahamDatum.2)⟩,⟨jacobDatum.1,classification jacob (Or.inr jacobDatum.2)⟩⟩

/-- I-II.103.1, ad 2. The designation of a site precedes law when a worshipper judges a distinction from ordinary use fitting. -/
theorem setting_apart_a_place_on_grounds_of_reverence_does_not_require_a_statute_selecting_that_site
    {B : Type}
    (place : B)
    (setApart promotesReverence isSacred statutorilyChosen : B → Prop)
    (act : setApart place ∧ promotesReverence place)
    (dedication : ∀ b, setApart b → promotesReverence b → isSacred b)
    (date : ¬ statutorilyChosen place) :
    (isSacred place ∧ ¬ statutorilyChosen place) ∧ ¬ (∀ b, isSacred b → statutorilyChosen b) := by
  have h := dedication place act.1 act.2
  exact ⟨⟨h,date⟩,fun all => date (all place h)⟩

/-- I-II.103.1, arg. 3. Genesis 17 gives the sign, and Genesis 14 identifies Melchizedek as priest. The earlier timing of each is common to the objection and answer. -/
theorem circumcision_commanded_to_abraham_and_melchizedeks_priesthood_establish_two_kinds_of_ritual_practice_before_moses
    {R : Type}
    (circumcision melchizedek : R)
    (earlier isSign isPriesthood sacramentalExample : R → Prop)
    (genesisSeventeen : earlier circumcision ∧ isSign circumcision)
    (genesisFourteen : earlier melchizedek ∧ isPriesthood melchizedek)
    (heads : ∀ r, isSign r ∨ isPriesthood r → sacramentalExample r) :
    (earlier circumcision ∧ sacramentalExample circumcision) ∧ (earlier melchizedek ∧ sacramentalExample melchizedek) := ⟨⟨genesisSeventeen.1,heads circumcision (Or.inl genesisSeventeen.2)⟩,⟨genesisFourteen.1,heads melchizedek (Or.inr genesisFourteen.2)⟩⟩

/-- I-II.103.1, ad 3. John 7:22 expressly derives circumcision from the fathers. The Tertia’s analysis of the chronological inference identifies the extra premise which this earlier institution disproves. -/
theorem the_sign_given_to_abraham_and_observed_under_moses_refutes_the_inference_from_mosaic_observance_to_mosaic_institution
    {T : Type}
    (abraham moses : T)
    (lawDelivered signInstituted signObserved : T → Prop)
    (patriarchs : signInstituted abraham)
    (beforeMoses : ¬ lawDelivered abraham)
    (mosaicUse : lawDelivered moses ∧ signObserved moses) :
    (signInstituted abraham ∧ signObserved moses) ∧ ¬ (∀ t, signInstituted t → lawDelivered t) ∧ abraham ≠ moses := by
  have earlier := fun (onlyUnderMoses : ∀ t, signInstituted t → lawDelivered t) => Aquinas.TheProfessionOfAbrahamAndTheInterpretationOfItsSign.the_obligation_to_observe_the_law_in_galatians_fixes_the_date_of_the_sign_only_if_its_earlier_uses_are_excluded abraham lawDelivered signInstituted beforeMoses onlyUnderMoses patriarchs
  exact ⟨⟨patriarchs,mosaicUse.2⟩,earlier,fun e => beforeMoses (e.symm ▸ mosaicUse.1)⟩

/-- I-II.103.1, arg. 4. Genesis 7 distinguishes the numbers of clean and unclean animals taken into the ark. This witnesses an earlier distinction, while its application to diet is a further question. -/
theorem the_groups_of_animals_in_noahs_ark_establish_an_earlier_clean_and_unclean_distinction_without_specifying_its_legal_use
    {K : Type}
    (clean other : K)
    (markedClean collected : K → Prop)
    (noah : (collected clean ∧ markedClean clean) ∧ (collected other ∧ ¬ markedClean other)) :
    (∃ k, collected k ∧ markedClean k) ∧ (∃ k, collected k ∧ ¬ markedClean k) ∧ clean ≠ other := ⟨⟨clean,noah.1⟩,⟨other,noah.2⟩,fun e => noah.2.2 (e ▸ noah.1.2)⟩

/-- I-II.103.1, ad 4. Aquinas construes the earlier distinction primarily as sacrificial. He separately allows avoidance through local dislike or custom without a legal prohibition. -/
theorem a_kind_excluded_from_noahs_offerings_can_still_fall_under_the_general_permission_for_food_in_genesis_nine
    {K : Type}
    (other : K)
    (living forFood eligibleForOffering avoidedByCustom prohibitedFood : K → Prop)
    (ark : living other ∧ ¬ eligibleForOffering other)
    (permission : ∀ k, living k → forFood k)
    (legal : ∀ k, forFood k → ¬ prohibitedFood k)
    (customDatum : avoidedByCustom other) :
    (forFood other ∧ ¬ eligibleForOffering other) ∧ (avoidedByCustom other ∧ ¬ prohibitedFood other) ∧ ¬ (∀ k, avoidedByCustom k → prohibitedFood k) := by
  have food := permission other ark.1
  have lawful := legal other food
  exact ⟨⟨food,ark.2⟩,⟨customDatum,lawful⟩,fun all => lawful (all other customDatum)⟩

/-- I-II.103.1, s. c.. Deuteronomy 6:1 provides the instruction addressed to the people. The counterargument is limited to the determinations of the promulgated law. -/
theorem the_command_to_teach_the_mosaic_determinations_can_signal_a_new_legislative_instruction_even_when_worship_existed_earlier
    {R : Type}
    (mosaicRule : R)
    (mustTeach alreadyPubliclyTaught : R → Prop)
    (deuteronomy : mustTeach mosaicRule)
    (novelty : ∀ r, alreadyPubliclyTaught r → ¬ mustTeach r) :
    ¬ alreadyPubliclyTaught mosaicRule := fun h => novelty mosaicRule h deuteronomy

/-- I-II.103.1, co.. Aquinas allows voluntary forms and also a divine impulse in prophetic persons. The source of such an impulse is compatible with the absence of common promulgation. -/
theorem a_private_prophetic_impulse_can_determine_a_form_of_worship_and_a_future_sign_before_there_is_a_common_legislative_institution
    {R : Type}
    (prophetic : R)
    (movedByGod servesWorship figuresChrist publiclyEnacted mosaic : R → Prop)
    (instinct : movedByGod prophetic)
    (disposition : ∀ r, movedByGod r → servesWorship r ∧ figuresChrist r)
    (beforeLaw : ¬ publiclyEnacted prophetic)
    (statute : ∀ r, mosaic r → publiclyEnacted r) :
    (servesWorship prophetic ∧ figuresChrist prophetic ∧ ¬ mosaic prophetic) ∧ ¬ (∀ r, movedByGod r → publiclyEnacted r) := by
  have fit := disposition prophetic instinct
  exact ⟨⟨fit.1,fit.2,fun h => beforeLaw (statute prophetic h)⟩,fun all => beforeLaw (all prophetic instinct)⟩

/-- I-II.103.2, arg. 1. The objection combines two kinds of language about the priests, their garments and the sanctuary. The inference to remission depends upon the scope of those terms. -/
theorem the_words_of_consecration_and_expiation_in_exodus_and_leviticus_support_justification_only_if_those_terms_always_remove_personal_guilt
    {R : Type}
    (garment sanctuary : R)
    (consecrated expiated freedFromGuilt : R → Prop)
    (exodus : consecrated garment)
    (leviticus : expiated sanctuary)
    (reading : ∀ r, consecrated r ∨ expiated r → freedFromGuilt r) :
    freedFromGuilt garment ∧ freedFromGuilt sanctuary := ⟨reading garment (Or.inl exodus),reading sanctuary (Or.inr leviticus)⟩

/-- I-II.103.2, ad 1. Aquinas uses a subject incapable of guilt to determine a sense of expiate in Leviticus 16. Hebrews supplies a further figural relation to sanctification by Christ’s blood. -/
theorem the_expiated_sanctuary_in_leviticus_is_a_counterinstance_to_identifying_every_legal_expiation_with_the_removal_of_a_personal_fault
    {B : Type}
    (sanctuary : B)
    (expiated subjectOfGuilt setApart removesPersonalGuilt : B → Prop)
    (leviticus : expiated sanctuary ∧ setApart sanctuary)
    (inanimate : ¬ subjectOfGuilt sanctuary)
    (presupposition : ∀ b, removesPersonalGuilt b → subjectOfGuilt b) :
    (expiated sanctuary ∧ setApart sanctuary ∧ ¬ removesPersonalGuilt sanctuary) ∧ ¬ (∀ b, expiated b → removesPersonalGuilt b) := by
  have h := fun (g : removesPersonalGuilt sanctuary) => inanimate (presupposition sanctuary g)
  exact ⟨⟨leviticus.1,leviticus.2,h⟩,fun all => h (all sanctuary leviticus.1)⟩

/-- I-II.103.2, arg. 2. Psalm 10 and Leviticus 10 put pleasing God and justice together. The objection attributes causal power to the outward thing in which the approved action occurred. -/
theorem a_priest_pleasing_god_in_a_ceremony_confers_justifying_power_on_the_rite_only_if_the_occasion_produces_the_worshippers_justice
    {R : Type}
    (ceremony : R)
    (performedPleasingly justOccasion causesJustice : R → Prop)
    (leviticus : performedPleasingly ceremony)
    (psalm : ∀ r, performedPleasingly r → justOccasion r)
    (causeRule : ∀ r, justOccasion r → causesJustice r) :
    causesJustice ceremony := causeRule ceremony (psalm ceremony leviticus)

/-- I-II.103.2, ad 2. Aquinas makes approval turn on obedience, devotion and faith in the thing prefigured. The outward material supplies no independent sufficient cause of justification. -/
theorem the_priests_faith_and_devotion_can_make_his_offering_pleasing_even_if_the_outward_material_does_not_justify_of_itself
    {R : Type}
    (sacrifice : R)
    (faithful obedient devoted accepted materialSuffices : R → Prop)
    (worshipper : faithful sacrifice ∧ obedient sacrifice ∧ devoted sacrifice)
    (pleasing : ∀ r, faithful r → obedient r → devoted r → accepted r)
    (matter : ¬ materialSuffices sacrifice) :
    (accepted sacrifice ∧ ¬ materialSuffices sacrifice) ∧ ¬ (∀ r, accepted r → materialSuffices r) := by
  have a := pleasing sacrifice worshipper.1 worshipper.2.1 worshipper.2.2
  exact ⟨⟨a,matter⟩,fun all => matter (all sacrifice a)⟩

/-- I-II.103.2, arg. 3. The objection invokes the priority of the soul in worship and construes Leviticus 14 as healing the body. The reply revises the latter causal premise. -/
theorem the_appeal_from_the_cleansed_leper_to_the_cleansed_soul_requires_both_a_physical_effect_and_a_rule_of_greater_efficacy
    {R : Type}
    (rite : R)
    (healsBody ordersToSoul healsGuilt : R → Prop)
    (leviticusReading : healsBody rite)
    (psalm : ordersToSoul rite)
    (greater : ∀ r, healsBody r → ordersToSoul r → healsGuilt r) :
    healsGuilt rite := greater rite leviticusReading psalm

/-- I-II.103.2, ad 3. The prior Levitical proof establishes cure before declaration and the legal consequence of readmission. Aquinas expressly separates a miraculous correction of a mistaken judgment from the rite’s own power. -/
theorem an_extraordinary_divine_cure_if_the_judge_errs_does_not_make_the_legal_offering_the_efficient_cause_of_healing
    {O : Type}
    (priorMoment eighth extraordinary : O)
    (healed seeking inspected declared readmitted byDivineMiracle byRitesOwnPower : O → Prop)
    (cure : healed priorMoment)
    (approach : seeking priorMoment)
    (earlier : ¬ inspected priorMoment)
    (office : ∀ t, declared t → inspected t)
    (decision : declared eighth)
    (legal : ∀ t, declared t → readmitted t)
    (report : byDivineMiracle extraordinary)
    (distinctCause : ∀ t, byDivineMiracle t → ¬ byRitesOwnPower t) :
    (¬ (∀ t, healed t → declared t) ∧ readmitted eighth) ∧ (byDivineMiracle extraordinary ∧ ¬ byRitesOwnPower extraordinary) := by
  have prior := Aquinas.InitiationParticipationAndPurificationOfTheWorshipper.prior_cleansing_and_later_readmission_explain_the_two_stages_of_the_levitical_examination_without_making_the_priest_the_ordinary_cause_of_healing priorMoment eighth healed seeking inspected declared readmitted cure approach earlier office decision legal
  exact ⟨⟨prior.2.1,prior.2.2.1⟩,report,distinctCause extraordinary report⟩

/-- I-II.103.2, s. c.. Leonine VII p. 253 refers Galatians 2:21 also to 3:21. The latter connects a life-giving law with righteousness from law, the former righteousness from law with the death of Christ in vain. Their composition refutes both claims on the nonfutility premise. -/
theorem the_two_pauline_conditionals_concerning_a_life_giving_law_and_a_purposeless_passion_distinguish_their_antecedents_and_consequents
    (givesLife justiceFromLaw passionInVain : Prop)
    (galatiansThree : givesLife → justiceFromLaw)
    (galatiansTwo : justiceFromLaw → passionInVain)
    (passion : ¬ passionInVain) :
    ¬ justiceFromLaw ∧ ¬ givesLife := ⟨fun j => passion (galatiansTwo j),fun l => passion (galatiansTwo (galatiansThree l))⟩

/-- I-II.103.2, co.. The Master distinguishes the same giver and continuing moral command from different sacramental effects. Aquinas adds the faith of an earlier worshipper directed to Christ’s Passion as the principle of that person’s justification. -/
theorem a_common_divine_source_and_moral_command_in_the_two_covenants_can_coexist_with_an_earlier_rite_that_professes_justifying_faith_without_conferring_its_grace
    {C R G S D P : Type}
    (old newLaw : C)
    (commandment : R)
    (giver : D)
    (person : P)
    (moral : R → Prop)
    (binds : C → R → Prop)
    (promise : C → G)
    (rite : C → S)
    (confers : S → Prop)
    (source : C → D)
    (hasFaithInPassion makesRitualProfession justified : P → Prop)
    (norm : moral commandment)
    (continuous : ∀ r, moral r → binds old r ∧ binds newLaw r)
    (promised : promise old ≠ promise newLaw)
    (oldRite : ¬ confers (rite old))
    (newRite : confers (rite newLaw))
    (giverOld : source old = giver)
    (giverNew : source newLaw = giver)
    (believer : hasFaithInPassion person ∧ makesRitualProfession person)
    (faith : ∀ p, hasFaithInPassion p → justified p) :
    (binds old commandment ∧ binds newLaw commandment ∧ source old = source newLaw) ∧ (justified person ∧ makesRitualProfession person ∧ ¬ confers (rite old) ∧ rite old ≠ rite newLaw) := by
  have covenants := Lombard.the_same_moral_command_can_bind_under_both_covenants_without_identity_of_their_promises_or_sacramental_effects old newLaw commandment giver moral binds promise rite confers source norm continuous promised oldRite newRite giverOld giverNew
  exact ⟨⟨covenants.1.1,covenants.1.2,covenants.2.2.1⟩,faith person believer.1,believer.2,oldRite,covenants.2.1.2⟩

end Aquinas.ThePracticeBeforeMosesAndTheEfficacyOfRitesUnderTheLaw
