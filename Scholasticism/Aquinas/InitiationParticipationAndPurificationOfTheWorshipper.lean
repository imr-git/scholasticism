import Scholasticism.Lombard.RemissionAndPowerOfTheKeysArguments
import Scholasticism.Aquinas.TheSanctuaryItsSignsAndTheSacredCalendar

namespace Aquinas.InitiationParticipationAndPurificationOfTheWorshipper

/-- I-II.102.5, arg. 1. The objector compares the disapproved worship in First Kings 18, the prohibition in Deuteronomy 14 and the sign of Abraham’s covenant. It extends the prohibition across acts with different religious objects. -/
theorem superficial_similarity_to_the_rite_on_carmel_excludes_circumcision_only_if_the_prohibition_tracks_the_shared_bodily_feature
    {R : Type}
    (covenant carmel : R)
    (bodilyMark forbidden : R → Prop)
    (appearances : bodilyMark covenant ∧ bodilyMark carmel)
    (deuteronomy : forbidden carmel)
    (transfer : ∀ a b, bodilyMark a → bodilyMark b → forbidden a → forbidden b) :
    forbidden covenant := transfer carmel covenant appearances.2 appearances.1 deuteronomy

/-- I-II.102.5, ad 1. Romans 4 calls circumcision a seal of righteousness already received in faith. Genesis 17 supplies the sign in the flesh. The prohibited use and the covenant can therefore share an external feature. -/
theorem abrahams_prior_faith_and_the_subsequent_sign_of_the_covenant_distinguish_a_profession_of_faith_from_idolatrous_worship
    {R : Type}
    (covenant carmel : R)
    (bodilyMark professesFaith servesIdol forbiddenUse : R → Prop)
    (forms : bodilyMark covenant ∧ bodilyMark carmel)
    (romans : professesFaith covenant)
    (genesis : ¬ servesIdol covenant)
    (carmelDatum : servesIdol carmel)
    (restriction : ∀ r, forbiddenUse r ↔ servesIdol r) :
    (bodilyMark covenant ∧ professesFaith covenant ∧ ¬ forbiddenUse covenant) ∧ forbiddenUse carmel ∧ ¬ (∀ r, bodilyMark r → forbiddenUse r) := by
  have permitted := fun (h : forbiddenUse covenant) => genesis ((restriction covenant).1 h)
  exact ⟨⟨forms.1,romans,permitted⟩,(restriction carmel).2 carmelDatum,fun all => permitted (all covenant forms.1)⟩

/-- I-II.102.5, arg. 2. The objection applies Psalm 34 to the haste prescribed at Passover in Exodus 12. -/
theorem the_psalms_requirement_of_gravity_excludes_the_hasty_meal_only_given_the_identification_of_all_haste_with_levity
    {R : Type}
    (meal : R)
    (hasty grave suitable : R → Prop)
    (exodus : hasty meal)
    (levity : ∀ r, hasty r → ¬ grave r)
    (psalm : ∀ r, suitable r → grave r) :
    ¬ suitable meal := fun h => levity meal exodus (psalm meal h)

/-- I-II.102.5, ad 2. The reply groups signs by what Israel remembers in the Exodus. A common memorial of the departure can be expressed by food and by the worshipper’s posture. -/
theorem the_unleavened_bread_and_readiness_to_travel_can_recall_the_same_hasty_departure_while_the_bitter_food_recalls_the_affliction
    {R E : Type}
    (unleavened readiness bitter : R)
    (haste affliction : E)
    (recalls : R → E)
    (bread : recalls unleavened = haste)
    (posture : recalls readiness = haste)
    (herbs : recalls bitter = affliction)
    (events : haste ≠ affliction) :
    recalls unleavened = recalls readiness ∧ recalls readiness ≠ recalls bitter ∧ readiness ≠ bitter := by
  have different := fun (h : recalls readiness = recalls bitter) => events (posture.symm.trans (h.trans herbs))
  exact ⟨bread.trans posture.symm,different,fun e => different (congrArg recalls e)⟩

/-- I-II.102.5, arg. 3. First Corinthians 5 gives the Paschal correspondence. The demand for confirmation, anointing and marriage to have corresponding legal rites extends the pattern. -/
theorem one_correspondence_for_the_paschal_lamb_does_not_yield_counterparts_for_all_the_sacraments_without_an_exhaustiveness_premise
    {R : Type}
    (eucharist confirmation anointing : R)
    (newer hasEarlierFigure : R → Prop)
    (pasch : hasEarlierFigure eucharist)
    (rites : newer eucharist ∧ newer confirmation ∧ newer anointing)
    (exhaustive : ∀ x y, newer x → hasEarlierFigure x → newer y → hasEarlierFigure y) :
    hasEarlierFigure confirmation ∧ hasEarlierFigure anointing := ⟨exhaustive eucharist confirmation rites.1 pasch rites.2.1,exhaustive eucharist anointing rites.1 pasch rites.2.2⟩

/-- I-II.102.5, ad 3. Aquinas assigns distinct grounds for the absences of a counterpart to anointing, confirmation and sacramental marriage. He acknowledges a natural matrimonial office under the old law. -/
theorem the_unopened_way_to_glory_and_the_absence_of_fullness_limit_the_correspondence_while_marriage_already_has_its_natural_office
    {R : Type}
    (confirmation anointing marriage baptism : R)
    (counterpart natureOffice requiresFullness requiresOpenGlory requiresUnion : R → Prop)
    (types : counterpart baptism ∧ natureOffice marriage)
    (confirmationDatum : requiresFullness confirmation)
    (anointingDatum : requiresOpenGlory anointing)
    (marriageDatum : requiresUnion marriage)
    (time : ∀ r, requiresFullness r ∨ requiresOpenGlory r ∨ requiresUnion r → ¬ counterpart r) :
    (counterpart baptism ∧ ¬ counterpart confirmation ∧ ¬ counterpart anointing) ∧ (natureOffice marriage ∧ ¬ counterpart marriage) ∧ ¬ (∀ r, natureOffice r → counterpart r) := by
  have noMarriage := time marriage (Or.inr (Or.inr marriageDatum))
  exact ⟨⟨types.1,time confirmation (Or.inl confirmationDatum),time anointing (Or.inr (Or.inl anointingDatum))⟩,⟨types.2,noMarriage⟩,fun all => noMarriage (all marriage types.2)⟩

/-- I-II.102.5, arg. 4. First Timothy 4 concerns what God created good. The objection treats a restriction on contact as a claim about the goodness of the created thing. -/
theorem the_goodness_of_every_creature_excludes_ritual_impurity_only_if_such_impurity_would_make_the_creature_bad_as_created
    {B : Type}
    (body : B)
    (createdGood rituallyUnclean : B → Prop)
    (paul : createdGood body)
    (exclusion : ∀ b, rituallyUnclean b → ¬ createdGood b) :
    ¬ rituallyUnclean body := fun h => exclusion body h paul

/-- I-II.102.5, ad 4. Aquinas distinguishes fault as an impediment to interior worship and a ritual classification as an impediment to approach. His further typologies of illnesses do not supply an inference to guilt in an actual sick person. -/
theorem contact_can_temporarily_exclude_external_participation_without_introducing_a_guilty_will_or_removing_devotion
    {P : Type}
    (worshipper : P)
    (restricted guilty inwardDevotion externalAccess : P → Prop)
    (contact : restricted worshipper)
    (willDatum : ¬ guilty worshipper ∧ inwardDevotion worshipper)
    (rule : ∀ p, restricted p → ¬ externalAccess p) :
    (inwardDevotion worshipper ∧ ¬ externalAccess worshipper) ∧ ¬ (∀ p, restricted p → guilty p) := ⟨⟨willDatum.2,rule worshipper contact⟩,fun all => willDatum.1 (all worshipper contact)⟩

/-- I-II.102.5, arg. 5. Numbers 19 calls those who handle the material unclean until evening. Sirach 34 supplies a general premise about purification which the objection extends across the two roles. -/
theorem the_ashes_would_be_unable_to_cleanse_if_a_handler_contracting_impurity_excluded_their_purificatory_use_for_any_recipient
    {M : Type}
    (ashes : M)
    (handlerUnclean cleansesRecipient : M → Prop)
    (numbers : handlerUnclean ashes)
    (extension : ∀ m, handlerUnclean m → ¬ cleansesRecipient m) :
    ¬ cleansesRecipient ashes := extension ashes numbers

/-- I-II.102.5, ad 5. The reply distinguishes the recipient from the persons gathering and using the ashes. Its further reading from Gregory concerns the burden that even someone tending the spiritual needs of others may acquire. -/
theorem the_one_rite_can_mark_the_handler_until_evening_and_remove_the_recipients_contact_impurity_under_different_rules
    {P : Type}
    (handler recipient : P)
    (handles receivesForContact restrictedAfter eligibleAfter : P → Prop)
    (roles : handles handler ∧ receivesForContact recipient)
    (evening : ∀ p, handles p → restrictedAfter p)
    (cleansing : ∀ p, receivesForContact p → eligibleAfter p)
    (opposed : ∀ p, restrictedAfter p → ¬ eligibleAfter p) :
    (restrictedAfter handler ∧ eligibleAfter recipient) ∧ handler ≠ recipient ∧ ¬ (∀ p, eligibleAfter p → restrictedAfter p) := by
  have h := evening handler roles.1
  have r := cleansing recipient roles.2
  exact ⟨⟨h,r⟩,fun e => opposed recipient (e ▸ h) r,fun all => opposed recipient (all recipient r) r⟩

/-- I-II.102.5, arg. 6. The objection rules out literal spatial transport of sins in Leviticus 16. A reading of the goat’s bearing them must respect that premise. -/
theorem a_nonbodily_fault_cannot_be_carried_to_another_place_in_the_manner_of_a_material_burden
    {T : Type}
    (fault : T)
    (bodily transportedMaterially : T → Prop)
    (incorporeal : ¬ bodily fault)
    (material : ∀ t, transportedMaterially t → bodily t) :
    ¬ transportedMaterially fault := fun h => incorporeal (material fault h)

/-- I-II.102.5, ad 6. The dismissed goat represents the effect of the sacrifice. The reply also reports an interpretation in terms of a written record borne by the goat. The sign and the fault have distinct subjects. -/
theorem the_emission_of_the_goat_can_signify_remission_even_though_no_fault_is_carried_as_a_body_and_no_sacrifice_is_offered_to_a_demon
    {R F : Type}
    (dismissal : R)
    (fault : F)
    (marksRemission demonOffering : R → Prop)
    (transported : F → Prop)
    (signs : R → F → Prop)
    (leviticus : marksRemission dismissal)
    (meaning : ∀ r, marksRemission r → signs r fault)
    (religion : ¬ demonOffering dismissal)
    (nonbodily : ¬ transported fault) :
    (signs dismissal fault ∧ ¬ demonOffering dismissal) ∧ ¬ (∀ r f, signs r f → transported f) := by
  have memorial := meaning dismissal leviticus
  exact ⟨⟨memorial,religion⟩,fun all => nonbodily (all dismissal fault memorial)⟩

/-- I-II.102.5, arg. 7. Leviticus 14 begins with a person found already healed. The objection calls the subsequent legal purification redundant. -/
theorem the_second_cleansing_is_redundant_if_what_the_priest_does_has_the_same_effect_as_the_prior_healing
    {O : Type}
    (inspection : O)
    (bodilyHealed needsSameCure : O → Prop)
    (prior : bodilyHealed inspection)
    (sameEffect : ∀ t, bodilyHealed t → ¬ needsSameCure t) :
    ¬ needsSameCure inspection := sameEffect inspection prior

/-- I-II.102.5, ad 7. The case of a person already healed is shared with Lombard’s discussion of judgment in IV.18. Aquinas distinguishes inspection and restoration to worship and society on the eighth day. His stated exception allows divine intervention when priestly judgment has erred. -/
theorem prior_cleansing_and_later_readmission_explain_the_two_stages_of_the_levitical_examination_without_making_the_priest_the_ordinary_cause_of_healing
    {O : Type}
    (beforeVisit eighthDay : O)
    (cleansed seeking inspected declaresClean restoredToWorship : O → Prop)
    (prior : cleansed beforeVisit)
    (approach : seeking beforeVisit)
    (earlier : ¬ inspected beforeVisit)
    (judgment : ∀ t, declaresClean t → inspected t)
    (leviticus : declaresClean eighthDay)
    (readmission : ∀ t, declaresClean t → restoredToWorship t) :
    (∃ t, seeking t ∧ cleansed t) ∧ ¬ (∀ t, cleansed t → declaresClean t) ∧ (restoredToWorship eighthDay ∧ beforeVisit ≠ eighthDay) := by
  have time := Lombard.cleansing_before_priestly_inspection_distinguishes_the_judgment_that_declares_it beforeVisit cleansed seeking inspected declaresClean prior approach earlier judgment
  exact ⟨time.1,time.2,⟨readmission eighthDay leviticus,fun e => earlier (e.symm ▸ judgment eighthDay leviticus)⟩⟩

/-- I-II.102.5, arg. 8. Exodus 30 and Numbers 8 give bodily preparations. The objection denies their power to achieve spiritual cleansing on their own. -/
theorem corporeal_washing_fails_as_an_efficient_cause_of_inward_purity_under_the_objections_distinction_of_the_two_orders
    {R : Type}
    (washing : R)
    (bodily directlyRemovesGuilt : R → Prop)
    (water : bodily washing)
    (limitation : ∀ r, bodily r → ¬ directlyRemovesGuilt r) :
    ¬ directlyRemovesGuilt washing := limitation washing water

/-- I-II.102.5, arg. 9. Leviticus 8 describes consecration by anointing. The objection compares the worth of the oil and of the person under a particular construal of how it sanctifies. -/
theorem the_rule_against_a_lesser_principal_sanctifying_a_greater_subject_excludes_the_oil_only_on_the_principal_cause_reading
    {R : Type}
    (oil : R)
    (lowerMatter principalSource : R → Prop)
    (material : lowerMatter oil)
    (ranking : ∀ r, lowerMatter r → ¬ principalSource r) :
    ¬ principalSource oil := ranking oil material

/-- I-II.102.5, ad 8. One Latin reply answers both the eighth and ninth objections. Purification, vesting and consecration, then admission to service have different roles. The anointing of the high priest’s head signifies communicated power while consecration of the lesser priests’ hands accompanies their own work. -/
theorem the_joint_reply_assigns_washing_and_anointing_to_the_designation_of_the_minister_and_to_the_virtues_his_service_requires
    {P : Type}
    (high lesser : P)
    (headAnointed handsConsecrated signifiesCommunicatedOffice designatedForService : P → Prop)
    (chief : headAnointed high)
    (others : handsConsecrated lesser ∧ ¬ headAnointed lesser)
    (headSign : ∀ p, headAnointed p → signifiesCommunicatedOffice p)
    (work : ∀ p, handsConsecrated p → designatedForService p) :
    (signifiesCommunicatedOffice high ∧ designatedForService lesser) ∧ high ≠ lesser ∧ ¬ (∀ p, designatedForService p → headAnointed p) := by
  have l := work lesser others.1
  exact ⟨⟨headSign high chief,l⟩,fun e => others.2 (e ▸ chief),fun all => others.2 (all lesser l)⟩

/-- I-II.102.5, arg. 10. First Samuel 16 opposes human attention to appearance to God’s knowledge of the heart. The objection moves from what God knows to an exclusive criterion for what the public office can signify. -/
theorem divine_knowledge_of_the_heart_does_not_by_itself_derive_the_exclusion_of_every_visible_criterion_for_priestly_office
    {C : Type}
    (attire : C)
    (external innerFollowing proper : C → Prop)
    (visible : external attire)
    (difference : ∀ c, external c → ¬ innerFollowing c)
    (soleGround : ∀ c, proper c → innerFollowing c) :
    ¬ proper attire := fun h => difference attire visible (soleGround attire h)

/-- I-II.102.5, ad 10. The girding and linen belong to the common duties of ministers. The names of the tribes on the high priest’s shoulders and breast signify bearing their infirmities and holding them in charitable concern. -/
theorem the_ornaments_shared_by_the_two_priestly_ranks_and_the_further_marks_of_the_high_priest_distinguish_a_common_virtue_from_a_duty_of_his_office
    {P : Type}
    (high lesser : P)
    (commonVestment shoulderNames breastpiece mustBearPeople caresForPeople : P → Prop)
    (shared : commonVestment high ∧ commonVestment lesser)
    (distinctions : shoulderNames high ∧ breastpiece high ∧ ¬ breastpiece lesser)
    (shoulders : ∀ p, shoulderNames p → mustBearPeople p)
    (breast : ∀ p, breastpiece p → caresForPeople p) :
    (mustBearPeople high ∧ caresForPeople high) ∧ (commonVestment lesser ∧ ¬ breastpiece lesser) ∧ ¬ (∀ p, commonVestment p → breastpiece p) := ⟨⟨shoulders high distinctions.1,breast high distinctions.2.1⟩,⟨shared.2,distinctions.2.2⟩,fun all => distinctions.2.2 (all lesser shared.2)⟩

/-- I-II.102.5, s. c.. Leviticus 20 provides the author of sanctification. Psalm 103 gives wisdom as the measure of divine action. -/
theorem the_sanctifying_lord_in_leviticus_and_the_psalms_attribution_of_wisdom_to_divine_works_support_a_rationale_for_the_rites
    {R : Type}
    (rite : R)
    (divinelyInstituted wiselyOrdered hasReason : R → Prop)
    (leviticus : divinelyInstituted rite)
    (psalm : ∀ r, divinelyInstituted r → wiselyOrdered r)
    (order : ∀ r, wiselyOrdered r → hasReason r) :
    hasReason rite := order rite (psalm rite leviticus)

inductive Worshippers where
  | people | ministers
  deriving DecidableEq
inductive Function where
  | initiation | participation | removal
  deriving DecidableEq
inductive Observance where
  | circumcision | consecration | passover | priestlyOfferings | generalPurifications | ministerialWashing
  deriving DecidableEq
def assigned : Worshippers → Function → Observance
  | .people, .initiation => .circumcision
  | .ministers, .initiation => .consecration
  | .people, .participation => .passover
  | .ministers, .participation => .priestlyOfferings
  | .people, .removal => .generalPurifications
  | .ministers, .removal => .ministerialWashing

/-- I-II.102.5, co. Aquinas gives a two-by-three comparison of initiation, participation and removal of an impediment. The six examples distinguish the two assignments within each function. -/
theorem the_three_functions_of_the_rites_are_each_present_for_the_people_and_for_the_ministers_under_different_institutions :
    [assigned .people .initiation, assigned .people .participation, assigned .people .removal] =
      [.circumcision, .passover, .generalPurifications] ∧
    [assigned .ministers .initiation, assigned .ministers .participation, assigned .ministers .removal] =
      [.consecration, .priestlyOfferings, .ministerialWashing] ∧
    (∀ f, assigned .people f ≠ assigned .ministers f) := by
  refine ⟨rfl,rfl,?_⟩
  intro f
  cases f <;> decide

end Aquinas.InitiationParticipationAndPurificationOfTheWorshipper
