import Scholasticism.Lombard.VisibleMissionArguments
import Scholasticism.Aquinas.AgeExceptionsAndTheTwoCrossings

namespace Aquinas.TheOpenedHeavensAndTheDescentOfTheVisibleSign

/-- III.39.5, arg. 1. The objection takes the Son already being in heaven in John 3:13 and interprets the opening as removing an exclusion affecting him personally. -/
theorem opening_heaven_for_one_who_is_already_there_is_inappropriate_only_if_the_opening_serves_his_own_initial_entry
    {P : Type}
    (son : P)
    (alreadyThere openedFor : P → Prop)
    (john : alreadyThere son)
    (personalNeed : ∀ p, openedFor p → ¬ alreadyThere p) :
    ¬ openedFor son := fun sign => personalNeed _ sign john

/-- III.39.5, ad 1. The reply distinguishes Christ’s participation in the historical action in his humanity from his continuous presence in heaven according to divinity. A designation in the first order does not entail his earlier absence in the other. -/
theorem the_opening_shown_in_the_human_economy_can_benefit_others_while_the_son_remains_in_heaven_according_to_divinity
    {P : Type}
    (son : P)
    (openingShown everInHeaven : P → Prop)
    (economy : openingShown son)
    (nature : everInHeaven son) :
    (openingShown son ∧ everInHeaven son) ∧ ¬ (∀ p, openingShown p → ¬ everInHeaven p) := ⟨⟨economy,nature⟩,fun all => all _ economy nature⟩

/-- III.39.5, arg. 2. The objection assumes physical rupture of the heavens is impossible and denies that Christ had previously lacked sight. It needs an exhaustive disjunction to rule out the report interpreted in another way. -/
theorem excluding_both_a_fracture_and_new_knowledge_in_christ_eliminates_the_opening_only_if_those_two_alternatives_are_exhaustive
    {E : Type}
    (jordan : E)
    (openingSign fracture firstKnowledge : E → Prop)
    (physical : ¬ fracture jordan)
    (intellectual : ¬ firstKnowledge jordan)
    (alternatives : ∀ e, openingSign e → fracture e ∨ firstKnowledge e) :
    ¬ openingSign jordan := fun sign => (alternatives _ sign).elim physical intellectual

/-- III.39.5, ad 2. Among the readings of the opened heavens Aquinas gives an intellectual reading. Christ may already know that access for others will open, then recognize its present accomplishment. The distinction neither requires a fracture nor an earlier absence of knowledge of the future. The reply also allows a bodily brightness and an imaginative vision. -/
theorem knowing_beforehand_that_access_will_open_is_distinct_from_knowing_that_the_opening_is_now_effective_for_others
    {T : Type}
    (before now : T)
    (foresees knowsPresent accessForOthers : T → Prop)
    (foreknown : foresees before)
    (notYet : ¬ accessForOthers before)
    (achieved : accessForOthers now)
    (sight : ∀ t, accessForOthers t → knowsPresent t) :
    (foresees before ∧ knowsPresent now) ∧ before ≠ now := ⟨⟨foreknown,sight _ achieved⟩,fun eq => notYet (eq ▸ achieved)⟩

/-- III.39.5, arg. 3. Hebrews 10 grounds entrance in Christ’s blood. The objection restricts a sign of entrance to that causal occasion. The baptismal manifestation would be ruled out under this extra restriction. -/
theorem the_passion_as_the_common_cause_of_entry_excludes_the_baptismal_sign_only_if_sign_and_cause_must_occur_at_the_same_occasion
    {T : Type}
    (jordan passion : T)
    (signifiesEntry : T → Prop)
    (different : jordan ≠ passion)
    (sameOccasion : ∀ t, signifiesEntry t → t = passion) :
    ¬ signifiesEntry jordan := fun sign => different (sameOccasion _ sign)

/-- III.39.5, ad 3. Aquinas assigns the common opening to the Passion and its individual application to baptism, citing Romans 6. Under this distinction a common cause can stand while a person who has received its application and a person awaiting it differ with respect to the effect. -/
theorem a_common_cause_of_access_and_its_application_to_a_particular_person_supply_two_distinct_roles
    {P : Type}
    (recipient waiting : P)
    (applied canEnter : P → Prop)
    (commonCause : Prop)
    (passion : commonCause)
    (baptism : applied recipient)
    (notYet : ¬ applied waiting)
    (relation : ∀ p, canEnter p ↔ commonCause ∧ applied p) :
    (canEnter recipient ∧ ¬ canEnter waiting) ∧ ¬ (commonCause → ∀ p, canEnter p) := by
  have entered := (relation _).mpr ⟨passion,baptism⟩
  have outside : ¬ canEnter waiting := fun entry => notYet ((relation _).mp entry).2
  exact ⟨⟨entered,outside⟩,fun all => outside (all passion waiting)⟩

/-- III.39.5, s. c.. Luke 3 reports three descriptions at one narrative moment. This underlies the response’s separate interpretations of baptismal efficacy and the role of prayer. -/
theorem luke_conjoins_the_opening_of_heaven_with_jesuss_baptism_and_prayer
    {T : Type}
    (jordan : T)
    (baptized prays heavenOpened : T → Prop)
    (luke : baptized jordan ∧ prays jordan ∧ heavenOpened jordan) :
    ∃ t, baptized t ∧ prays t ∧ heavenOpened t := ⟨jordan,luke⟩

/-- III.39.6, arg. 1. The objector argues from Christ’s fullness of grace from conception and identifies a sending at the Jordan with the first coming of the Spirit into his humanity. A visible sign with another purpose would escape that identification. -/
theorem prior_fullness_of_grace_rules_out_a_new_sending_only_if_every_sending_begins_a_previously_absent_indwelling
    {P : Type}
    (christ : P)
    (filledFromFirst sendingAtJordan : P → Prop)
    (gift : filledFromFirst christ)
    (firstAcquisition : ∀ p, sendingAtJordan p → ¬ filledFromFirst p) :
    ¬ sendingAtJordan christ := fun sign => firstAcquisition _ sign gift

/-- III.39.6, ad 1. Augustine appeals to John’s spiritual gift from the womb and affirms Christ’s prior possession. The appearance on Christ can figure the Church whose members receive the Spirit in baptism. The visible manifestation is therefore no sufficient test of first possession. -/
theorem the_spirits_visible_manifestation_on_christ_can_represent_the_gift_to_the_church_without_his_first_receiving_it_at_thirty
    {P : Type}
    (christ member : P)
    (signShown giftSignified priorPossession : P → Prop)
    (baptism : signShown christ)
    (church : ∀ p, signShown p → giftSignified member)
    (fromBeginning : priorPossession christ) :
    giftSignified member ∧ ¬ (∀ p, signShown p → ¬ priorPossession p) := ⟨Aquinas.Tertia.a_manifestation_on_the_exemplar_can_announce_a_gift_to_others P christ member signShown giftSignified baptism church,fun rule => rule _ baptism fromBeginning⟩

/-- III.39.6, arg. 2. The objection appeals to Philippians 2 on the Son’s assumption of the servant form and excludes the Spirit’s incarnation. The negative conclusion about descent requires this to exhaust the meanings of descent. -/
theorem the_sons_descent_in_assuming_flesh_would_prohibit_descent_language_of_the_spirit_only_if_every_such_use_named_incarnation
    {P : Type}
    (son spirit : P)
    (descends incarnate : P → Prop)
    (philippians : descends son ∧ incarnate son)
    (distinct : ¬ incarnate spirit)
    (universal : ∀ p, descends p → incarnate p) :
    incarnate son ∧ ¬ descends spirit := ⟨philippians.2,fun down => distinct (universal _ down)⟩

/-- III.39.6, ad 2. Aquinas distinguishes the moving visible creature, its reference to grace, the Spirit’s invisible substance and the absence of hypostatic assumption. Lombard I.16 develops the same Augustinian distinction between the motion of a creature and the hidden presence it signifies. -/
theorem the_doves_motion_may_signify_the_inward_gift_without_the_spirits_spatial_arrival_or_a_personal_assumption_of_the_dove
    {P S : Type}
    (jordan : P)
    (dove : S)
    (moves signifies : S → P → Prop)
    (present arrives : P → Prop)
    (personallyAssumed : S → Prop)
    (motion : moves dove jordan)
    (gift : signifies dove jordan)
    (ubiquitous : ∀ p, present p)
    (arrival : ∀ p, arrives p → ¬ present p)
    (signOnly : ¬ personallyAssumed dove) :
    ((moves dove jordan ∧ signifies dove jordan) ∧ ¬ arrives jordan) ∧ ¬ personallyAssumed dove := ⟨Lombard.the_doves_or_tongues_temporal_arrival_can_signify_inward_gift_without_spatial_arrival_of_the_spirit jordan dove moves signifies present arrives motion gift ubiquitous arrival,signOnly⟩

/-- III.39.6, arg. 3. The objection uses the relation of Christ’s baptism to later baptisms and the absence of a visible mission in them. It presupposes that the exemplary event and what it represents have identical visible features. -/
theorem the_absence_of_a_visible_mission_in_later_baptism_excludes_one_in_the_exemplar_only_if_every_visible_detail_must_recur
    {E : Type}
    (first later : E)
    (visibleMission : E → Prop)
    (ordinary : ¬ visibleMission later)
    (copying : visibleMission first → visibleMission later) :
    ¬ visibleMission first := fun sign => ordinary (copying sign)

/-- III.39.6, ad 3. The reply compares visible appearances at the beginning of a spiritual work with subsequent belief in an invisible action. A visible sign and a later unaccompanied action exhibit the inference without setting a requirement that the outward appearance recur. -/
theorem a_visible_sign_at_the_beginning_can_warrant_assent_to_a_later_invisible_gift_without_reappearing
    {T : Type}
    (first later : T)
    (visible gift : T → Prop)
    (beginning : visible first)
    (laterGift : gift later ∧ ¬ visible later) :
    (visible first ∧ gift later) ∧ ¬ (∀ t, gift t → visible t) := ⟨⟨beginning,laterGift.1⟩,fun all => laterGift.2 (all _ laterGift.1)⟩

/-- III.39.6, arg. 4. The objection moves from John 1 on Christ’s fullness and the fiery Pentecostal appearance to the conclusion that the Jordan manifestation too should be fire. The missing condition is that one spiritual source always has the same sensible form. -/
theorem the_same_spirit_as_source_would_require_the_same_visible_form_only_if_the_form_were_fixed_by_its_source_alone
    {E S F : Type}
    (jordan pentecost : E)
    (source : E → S)
    (form : E → F)
    (fire : F)
    (spirit : source jordan = source pentecost)
    (acts : form pentecost = fire)
    (fixed : ∀ x y, source x = source y → form x = form y) :
    form jordan = fire := (fixed _ _ spirit).trans acts

/-- III.39.6, ad 4. Aquinas gives several fitting meanings of the dove, including sincerity, gifts, the peace after the flood, and innocence. Fire at Pentecost signifies a different office. A single source may be signified by distinct forms when the occasions and gifts differ. -/
theorem dove_and_fire_can_signify_different_effects_of_one_spirit_on_different_occasions
    {E S F : Type}
    (jordan pentecost : E)
    (source : E → S)
    (form : E → F)
    (dove fire : F)
    (one : source jordan = source pentecost)
    (first : form jordan = dove)
    (second : form pentecost = fire)
    (signs : dove ≠ fire) :
    (source jordan = source pentecost ∧ form jordan ≠ form pentecost) ∧ ¬ (∀ x y, source x = source y → form x = form y) := by
  have distinct : form jordan ≠ form pentecost := fun e => signs (first.symm.trans (e.trans second))
  exact ⟨⟨one,distinct⟩,fun uniform => distinct (uniform _ _ one)⟩

/-- III.39.6, s. c.. Luke 3:22 names the Spirit and a bodily appearance like a dove. The biblical relation between sign and person is represented while leaving the theological question of the sign’s ontological status for the next article. -/
theorem lukes_ascription_of_a_bodily_appearance_identifies_a_sensible_sign_of_the_spirit
    {S P : Type}
    (dove : S)
    (spirit : P)
    (bodily : S → Prop)
    (manifests : S → P → Prop)
    (luke : bodily dove ∧ manifests dove spirit) :
    ∃ s, bodily s ∧ manifests s spirit := ⟨dove,luke⟩

end Aquinas.TheOpenedHeavensAndTheDescentOfTheVisibleSign
