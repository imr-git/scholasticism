import Scholasticism.Aquinas.WorldGovernance

namespace Aquinas.Prima

/-- ST I.106.1. Illumination as strengthening and adapted presentation. -/
theorem illumination_adapts_a_universal_truth_to_a_lesser_recipient
    (E F : Type)
    (higher lower : E)
    (teaching : F)
    (distinguishes : E → F → Prop)
    (adaptedTo receives : F → E → Prop)
    (canUnderstand : E → F → Prop)
    (analysis : distinguishes higher teaching)
    (adaptation : ∀ f, distinguishes higher f → adaptedTo f lower)
    (offered : receives teaching lower)
    (learning : ∀ f x, adaptedTo f x → receives f x → canUnderstand x f)
    : canUnderstand lower teaching := learning teaching lower (adaptation teaching analysis) offered

/-- ST I.106.2. Persuasion and the interior source of volition. -/
theorem presenting_a_good_does_not_give_an_angel_interior_mastery_of_will
    (E : Type)
    (angel god : E)
    (presentsGood movesWithin givesWill : E → Prop)
    (persuasion : presentsGood angel)
    (intrinsic : ∀ x, movesWithin x → givesWill x)
    (creator : ∀ x, givesWill x → x = god)
    (creature : angel ≠ god)
    : presentsGood angel ∧ ¬ movesWithin angel := ⟨persuasion, fun h => creature (creator angel (intrinsic angel h))⟩

/-- ST I.106.3. The direction of illumination. -/
theorem angelic_illumination_obeys_the_order_of_intellectual_rank
    (E : Type)
    (higher lower : E)
    (superior illuminates : E → E → Prop)
    (rank : superior higher lower)
    (strict : ∀ x y, superior x y → ¬ superior y x)
    (order : ∀ x y, illuminates x y → superior x y)
    : ¬ illuminates lower higher := fun h => strict higher lower rank (order lower higher h)

/-- ST I.106.4. How a superior can share everything it receives. -/
theorem shared_truth_and_unequal_intellectual_perfection_are_compatible
    (E F : Type)
    (master pupil : E)
    (truth : F)
    (receivesFromGod communicates : E → F → Prop)
    (learns : E → F → Prop)
    (clearer : E → E → Prop)
    (gift : receivesFromGod master truth)
    (diffusion : ∀ x f, receivesFromGod x f → communicates x f)
    (disciple : ∀ f, communicates master f → learns pupil f)
    (rank : clearer master pupil)
    : learns pupil truth ∧ clearer master pupil := ⟨disciple truth (diffusion master truth gift), rank⟩

/-- ST I.107.1. Angelic speech as intentional disclosure. -/
theorem willing_to_manifest_an_inner_word_constitutes_angelic_speech
    (E F : Type)
    (speaker hearer : E)
    (word : F)
    (addresses manifests speaks : E → E → F → Prop)
    (volition : addresses speaker hearer word)
    (disclosure : ∀ x y w, addresses x y w → manifests x y w)
    (speech : ∀ x y w, manifests x y w → speaks x y w)
    : speaks speaker hearer word := speech speaker hearer word (disclosure speaker hearer word volition)

/-- ST I.107.2. Speech in the upward direction. -/
theorem a_lower_angel_can_disclose_its_will_to_a_superior
    (E F : Type)
    (lower higher : E)
    (intention : F)
    (freelyDiscloses speaks illuminates : E → E → F → Prop)
    (below : E → E → Prop)
    (ranking : below lower higher)
    (disclosure : freelyDiscloses lower higher intention)
    (speech : ∀ x y f, freelyDiscloses x y f → speaks x y f)
    (light : ∀ x y f, below x y → ¬ illuminates x y f)
    : speaks lower higher intention ∧ ¬ illuminates lower higher intention := ⟨speech lower higher intention disclosure, light lower higher intention ranking⟩

/-- ST I.107.3. The angel speaking to God. -/
theorem address_to_god_can_seek_instruction_without_informing_him
    (E F : Type)
    (angel god : E)
    (task : F)
    (consults informs addresses : E → E → F → Prop)
    (alreadyKnows : E → F → Prop)
    (question : consults angel god task)
    (request : ∀ x y f, consults x y f → addresses x y f)
    (divineKnowledge : alreadyKnows god task)
    (novelty : ∀ x y f, informs x y f → ¬ alreadyKnows y f)
    : addresses angel god task ∧ ¬ informs angel god task := ⟨request angel god task question, fun h => novelty angel god task h divineKnowledge⟩

/-- ST I.107.4. Place and angelic speech. -/
theorem intellectual_speech_has_no_spatial_medium_to_be_blocked
    (E : Type)
    (speech : E)
    (requiresMedium limitedByDistance purelyIntellectual : E → Prop)
    (act : purelyIntellectual speech)
    (abstraction : ∀ x, purelyIntellectual x → ¬ requiresMedium x)
    (impediment : ∀ x, limitedByDistance x → requiresMedium x)
    : ¬ limitedByDistance speech := fun h => abstraction speech act (impediment speech h)

/-- ST I.107.5. Selective angelic communication. -/
theorem voluntary_address_can_be_selective_among_angelic_hearers
    (E : Type)
    (intended bystander : E)
    (addressed hears : E → Prop)
    (chosen : addressed intended)
    (withheld : ¬ addressed bystander)
    (disclosure : ∀ x, hears x ↔ addressed x)
    : hears intended ∧ ¬ hears bystander := ⟨(disclosure intended).mpr chosen, fun h => withheld ((disclosure bystander).mp h)⟩

/-- ST I.108.1. Hierarchy by its ruler and by its subjects. -/
theorem one_prince_can_govern_by_more_than_one_mode
    (E F : Type)
    (humans angels : E)
    (prince mode : E → F)
    (god : F)
    (humanPrince : prince humans = god)
    (angelicPrince : prince angels = god)
    (reception : mode humans ≠ mode angels)
    : prince humans = prince angels ∧ humans ≠ angels := ⟨humanPrince.trans angelicPrince.symm, fun h => reception (congrArg mode h)⟩

/-- ST I.108.2. Offices within one hierarchy. -/
theorem the_orders_of_a_hierarchy_are_distinguished_by_office
    (E F : Type)
    (director executor : E)
    (office : E → F)
    (orderOf : E → E)
    (officeKind : E → F)
    (diverse : office director ≠ office executor)
    (distinction : ∀ x, office x = officeKind (orderOf x))
    : orderOf director ≠ orderOf executor := fun h => diverse ((distinction director).trans ((congrArg officeKind h).trans (distinction executor).symm))

/-- ST I.108.3. Common order and a proper office. -/
theorem an_order_can_contain_distinct_angels_with_individual_offices
    (E F : Type)
    (first second : E)
    (generalOrder individualOffice : E → F)
    (common : F)
    (firstOrder : generalOrder first = common)
    (secondOrder : generalOrder second = common)
    (properOffices : individualOffice first ≠ individualOffice second)
    : generalOrder first = generalOrder second ∧ first ≠ second := ⟨firstOrder.trans secondOrder.symm, fun h => properOffices (congrArg individualOffice h)⟩

/-- ST I.108.4. Natural dispositions and the completion of rank. -/
theorem natural_capacity_and_grace_enter_angelic_order_differently
    (E : Type)
    (angel : E)
    (disposedByNature receivesGrace obtainsVision : E → Prop)
    (capacity : disposedByNature angel)
    (gift : receivesGrace angel)
    (graciousEnd : ∀ x, disposedByNature x → receivesGrace x → obtainsVision x)
    : obtainsVision angel ∧ receivesGrace angel := ⟨graciousEnd angel capacity gift, gift⟩

/-- ST I.108.5. Names of orders and their characteristic excellences. -/
theorem a_shared_perfection_need_not_supply_each_orders_proper_name
    (E F : Type)
    (higher lower : E)
    (illumination : F)
    (possesses characteristicallyNamedFor : E → F → Prop)
    (possessedByExcess : E → F → Prop)
    (common : possesses higher illumination ∧ possesses lower illumination)
    (exceeded : possessedByExcess higher illumination)
    (naming : ∀ x p, possessedByExcess x p → ¬ characteristicallyNamedFor x p)
    : possesses higher illumination ∧ ¬ characteristicallyNamedFor higher illumination := ⟨common.1, naming higher illumination exceeded⟩

/-- ST I.108.6. Dionysius, Gregory and the Pauline lists. -/
theorem the_two_authorities_order_middle_ranks_differently
    (E : Type)
    (dominions virtues powers principalities : E)
    (dionysian gregorian : E → E → Prop)
    (dionysius : dionysian dominions virtues ∧ dionysian virtues powers)
    (gregory : gregorian dominions principalities ∧ gregorian principalities powers)
    (betweenD : ∀ x y z, dionysian x y → dionysian y z → dionysian x z)
    (betweenG : ∀ x y z, gregorian x y → gregorian y z → gregorian x z)
    : dionysian dominions powers ∧ gregorian dominions powers := ⟨betweenD dominions virtues powers dionysius.1 dionysius.2, betweenG dominions principalities powers gregory.1 gregory.2⟩

/-- ST I.108.7. The angelic orders after judgment. -/
theorem attainment_of_the_end_completes_some_offices_without_removing_rank
    (E : Type)
    (angel : E)
    (goalAttained leadsToUnattainedEnd gloryRank persists : E → Prop)
    (consummation : goalAttained angel)
    (done : ∀ x, goalAttained x → ¬ leadsToUnattainedEnd x)
    (glory : gloryRank angel)
    (enduring : ∀ x, gloryRank x → persists x)
    : persists angel ∧ ¬ leadsToUnattainedEnd angel := ⟨enduring angel glory, done angel consummation⟩

/-- ST I.108.8. Humans admitted to angelic orders. -/
theorem a_human_being_can_share_an_angelic_rank_by_grace
    (E F : Type)
    (saint angel : E)
    (glory : E → F)
    (orderAtGlory : F → E)
    (gift : glory saint = glory angel)
    : orderAtGlory (glory saint) = orderAtGlory (glory angel) := congrArg orderAtGlory gift

/-- ST I.109.1. The orders of the fallen angels. -/
theorem natural_angelic_rank_survives_loss_of_grace
    (E : Type)
    (fallen : E)
    (angelicNature naturalRank perfectedInGlory attainedFinalEnd : E → Prop)
    (nature : angelicNature fallen)
    (natural : ∀ x, angelicNature x → naturalRank x)
    (failure : ¬ attainedFinalEnd fallen)
    (completion : ∀ x, perfectedInGlory x → attainedFinalEnd x)
    : naturalRank fallen ∧ ¬ perfectedInGlory fallen := ⟨natural fallen nature, fun h => failure (completion fallen h)⟩

/-- ST I.109.2. Precedence among fallen spirits. -/
theorem natural_ranking_orders_the_acts_of_fallen_spirits
    (E : Type)
    (higher lower : E)
    (naturallyPrecedes actionUnder governs : E → E → Prop)
    (rank : naturallyPrecedes higher lower)
    (followsNature : ∀ x y, naturallyPrecedes x y → actionUnder y x)
    (rule : ∀ x y, actionUnder y x → governs x y)
    : governs higher lower := rule higher lower (followsNature higher lower rank)

/-- ST I.109.3. Communication and illumination among demons. -/
theorem demons_can_communicate_without_illuminating_one_another
    (E : Type)
    (fallen : E)
    (manifestsConcept speaks intendsDivineOrder illuminates : E → Prop)
    (utterance : manifestsConcept fallen)
    (speech : ∀ x, manifestsConcept x → speaks x)
    (perversity : ¬ intendsDivineOrder fallen)
    (light : ∀ x, illuminates x → intendsDivineOrder x)
    : speaks fallen ∧ ¬ illuminates fallen := ⟨speech fallen utterance, fun h => perversity (light fallen h)⟩

/-- ST I.109.4. Authority of the good angels over the fallen. -/
theorem angelic_governance_follows_participation_in_the_divine_end
    (E : Type)
    (holy fallen : E)
    (enjoysGod : E → Prop)
    (exceedsInPerfection governs : E → E → Prop)
    (good : enjoysGod holy)
    (deprivation : ¬ enjoysGod fallen)
    (superiority : ∀ x y, enjoysGod x → ¬ enjoysGod y → exceedsInPerfection x y)
    (order : ∀ x y, exceedsInPerfection x y → governs x y)
    : governs holy fallen := order holy fallen (superiority holy fallen good deprivation)

end Aquinas.Prima
