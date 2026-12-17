import Scholasticism.Aquinas.SupplementOffices

namespace Aquinas.Supplement

/-- ST Suppl. 41.1. Two senses of natural. -/
theorem a_rational_natural_inclination_need_not_be_a_natural_necessity
    (E : Type)
    (marriage : E)
    (supportsEducation naturallyRecommended forced : E → Prop)
    (familyCare : supportsEducation marriage)
    (endRule : ∀ x, supportsEducation x → naturallyRecommended x)
    (choice : ¬ forced marriage)
    : naturallyRecommended marriage ∧ ¬ forced marriage := ⟨endRule marriage familyCare, choice⟩

/-- ST Suppl. 41.2. The common good and individual vocation. -/
theorem a_communitys_requirement_does_not_distribute_to_every_member
    (E : Type)
    (married contemplative : E)
    (suppliesDomesticGood : E → Prop)
    (provision : suppliesDomesticGood married)
    (vocation : ¬ suppliesDomesticGood contemplative)
    : (∃ x, suppliesDomesticGood x) ∧ ¬ (∀ x, suppliesDomesticGood x) := ⟨⟨married, provision⟩, fun allMembers => vocation (allMembers contemplative)⟩

/-- ST Suppl. 41.3. The possibility of lawful marital action. -/
theorem goodness_of_created_nature_excludes_universal_wrongness_of_its_due_operation
    (E : Type)
    (naturalAct : E)
    (dueExercise universallyWrong : E → Prop)
    (lawfulInstance : E → Prop)
    (order : dueExercise naturalAct)
    (createdGood : ∀ a, dueExercise a → lawfulInstance a)
    (opposition : ∀ a, universallyWrong a → ¬ lawfulInstance a)
    : ¬ universallyWrong naturalAct := fun h => opposition naturalAct h (createdGood naturalAct order)

/-- ST Suppl. 41.4. Motive in a deliberate act. -/
theorem a_virtuously_ordered_conjugal_act_can_be_meritorious
    (E : Type)
    (act : E)
    (directedByJustice proceedsInCharity meritorious : E → Prop)
    (obligation : directedByJustice act)
    (grace : proceedsInCharity act)
    (merit : ∀ a, directedByJustice a → proceedsInCharity a → meritorious a)
    : meritorious act := merit act obligation grace

/-- ST Suppl. 42.1. The sacramental criterion applied to marriage. -/
theorem a_visible_remedial_sign_meets_the_sacramental_criterion
    (E : Type)
    (marriage : E)
    (visibleSign conveysHolyRemedy sacrament : E → Prop)
    (sign : visibleSign marriage)
    (remedy : conveysHolyRemedy marriage)
    (definition : ∀ r, visibleSign r → conveysHolyRemedy r → sacrament r)
    : sacrament marriage := definition marriage sign remedy

/-- ST Suppl. 42.2. Several institutions under different descriptions. -/
theorem distinct_institutions_can_answer_to_different_ends_of_marriage
    (E F : Type)
    (original newLaw : E)
    (procreation christChurch : F)
    (intendedEnd : E → F)
    (first : intendedEnd original = procreation)
    (newInstitution : intendedEnd newLaw = christChurch)
    (differentEnds : procreation ≠ christChurch)
    : original ≠ newLaw := fun h => differentEnds (first.symm.trans ((congrArg intendedEnd h).trans newInstitution))

/-- ST Suppl. 42.3. Grace for the marital task. -/
theorem the_gift_of_an_office_can_include_grace_for_its_worthy_exercise
    (E : Type)
    (spouse : E)
    (receivesMaritalTask gracedForTask : E → Prop)
    (suppliedForWorthyUse : E → Prop)
    (institution : receivesMaritalTask spouse)
    (divineGift : ∀ x, receivesMaritalTask x → suppliedForWorthyUse x)
    (need : ∀ x, suppliedForWorthyUse x → gracedForTask x)
    : gracedForTask spouse := need spouse (divineGift spouse institution)

/-- ST Suppl. 42.4. The integrity of the bond and its use. -/
theorem a_bonds_first_perfection_can_precede_its_exercise
    (E : Type)
    (union : E)
    (constituted exercised firstPerfection secondPerfection : E → Prop)
    (bond : constituted union)
    (beforeUse : ¬ exercised union)
    (existenceRule : ∀ x, constituted x → firstPerfection x)
    (operation : ∀ x, secondPerfection x → exercised x)
    : firstPerfection union ∧ ¬ secondPerfection union := ⟨existenceRule union bond, fun h => beforeUse (operation union h)⟩

/-- ST Suppl. 43.1. A promise of marriage. -/
theorem words_of_future_consent_create_a_promise_under_the_historical_account
    (E : Type)
    (statementOfAssent : E)
    (futureWords promise presentBond : E → Prop)
    (future : futureWords statementOfAssent)
    (signification : ∀ x, futureWords x → promise x)
    (temporal : ∀ x, futureWords x → ¬ presentBond x)
    : promise statementOfAssent ∧ ¬ presentBond statementOfAssent := ⟨signification statementOfAssent future, temporal statementOfAssent future⟩

/-- ST Suppl. 43.2. Different capacities in the medieval law of betrothal. -/
theorem capacity_for_a_revocable_undertaking_can_precede_a_permanent_one
    (E : Type)
    (stage : E)
    (canUnderstandPromise firmForPerpetuity mayPromise mayBindPermanently : E → Prop)
    (awareness : canUnderstandPromise stage)
    (development : ¬ firmForPerpetuity stage)
    (promise : ∀ x, canUnderstandPromise x → mayPromise x)
    (finality : ∀ x, mayBindPermanently x → firmForPerpetuity x)
    : mayPromise stage ∧ ¬ mayBindPermanently stage := ⟨promise stage awareness, fun h => development (finality stage h)⟩

/-- ST Suppl. 43.3. Automatic and judicial termination. -/
theorem a_later_present_bond_can_terminate_a_prior_betrothal_by_the_stated_rule
    (E : Type)
    (caseMatter : E)
    (newPresentBond automaticTermination needsJudicialTermination : E → Prop)
    (later : newPresentBond caseMatter)
    (medievalRule : ∀ c, newPresentBond c → automaticTermination c)
    (division : ∀ c, automaticTermination c → ¬ needsJudicialTermination c)
    : ¬ needsJudicialTermination caseMatter := division caseMatter (medievalRule caseMatter later)

/-- ST Suppl. 44.1. The marital union as a relation. -/
theorem a_shared_end_constitutes_a_relation_of_partnership
    (E F : Type)
    (first second : E)
    (household : F)
    (orderedTo : E → F → Prop)
    (partnersIn : E → E → F → Prop)
    (firstEnd : orderedTo first household)
    (secondEnd : orderedTo second household)
    (unionRule : ∀ x y g, orderedTo x g → orderedTo y g → partnersIn x y g)
    : partnersIn first second household := unionRule first second household firstEnd secondEnd

/-- ST Suppl. 44.2. The names of marriage. -/
theorem different_names_can_mark_essence_cause_and_effect
    (E F : Type)
    (union wedding parenthood : E)
    (conjunction consent offspring : F)
    (namesBy : E → F)
    (essence : namesBy union = conjunction)
    (cause : namesBy wedding = consent)
    (effect : namesBy parenthood = offspring)
    (distinction : conjunction ≠ offspring)
    : namesBy union ≠ namesBy parenthood ∧ namesBy wedding = consent := by simpa only [essence, effect] using And.intro distinction cause

/-- ST Suppl. 44.3. Comparing definitions of marriage. -/
theorem definitions_can_describe_a_bond_and_the_common_life_following_it
    (E F : Type)
    (bond : E)
    (household : F)
    (indissoluble : E → Prop)
    (ordersTo : E → F → Prop)
    (sharedLife : F → Prop)
    (unity : indissoluble bond)
    (ordering : ordersTo bond household)
    (effect : ∀ b h, ordersTo b h → sharedLife h)
    : indissoluble bond ∧ sharedLife household := ⟨unity, effect bond household ordering⟩

/-- ST Suppl. 45.1. Mutual consent as constitutive cause. -/
theorem the_contractual_sign_requires_mutual_consent
    (E : Type)
    (union : E)
    (sacramentalUnion contractualUnion mutuallyConsented : E → Prop)
    (bond : sacramentalUnion union)
    (externalSign : ∀ x, sacramentalUnion x → contractualUnion x)
    (contract : ∀ x, contractualUnion x → mutuallyConsented x)
    : mutuallyConsented union := contract union (externalSign union bond)

/-- ST Suppl. 45.2. Making one’s assent manifest to the other. -/
theorem mutual_obligation_requires_mutual_expression
    (E : Type)
    (first second : E)
    (undertakes manifests : E → E → Prop)
    (agreement : undertakes first second ∧ undertakes second first)
    (publicity : ∀ x y, undertakes x y → manifests x y)
    : manifests first second ∧ manifests second first := ⟨publicity first second agreement.1, publicity second first agreement.2⟩

/-- ST Suppl. 45.3. What future words signify. -/
theorem the_sacramental_sign_cannot_of_itself_effect_a_present_bond_when_its_sense_is_future
    (E : Type)
    (promise : E)
    (signifiesFuture signifiesPresent effectsPresent : E → Prop)
    (future : signifiesFuture promise)
    (tense : ∀ p, signifiesFuture p → ¬ signifiesPresent p)
    (sign : ∀ p, effectsPresent p → signifiesPresent p)
    : ¬ effectsPresent promise := fun h => tense promise future (sign promise h)

/-- ST Suppl. 45.4. Exterior words and simulated consent. -/
theorem externally_uttered_words_without_assent_do_not_constitute_the_bond
    (E : Type)
    (utterance : E)
    (spoken inwardAssent constitutesMarriage : E → Prop)
    (sound : spoken utterance)
    (deceit : ¬ inwardAssent utterance)
    (necessity : ∀ u, constitutesMarriage u → inwardAssent u)
    : spoken utterance ∧ ¬ constitutesMarriage utterance := ⟨sound, fun h => deceit (necessity utterance h)⟩

/-- ST Suppl. 45.5. Essence and solemnity in the law assumed here. -/
theorem omission_of_a_historical_solemnity_does_not_alone_erase_present_consent
    (E : Type)
    (caseMatter : E)
    (eligiblePartners presentMutualAssent publicSolemnity validUnderRule : E → Prop)
    (persons : eligiblePartners caseMatter)
    (promise : presentMutualAssent caseMatter)
    (privateRite : ¬ publicSolemnity caseMatter)
    (historicalRule : ∀ c, eligiblePartners c → presentMutualAssent c → validUnderRule c)
    : validUnderRule caseMatter ∧ ¬ publicSolemnity caseMatter := ⟨historicalRule caseMatter persons promise, privateRite⟩

/-- ST Suppl. 46.1. Swearing to a promise. -/
theorem an_oath_confirming_a_future_promise_does_not_change_its_tense
    (E F : Type)
    (promise sworn : E)
    (meaning : E → F)
    (future present : F)
    (initial : meaning promise = future)
    (confirmation : meaning sworn = meaning promise)
    (temporal : future ≠ present)
    : meaning sworn ≠ present := fun h => temporal (initial.symm.trans (confirmation.symm.trans h))

/-- ST Suppl. 46.2. External evidence and the inward act of consent. -/
theorem an_external_presumption_can_differ_from_the_inward_forum
    (E : Type)
    (caseMatter : E)
    (signsSupportBond inwardAssent presumedBond realBond : E → Prop)
    (signs : signsSupportBond caseMatter)
    (hiddenAbsence : ¬ inwardAssent caseMatter)
    (forum : ∀ c, signsSupportBond c → presumedBond c)
    (reality : ∀ c, realBond c → inwardAssent c)
    : presumedBond caseMatter ∧ ¬ realBond caseMatter := ⟨forum caseMatter signs, fun h => hiddenAbsence (reality caseMatter h)⟩

end Aquinas.Supplement
