import Scholasticism.Lombard.IntrinsicPropertiesArguments
namespace Lombard

/-- I.35.1–6 §2. A future evil is foreknown without being among the salvific goods prepared. -/
theorem foreknown_evil_exceeds_the_scope_of_predestined_goods {Object : Type}
    (fault : Object)
    (future knownAsFuture preparedGood good : Object → Prop)
    (occurrence : future fault)
    (evil : ¬ good fault)
    (foresight : ∀ x, future x → knownAsFuture x)
    (preparation : ∀ x, preparedGood x → good x) :
    knownAsFuture fault ∧ ¬ preparedGood fault := by
  exact ⟨foresight fault occurrence, fun h => evil (preparation fault h)⟩

/-- I.35.9 §§1–2. The work to be made is known already and does not yet exist in its nature. -/
theorem a_created_thing_is_known_before_its_natural_existence {Work : Type}
    (work : Work)
    (aboutToMake knownBefore existsBefore : Work → Prop)
    (planned : aboutToMake work)
    (intelligence : ∀ x, aboutToMake x → knownBefore x)
    (novelty : ∀ x, aboutToMake x → ¬ existsBefore x) :
    knownBefore work ∧ ¬ existsBefore work := by
  exact ⟨intelligence work planned, novelty work planned⟩

/-- I.36.1 §§1–2. Applied to the elect, the precreation knowledge of I.35.9 excludes identity of their nature with God. -/
theorem the_elect_can_be_present_to_knowledge_without_existing_in_the_divine_nature {Work : Type}
    (elect : Work)
    (aboutToMake knownBefore existsBefore ofDivineNature : Work → Prop)
    (chosen : aboutToMake elect)
    (intelligence : ∀ x, aboutToMake x → knownBefore x)
    (novelty : ∀ x, aboutToMake x → ¬ existsBefore x)
    (eternity : ∀ x, ofDivineNature x → existsBefore x) :
    knownBefore elect ∧ ¬ ofDivineNature elect := by
  have before := a_created_thing_is_known_before_its_natural_existence elect aboutToMake knownBefore existsBefore chosen intelligence novelty
  exact ⟨before.1, fun h => before.2 (eternity elect h)⟩

/-- I.36.2 §§3–5. Judgment of sin presupposes awareness, while the text denies approval to the fault. -/
theorem judgment_of_an_unapproved_fault_requires_knowledge_of_it {Act : Type}
    (fault : Act)
    (judged known approved : Act → Prop)
    (sentence : judged fault)
    (justice : ∀ x, judged x → known x)
    (disapproval : ¬ approved fault) :
    known fault ∧ ¬ (∀ x, known x → approved x) := by
  have knowledge := justice fault sentence
  exact ⟨knowledge, fun collapse => disapproval (collapse fault knowledge)⟩

/-- I.36.3–4. The causal senses of three prepositions are coextensive by common reference to authorship. -/
theorem the_three_prepositions_share_the_extension_of_divine_authorship {Thing : Type}
    (fromHim throughHim inHim authored : Thing → Prop)
    (source : ∀ x, fromHim x ↔ authored x)
    (instrument : ∀ x, throughHim x ↔ authored x)
    (presence : ∀ x, inHim x ↔ authored x) :
    ∀ x, (fromHim x ↔ throughHim x) ∧ (throughHim x ↔ inHim x) := by
  intro x
  exact ⟨(source x).trans (instrument x).symm, (instrument x).trans (presence x).symm⟩

/-- I.36 c.4. A created thing can be from the Son as well as from the Father despite the appropriation of from to the Father. SCTA pll1d36c4-d1e3501. -/
theorem the_appropriation_of_a_preposition_does_not_exclude_the_other_persons_from_the_creative_work {Person Work : Type}
    (father son : Person)
    (work : Work)
    (fromPerson : Work → Person → Prop)
    (distinct : son ≠ father)
    (creation : fromPerson work father)
    (undivided : ∀ w, fromPerson w father → fromPerson w son) :
    ¬ (∀ p, fromPerson work p → p = father) := by
  intro exclusive
  exact distinct (exclusive son (undivided work creation))

/-- I.35. Augustine asks how a nonexistent object could be known and how an unknown object could be created. SCTA pll1d35c9-d1e3504. -/
theorem both_sides_of_the_precreation_question_are_answered_when_the_mode_of_being_is_qualified {Work : Type}
    (work : Work)
    (planned known natural : Work → Prop)
    (presentToWisdom : Work → Prop)
    (intention : planned work)
    (art : ∀ w, planned w → known w)
    (before : ∀ w, planned w → ¬ natural w)
    (intentionalBeing : ∀ w, known w ↔ presentToWisdom w) :
    (presentToWisdom work ∧ ¬ natural work) ∧ ¬ (∀ w, ¬ natural w → ¬ known w) := by
  have prior := a_created_thing_is_known_before_its_natural_existence work planned known natural intention art before
  exact ⟨⟨(intentionalBeing work).1 prior.1, prior.2⟩, fun inference => inference work prior.2 prior.1⟩

/-- I.36 c.2 §2. The author restricts the causal reading of in God by the paired expressions from and through God and by divine authorship of goods. SCTA pll1d36c2-d1e3524. -/
theorem divine_authorship_restricts_all_three_causal_expressions_without_restricting_knowledge {Thing : Type}
    (fault : Thing)
    (inGod fromGod throughGod authored good known : Thing → Prop)
    (sense : ∀ x, inGod x → fromGod x ∧ throughGod x)
    (fromAuthor : ∀ x, fromGod x → authored x)
    (throughAuthor : ∀ x, throughGod x → authored x)
    (goodness : ∀ x, authored x → good x)
    (evil : ¬ good fault)
    (awareness : known fault) :
    known fault ∧ ¬ authored fault ∧ ¬ fromGod fault ∧ ¬ throughGod fault ∧ ¬ inGod fault := by
  have noAuthor : ¬ authored fault := fun made => evil (goodness fault made)
  have noSource : ¬ fromGod fault := fun h => noAuthor (fromAuthor fault h)
  have noMeans : ¬ throughGod fault := fun h => noAuthor (throughAuthor fault h)
  exact ⟨awareness, noAuthor, noSource, noMeans, fun h => noSource (sense fault h).1⟩

/-- I.35. Paul describes the persons elected before creation. Isaiah supplies the benefits prepared for them. Choice for a future good does not require possession of that good at the moment of election. SCTA pll1d35c4-d1e3499, pll1d35c4-d1e3502, pll1d35c4-d1e3528. SCTA pll1d35c4-d1e3544. -/
theorem persons_chosen_before_creation_can_have_goods_prepared_for_them_to_possess_later {Person Gift : Type}
    (recipient : Person)
    (crown : Gift)
    (chosenBefore awaits existsBefore : Person → Prop)
    (preparedFor possessedBefore : Gift → Person → Prop)
    (election : chosenBefore recipient)
    (destined : ∀ p, chosenBefore p → awaits p)
    (promise : ∀ p, awaits p → preparedFor crown p)
    (unmade : ¬ existsBefore recipient)
    (possession : ∀ g p, possessedBefore g p → existsBefore p) :
    (chosenBefore recipient ∧ preparedFor crown recipient ∧ ¬ possessedBefore crown recipient) ∧ ¬ (∀ g p, preparedFor g p → possessedBefore g p) := by
  have provision := promise recipient (destined recipient election)
  have futureGift : ¬ possessedBefore crown recipient := fun h => unmade (possession crown recipient h)
  exact ⟨⟨election, provision, futureGift⟩, fun collapse => futureGift (collapse crown recipient provision)⟩

/-- I.35. Lombard refers the life of the things made to the wisdom in which the maker knows them. He expressly excludes identity between the temporal creature and its creator. SCTA pll1d35c9-d1e3531. -/
theorem what_is_life_in_the_word_as_known_can_lack_natural_life_and_cannot_thereby_be_identified_with_the_creator {Object : Type}
    (work creator : Object)
    (planned knownBefore existedBefore livesByNature inLivingWisdom : Object → Prop)
    (design : planned work)
    (art : ∀ x, planned x → knownBefore x)
    (beforeCreation : ∀ x, planned x → ¬ existedBefore x)
    (eternal : existedBefore creator)
    (lifeOfWisdom : ∀ x, knownBefore x → inLivingWisdom x)
    (inanimate : ¬ livesByNature work) :
    (inLivingWisdom work ∧ ¬ livesByNature work) ∧ work ≠ creator ∧ ¬ (∀ x, inLivingWisdom x → x = creator) := by
  have before := a_created_thing_is_known_before_its_natural_existence work planned knownBefore existedBefore design art beforeCreation
  have present := lifeOfWisdom work before.1
  have other : work ≠ creator := fun same => before.2 (same ▸ eternal)
  exact ⟨⟨present, inanimate⟩, other, fun identity => other (identity work present)⟩

/-- I.35. Augustine compares two divisions of the Johannine clause. The earth, made in wisdom, supplies a counterexample to interpreting the first division as making every created thing itself life. SCTA pll1d35c9-d1e3531. -/
theorem augustines_earth_example_excludes_attaching_life_to_every_created_thing_in_its_own_nature {Object : Type}
    (earth : Object)
    (made inWisdom lifeItself livesByNature : Object → Prop)
    (creation : made earth)
    (sapiential : ∀ x, made x → inWisdom x)
    (stronger : ∀ x, lifeItself x → livesByNature x)
    (inanimate : ¬ livesByNature earth) :
    (made earth ∧ inWisdom earth ∧ ¬ lifeItself earth) ∧ ¬ (∀ x, made x ∧ inWisdom x → lifeItself x) := by
  have excluded : ¬ lifeItself earth := fun h => inanimate (stronger earth h)
  have madeInWisdom := sapiential earth creation
  exact ⟨⟨creation, madeInWisdom, excluded⟩, fun all => excluded (all earth ⟨creation, madeInWisdom⟩)⟩

/-- I.35. Lombard’s abbreviated appeal to Ambrose and Romans 4.17 concerns knowledge of what is yet to be. Ambrose applies the Creator’s knowledge of the ages to the ordained day of judgment, expressly as future. SCTA pll1d35c9-d1e3543. -/
theorem the_created_ages_and_the_foreordained_day_are_known_as_future_before_their_arrival {Event : Type}
    (day : Event)
    (ordered certainFuture alreadyArrived knownAsFuture : Event → Prop)
    (decree : ordered day)
    (ordinance : ∀ e, ordered e → certainFuture e)
    (futureKnowledge : ∀ e, certainFuture e → knownAsFuture e)
    (stillFuture : ¬ alreadyArrived day) :
    (knownAsFuture day ∧ ¬ alreadyArrived day) ∧ ¬ (∀ e, knownAsFuture e → alreadyArrived e) := by
  have known := futureKnowledge day (ordinance day decree)
  exact ⟨⟨known, stillFuture⟩, fun onlyPresent => stillFuture (onlyPresent day known)⟩

/-- I.35. The change from future to present to past on the creaturely side leaves the field present to the divine knowledge across all three stages. The psalm exemplifies retention of the past as well as foresight of the future. SCTA pll1d35c9-d1e3570. -/
theorem the_beauty_of_the_field_can_remain_present_to_wisdom_after_it_has_passed_from_creaturely_sight {Thing Stage : Type}
    (field : Thing)
    (before during afterward : Stage)
    (occurs known : Thing → Stage → Prop)
    (future : ¬ occurs field before)
    (crop : occurs field during)
    (past : ¬ occurs field afterward)
    (foreseen : known field before)
    (stable : ∀ x t u, known x t → known x u) :
    (known field before ∧ known field during ∧ known field afterward) ∧ (¬ occurs field before ∧ occurs field during ∧ ¬ occurs field afterward) ∧ ¬ (∀ x t, known x t → occurs x t) := by
  have current := stable field before during foreseen
  have remains := stable field before afterward foreseen
  exact ⟨⟨foreseen, current, remains⟩, ⟨future, crop, past⟩, fun all => past (all field afterward remains)⟩

/-- I.35. The change in the condition of the work cannot on Augustine’s account give the creator his first knowledge of it. Augustine invokes James 1.17 against a corresponding change of knowing in God. SCTA pll1d35c9-d1e3504. -/
theorem a_creatures_passage_into_existence_cannot_be_the_condition_for_the_creators_first_knowledge_of_it {Work : Type}
    (work : Work)
    (planned knownBefore existedBefore knownAfter existsAfter : Work → Prop)
    (design : planned work)
    (art : ∀ w, planned w → knownBefore w)
    (novelty : ∀ w, planned w → ¬ existedBefore w)
    (production : existsAfter work)
    (constancy : ∀ w, knownBefore w → knownAfter w) :
    (¬ existedBefore work ∧ existsAfter work) ∧ (knownBefore work ∧ knownAfter work) ∧ ¬ (∀ w, ¬ existedBefore w ∧ existsAfter w → ¬ knownBefore w) := by
  have earlier := a_created_thing_is_known_before_its_natural_existence work planned knownBefore existedBefore design art novelty
  exact ⟨⟨earlier.2, production⟩, ⟨earlier.1, constancy work earlier.1⟩, fun acquired => acquired work ⟨earlier.2, production⟩ earlier.1⟩

/-- I.35. Augustine distinguishes presence in divine wisdom and presence to an agent who needs a support, using the field offered to God and the pillar which supports the tired person. SCTA pll1d35c9-d1e3570. -/
theorem the_psalms_field_can_be_with_the_creator_without_being_something_the_creator_needs_from_the_worshipper {Thing : Type}
    (field pillar : Thing)
    (withCreator withHuman neededByHuman neededByCreator : Thing → Prop)
    (creation : withCreator field)
    (selfSufficiency : ∀ x, withCreator x → ¬ neededByCreator x)
    (nearby : withHuman pillar)
    (support : neededByHuman pillar) :
    (withCreator field ∧ ¬ neededByCreator field) ∧ (withHuman pillar ∧ neededByHuman pillar) ∧ ¬ (∀ x, withCreator x → neededByCreator x) := by
  have free := selfSufficiency field creation
  exact ⟨⟨creation, free⟩, ⟨nearby, support⟩, fun demands => free (demands field creation)⟩

/-- I.36. The possessive in the Augustinian quotation can refer to God or to the elect themselves. Both denials fit the same antecedent knowledge and election. SCTA pll1d36c1-d1e3537. -/
theorem the_two_referents_of_own_nature_leave_precreational_election_intact {Person : Type}
    (elect : Person)
    (planned presentBefore existsBefore sharesDivineNature createdLater : Person → Prop)
    (election : planned elect)
    (knowledge : ∀ x, planned x → presentBefore x)
    (novelty : ∀ x, planned x → ¬ existsBefore x)
    (eternity : ∀ x, sharesDivineNature x → existsBefore x)
    (fulfilment : ∀ x, planned x → createdLater x) :
    (presentBefore elect ∧ ¬ sharesDivineNature elect) ∧ (presentBefore elect ∧ ¬ existsBefore elect) ∧ createdLater elect := by
  have divine := the_elect_can_be_present_to_knowledge_without_existing_in_the_divine_nature elect planned presentBefore existsBefore sharesDivineNature election knowledge novelty eternity
  exact ⟨divine, ⟨divine.1, novelty elect election⟩, fulfilment elect election⟩

/-- I.36. In the sermon being quoted, Augustine excludes the merit of the recipient as the cause of his beginning to exist. This supports his distinction of selection from antecedent natural existence. SCTA pll1d36c1-d1e3509. -/
theorem the_future_recipient_cannot_have_already_earned_the_gift_of_being_created {Person : Type}
    (recipient : Person)
    (planned known existed earnedBeing : Person → Prop)
    (intention : planned recipient)
    (foresight : ∀ x, planned x → known x)
    (novelty : ∀ x, planned x → ¬ existed x)
    (agent : ∀ x, earnedBeing x → existed x) :
    (known recipient ∧ ¬ existed recipient ∧ ¬ earnedBeing recipient) ∧ ¬ (∀ x, planned x → earnedBeing x) := by
  have before := a_created_thing_is_known_before_its_natural_existence recipient planned known existed intention foresight novelty
  have unearned : ¬ earnedBeing recipient := fun merit => before.2 (agent recipient merit)
  exact ⟨⟨before.1, before.2, unearned⟩, fun requirement => unearned (requirement recipient intention)⟩

/-- I.36. Augustine explains the sentence of nonrecognition at judgment by disapproval while preserving the judges knowledge of the persons addressed. His letter applies the same distinction to 1 Corinthians 14. SCTA pll1d36c2-d1e3610. -/
theorem the_verdict_of_nonrecognition_identifies_a_disapproved_person_already_known_to_the_judge {Person : Type}
    (hearer : Person)
    (toldUnknown judged known approved : Person → Prop)
    (address : toldUnknown hearer)
    (tribunal : ∀ x, toldUnknown x → judged x)
    (justice : ∀ x, judged x → known x)
    (reproof : ∀ x, toldUnknown x → ¬ approved x) :
    (toldUnknown hearer ∧ known hearer ∧ ¬ approved hearer) ∧ ¬ (∀ x, toldUnknown x → ¬ known x) ∧ ¬ (∀ x, known x → approved x) := by
  have judgedCase := judgment_of_an_unapproved_fault_requires_knowledge_of_it hearer judged known approved (tribunal hearer address) justice (reproof hearer address)
  exact ⟨⟨address, judgedCase.1, reproof hearer address⟩, (fun literal => literal hearer address judgedCase.1), judgedCase.2⟩

/-- I.36. Ambrose pairs the single preposition in 1 Corinthians 8.6 with the inclusiveness of Colossians 1.16. Both directions of the supposed exclusion fail on the same created work. SCTA pll1d36c3-d1e3504. -/
theorem the_pauline_texts_exclude_reading_creation_through_the_son_as_denial_of_creation_in_him {Work : Type}
    (work : Work)
    (created throughSon inSon : Work → Prop)
    (creature : created work)
    (corinthians : ∀ x, created x → throughSon x)
    (colossians : ∀ x, created x → inSon x) :
    (∀ x, created x → throughSon x ∧ inSon x) ∧ ¬ (∀ x, throughSon x → ¬ inSon x) ∧ ¬ (∀ x, inSon x → ¬ throughSon x) := by
  have both : ∀ x, created x → throughSon x ∧ inSon x := fun x h => ⟨corinthians x h, colossians x h⟩
  have here := both work creature
  exact ⟨both, fun excludes => excludes work here.1 here.2, fun excludes => excludes work here.2 here.1⟩

/-- I.36. Augustine restricts the Pauline all to natures and distinguishes the voluntary damaging of a nature from that nature as a created good. SCTA pll1d36c3-d1e3585. -/
theorem an_agents_voluntary_fault_can_damage_a_created_nature_without_belonging_to_the_creators_works {Thing : Type}
    (nature fault : Thing)
    (isNature isFault contributesDamage voluntary fromHim throughHim inHim authored : Thing → Prop)
    (natural : isNature nature)
    (faultCase : isFault fault)
    (creation : ∀ x, isNature x → authored x)
    (faultOrigin : ∀ x, isFault x → contributesDamage x ∧ voluntary x)
    (restriction : ∀ x, authored x → ¬ isFault x)
    (origin : ∀ x, fromHim x ↔ authored x)
    (agency : ∀ x, throughHim x ↔ authored x)
    (presence : ∀ x, inHim x ↔ authored x) :
    (fromHim nature ∧ throughHim nature ∧ inHim nature) ∧ (contributesDamage fault ∧ voluntary fault) ∧ (¬ fromHim fault ∧ ¬ throughHim fault ∧ ¬ inHim fault) := by
  have shared := the_three_prepositions_share_the_extension_of_divine_authorship fromHim throughHim inHim authored origin agency presence
  have source := (origin nature).2 (creation nature natural)
  have through := (shared nature).1.mp source
  have excluded : ¬ fromHim fault := fun h => restriction fault ((origin fault).1 h) faultCase
  have noThrough : ¬ throughHim fault := fun h => excluded ((shared fault).1.mpr h)
  exact ⟨⟨source, through, (shared nature).2.mp through⟩, faultOrigin fault faultCase, ⟨excluded, noThrough, fun h => noThrough ((shared fault).2.mpr h)⟩⟩

/-- I.36. Augustines analogy distinguishes generation from the common source of a house and a child. His next sentence supplies the limit on the builders need for material. SCTA pll1d36c5-d1e3501. -/
theorem a_builder_and_a_father_can_be_one_source_while_the_material_of_the_house_differs_from_him {Thing : Type}
    (son house timber : Thing)
    (fromFather ofFather fromTimber madeByHuman externalMaterial : Thing → Prop)
    (begotten : ofFather son)
    (derivation : ∀ x, ofFather x → fromFather x)
    (building : madeByHuman house)
    (craft : ∀ x, madeByHuman x → fromFather x)
    (material : fromTimber house)
    (outside : ∀ x, fromTimber x → ¬ ofFather x)
    (wood : externalMaterial timber) :
    (fromFather son ∧ ofFather son) ∧ (fromFather house ∧ ¬ ofFather house ∧ fromTimber house) ∧ son ≠ house ∧ (∃ x, externalMaterial x) := by
  have buildingDistinction := outside house material
  have different : son ≠ house := fun eq => buildingDistinction (eq ▸ begotten)
  exact ⟨⟨derivation son begotten, begotten⟩, ⟨craft house building, buildingDistinction, material⟩, different, ⟨timber, wood⟩⟩

/-- I.35. Providence sometimes stands for foreknowledge, which reaches future evil as well as good. Disposition looks to what God will do. Naming a fault as provided in the predictive use therefore yields no attribution of the fault as a divine work. SCTA pll1d35c5-d1e3499. -/
theorem providence_in_the_sense_of_foresight_cannot_make_a_foreseen_fault_a_work_which_god_will_himself_perform {Object : Type}
    (fault : Object)
    (future knownAhead disposedForMaking godsWork providedAsForeseen : Object → Prop)
    (occurs : future fault)
    (foresight : ∀ x, future x → knownAhead x)
    (usage : ∀ x, knownAhead x → providedAsForeseen x)
    (disposition : ∀ x, disposedForMaking x → godsWork x)
    (privation : ¬ godsWork fault) :
    providedAsForeseen fault ∧ ¬ disposedForMaking fault ∧ ¬ (∀ x, providedAsForeseen x → disposedForMaking x) := by
  have seen := usage fault (foresight fault occurs)
  have notMade : ¬ disposedForMaking fault := fun planned => privation (disposition fault planned)
  exact ⟨seen,notMade,fun switch => notMade (switch fault seen)⟩

/-- I.35. Eternal divine self-knowledge supplies an actual known object which is not future. Divine knowledge of all futures cannot therefore convert into the assertion that every known object is future. SCTA pll1d35c6-d1e3499. -/
theorem an_eternal_object_of_self_knowledge_lies_outside_foreknowledge_even_when_every_future_is_known {Object : Type}
    (god : Object)
    (known future foreknown : Object → Prop)
    (self : known god)
    (eternal : ¬ future god)
    (range : ∀ x, foreknown x → future x)
    (allFutures : ∀ x, future x → foreknown x) :
    (known god ∧ ¬ foreknown god) ∧ ¬ (∀ x, known x → foreknown x) ∧ (∀ x, future x ↔ foreknown x) := by
  have notFutureKnowledge : ¬ foreknown god := fun h => eternal (range god h)
  exact ⟨⟨self,notFutureKnowledge⟩, fun collapse => notFutureKnowledge (collapse god self), fun x => ⟨allFutures x,range x⟩⟩

/-- I.35. The Master says that Creator, in its relative signification here, does not signify the essence. Foreknower both refers to a future and designates the essence. Sharing a terminus outside God therefore does not settle how the essential reality is signified. SCTA pll1d35c7-d1e3534. -/
theorem the_relative_names_creator_and_foreknower_have_different_essential_signification_in_the_masters_stated_comparison {Name : Type}
    (creator foreknower : Name)
    (relative signifiesEssence : Name → Prop)
    (nameOfMaker : relative creator ∧ ¬ signifiesEssence creator)
    (nameOfKnower : relative foreknower ∧ signifiesEssence foreknower) :
    (relative creator ∧ relative foreknower ∧ creator ≠ foreknower) ∧ ¬ (∀ term, relative term → signifiesEssence term) ∧ ¬ (∀ term, relative term → ¬ signifiesEssence term) := by
  have apart : creator ≠ foreknower := fun same => nameOfMaker.2 (same.symm ▸ nameOfKnower.2)
  exact ⟨⟨nameOfMaker.1,nameOfKnower.1,apart⟩, fun all => nameOfMaker.2 (all creator nameOfMaker.1), fun none => none foreknower nameOfKnower.1 nameOfKnower.2⟩

/-- I.35. The objectors put the loss of future objects in abstract, verbal and personal forms. The counterfactual is consistent with divine self-knowledge across all three formulations. Its transfer to the nonexistence of the subject therefore fails. SCTA pll1d35c7-d1e3522. -/
theorem the_absence_of_an_object_for_the_abstract_verbal_and_personal_forms_of_foreknowledge_does_not_remove_the_ever_knowing_subject {Object : Type}
    (god : Object)
    (known foreknown future : Object → Prop)
    (hasForesight doesForeknow isForeknowing existsGod : Prop)
    (self : known god)
    (restriction : ∀ x, foreknown x → future x)
    (withoutFutures : ∀ x, ¬ future x)
    (subject : known god → existsGod)
    (abstractForm : hasForesight → (∃ x, foreknown x))
    (verbalForm : doesForeknow → (∃ x, foreknown x))
    (personalForm : isForeknowing → (∃ x, foreknown x)) :
    ((∃ x, known x) ∧ existsGod) ∧ (¬ hasForesight ∧ ¬ doesForeknow ∧ ¬ isForeknowing) ∧ ¬ (¬ isForeknowing → ¬ existsGod) := by
  have remaining := knowledge_can_remain_without_a_future_object god known foreknown future self restriction withoutFutures
  have absent := remaining.2
  have noName : ¬ isForeknowing := fun title => absent (personalForm title)
  exact ⟨⟨remaining.1,subject self⟩, ⟨fun term => absent (abstractForm term), fun act => absent (verbalForm act), noName⟩, fun transfer => transfer noName (subject self)⟩

/-- I.35. In his commentary on Lombard Aquinas distinguishes the operation itself from the relation consequent on it. He assigns the Master’s negative claim to naming from the relation. In the Summa he presents the operation as the ground of direct essential signification. SCTA pll1d35c7-d1e3534. -/
theorem the_operation_and_the_relation_supply_distinct_considerations_of_the_name_creator_in_aquinass_explanation_of_the_master {Name Aspect : Type}
    (creator foreknower : Name)
    (act relation : Aspect)
    (relative relationallyNamesEssence : Name → Prop)
    (signifiesEssenceUnder : Name → Aspect → Prop)
    (maker : relative creator ∧ ¬ relationallyNamesEssence creator)
    (knower : relative foreknower ∧ relationallyNamesEssence foreknower)
    (explanation : ∀ t, signifiesEssenceUnder t relation ↔ relationallyNamesEssence t)
    (operation : signifiesEssenceUnder creator act) :
    (signifiesEssenceUnder creator act ∧ ¬ signifiesEssenceUnder creator relation ∧ act ≠ relation) ∧ (relative foreknower ∧ signifiesEssenceUnder foreknower relation) ∧ ¬ (∀ aspect, signifiesEssenceUnder creator aspect) ∧ ¬ (∀ t, relative t → relationallyNamesEssence t) := by
  have asRead := the_relative_names_creator_and_foreknower_have_different_essential_signification_in_the_masters_stated_comparison creator foreknower relative relationallyNamesEssence maker knower
  have negative : ¬ signifiesEssenceUnder creator relation := fun yes => maker.2 ((explanation creator).1 yes)
  have positive := (explanation foreknower).2 knower.2
  exact ⟨⟨operation,negative,fun same => negative (same ▸ operation)⟩, ⟨asRead.1.2.1,positive⟩, fun all => negative (all relation),asRead.2.1⟩

/-- I.35. Two tests of the range of one knowledge. SCTA pll1d35c1-d1e3504. -/
theorem the_one_divine_knowledge_can_have_different_object_ranges_under_knowledge_foreknowledge_and_preparation {Object : Type}
    (god fault : Object)
    (known foreknown future prepared good : Object → Prop)
    (self : known god)
    (eternal : ¬ future god)
    (occurs : future fault)
    (evil : ¬ good fault)
    (allFutures : ∀ x, future x → foreknown x)
    (range : ∀ x, foreknown x → future x)
    (prepares : ∀ x, prepared x → good x) :
    (known god ∧ ¬ foreknown god) ∧ (foreknown fault ∧ ¬ prepared fault) ∧ ¬ (∀ x, known x ↔ foreknown x) ∧ ¬ (∀ x, foreknown x ↔ prepared x) := by
  have first := an_eternal_object_of_self_knowledge_lies_outside_foreknowledge_even_when_every_future_is_known god known future foreknown self eternal range allFutures
  have second := foreknown_evil_exceeds_the_scope_of_predestined_goods fault future foreknown prepared good occurs evil allFutures prepares
  exact ⟨first.1,second,fun all => first.1.2 ((all god).1 self),fun all => second.2 ((all fault).1 second.1)⟩

/-- I.35. Those who await and those who love. SCTA pll1d35c4-d1e3528. -/
theorem the_two_descriptions_of_those_for_whom_gifts_are_prepared_retain_the_distinction_from_possession_at_election {Person Gift : Type}
    (person : Person)
    (gift : Gift)
    (elected waits loves existsBefore : Person → Prop)
    (prepared possessedThen : Gift → Person → Prop)
    (election : elected person)
    (expectation : ∀ p, elected p → waits p)
    (charity : loves person)
    (prophet : ∀ p, waits p → prepared gift p)
    (apostle : ∀ p, loves p → prepared gift p)
    (uncreated : ¬ existsBefore person)
    (possession : ∀ g p, possessedThen g p → existsBefore p) :
    (waits person ∧ loves person ∧ prepared gift person ∧ ¬ possessedThen gift person) ∧ (∀ p, waits p ∨ loves p → prepared gift p) ∧ ¬ (∀ g p, prepared g p → possessedThen g p) := by
  have prior := persons_chosen_before_creation_can_have_goods_prepared_for_them_to_possess_later person gift elected waits existsBefore prepared possessedThen election expectation prophet uncreated possession
  exact ⟨⟨expectation person election,charity,prior.1.2.1,prior.1.2.2⟩,(fun p h => h.elim (prophet p) (apostle p)),prior.2⟩

/-- I.35. The qualification in God alone perfectly knows himself. SCTA pll1d35c6-d1e3499. -/
theorem knowing_god_in_part_is_compatible_with_only_god_having_exhaustive_self_knowledge {Knower Truth : Type}
    (god creature : Knower)
    (received beyond : Truth)
    (aboutGod : Truth → Prop)
    (knows : Knower → Truth → Prop)
    (comprehends : Knower → Prop)
    (divine : ∀ t, aboutGod t → knows god t)
    (seen : aboutGod received ∧ knows creature received)
    (limit : aboutGod beyond ∧ ¬ knows creature beyond)
    (account : ∀ k, comprehends k ↔ (∀ t, aboutGod t → knows k t)) :
    (comprehends god ∧ ¬ comprehends creature) ∧ (∃ t, aboutGod t ∧ knows creature t) ∧ god ≠ creature ∧ ¬ (∀ k, (∃ t, aboutGod t ∧ knows k t) → comprehends k) := by
  have all := (account god).2 divine
  have someTruth : ∃ t, aboutGod t ∧ knows creature t := ⟨received,seen⟩
  have limited : ¬ comprehends creature := fun h => limit.2 ((account creature).1 h beyond limit.1)
  exact ⟨⟨all,limited⟩,someTruth,fun eq => limited (eq ▸ all),fun rule => limited (rule creature someTruth)⟩

/-- I.35. The suppressed steps in the second modal objection. SCTA pll1d35c7-d1e3522. -/
theorem two_possible_orders_can_agree_in_the_knowing_subject_while_differing_in_the_application_of_the_foreknower_title {Order Object : Type}
    (actual emptyOrder : Order)
    (god work : Object)
    (known foreknown future : Order → Object → Prop)
    (existsGod : Order → Prop)
    (foreknower : Order → Prop)
    (self : ∀ w, known w god)
    (being : ∀ w, known w god → existsGod w)
    (restriction : ∀ w x, foreknown w x → future w x)
    (without : ∀ x, ¬ future emptyOrder x)
    (here : foreknown actual work)
    (title : ∀ w, foreknower w ↔ (∃ x, foreknown w x)) :
    (foreknower actual ∧ ¬ foreknower emptyOrder) ∧ (existsGod actual ∧ existsGod emptyOrder) ∧ ¬ (∃ w, ¬ existsGod w) ∧ ¬ (∀ w, ¬ foreknower w → ¬ existsGod w) := by
  have prior := knowledge_can_remain_without_a_future_object god (known emptyOrder) (foreknown emptyOrder) (future emptyOrder) (self emptyOrder) (restriction emptyOrder) without
  have missing : ¬ foreknower emptyOrder := fun h => prior.2 ((title emptyOrder).1 h)
  have all : ∀ w, existsGod w := fun w => being w (self w)
  exact ⟨⟨(title actual).2 ⟨work,here⟩,missing⟩,⟨all actual,all emptyOrder⟩,(fun ⟨w,no⟩ => no (all w)),fun rule => rule emptyOrder missing (all emptyOrder)⟩

/-- I.35. How the counterfactual extends to the other temporal names. SCTA pll1d35c7-d1e3545. -/
theorem in_the_supposed_absence_of_future_works_or_recipients_the_three_temporal_denominations_jointly_lack_objects {Object : Type}
    (god : Object)
    (known foreknown future disposed destined governed : Object → Prop)
    (self : known god)
    (without : ∀ x, ¬ future x)
    (foresees : ∀ x, foreknown x → future x)
    (toMake : ∀ x, disposed x → future x)
    (toSave : ∀ x, destined x → future x)
    (toGovern : ∀ x, governed x → future x) :
    (∃ x, known x) ∧ ¬ (∃ x, foreknown x) ∧ ¬ (∃ x, disposed x ∨ destined x ∨ governed x) := by
  have prior := knowledge_can_remain_without_a_future_object god known foreknown future self foresees without
  refine ⟨prior.1,prior.2,?_⟩
  rintro ⟨x,work | recipient | subject⟩
  · exact without x (toMake x work)
  · exact without x (toSave x recipient)
  · exact without x (toGovern x subject)

/-- I.35. Why the absence of creation would not diminish divine wisdom. SCTA pll1d35c8-d1e3501. -/
theorem unchanged_divine_wisdom_across_the_two_orders_is_consistent_with_a_difference_among_the_things_known_as_future {Order Object Reality Degree : Type}
    (actual emptyOrder : Order)
    (work : Object)
    (essence wisdom : Order → Reality)
    (perfection : Reality → Degree)
    (future foreknown : Order → Object → Prop)
    (simplicity : ∀ w, wisdom w = essence w)
    (unchanged : essence actual = essence emptyOrder)
    (present : foreknown actual work)
    (range : ∀ w x, foreknown w x → future w x)
    (without : ∀ x, ¬ future emptyOrder x) :
    (wisdom actual = wisdom emptyOrder ∧ perfection (wisdom actual) = perfection (wisdom emptyOrder)) ∧ (foreknown actual work ∧ ¬ foreknown emptyOrder work) ∧ ¬ (∀ w v, wisdom w = wisdom v → (∀ x, foreknown w x ↔ foreknown v x)) := by
  have equal := (simplicity actual).trans (unchanged.trans (simplicity emptyOrder).symm)
  have no : ¬ foreknown emptyOrder work := fun h => without work (range emptyOrder work h)
  exact ⟨⟨equal,congrArg perfection equal⟩,⟨present,no⟩,fun all => no ((all actual emptyOrder equal work).1 present)⟩

/-- I.35. Why the author of all things knows the heavenly and earthly creation. SCTA pll1d35c8-d1e3501. -/
theorem ambrosiasters_argument_from_the_creator_of_the_heavenly_and_earthly_things_does_not_require_a_scriptural_list_of_every_art {Object : Type}
    (heavenly earthly omitted : Object)
    (creature fromAuthor knownToAuthor taughtInWriting : Object → Prop)
    (members : creature heavenly ∧ creature earthly ∧ creature omitted)
    (creation : ∀ x, creature x → fromAuthor x)
    (authorship : ∀ x, fromAuthor x → knownToAuthor x)
    (silence : ¬ taughtInWriting omitted) :
    (knownToAuthor heavenly ∧ knownToAuthor earthly) ∧ (∀ x, creature x → knownToAuthor x) ∧ ¬ (∀ x, knownToAuthor x → taughtInWriting x) := by
  have all : ∀ x, creature x → knownToAuthor x := fun x h => authorship x (creation x h)
  exact ⟨⟨all heavenly members.1,all earthly members.2.1⟩,all,fun rule => silence (rule omitted (all omitted members.2.2))⟩

/-- I.35. The two goods and the one election. SCTA pll1d35c4-d1e3544. -/
theorem the_present_good_of_justice_and_the_future_crown_can_have_one_eternal_election_as_their_ground {Person Gift : Type}
    (recipient : Person)
    (justice crown : Gift)
    (chosen existed alreadyHoly : Person → Prop)
    (planned realizedHere realizedLater : Gift → Person → Prop)
    (election : chosen recipient)
    (before : ¬ existed recipient)
    (earlier : ∀ p, alreadyHoly p → existed p)
    (gifts : ∀ p, chosen p → planned justice p ∧ planned crown p)
    (now : realizedHere justice recipient)
    (later : realizedLater crown recipient ∧ ¬ realizedHere crown recipient) :
    (planned justice recipient ∧ planned crown recipient ∧ justice ≠ crown) ∧ (realizedHere justice recipient ∧ realizedLater crown recipient) ∧ ¬ (∀ p, chosen p → alreadyHoly p) := by
  have both := gifts recipient election
  have distinctGift : justice ≠ crown := fun eq => later.2 (eq ▸ now)
  exact ⟨⟨both.1,both.2,distinctGift⟩,⟨now,later.1⟩,fun priority => before (earlier recipient (priority recipient election))⟩

/-- I.36. One essence and two relations to an object. SCTA pll1d36c1-d1e3504. -/
theorem the_identity_of_divine_knowledge_with_essence_does_not_transfer_the_known_object_to_the_order_of_consubstantial_things {Object Reality : Type}
    (person : Object)
    (knowing essence : Reality)
    (planned existed divine : Object → Prop)
    (present : Reality → Object → Prop)
    (identity : knowing = essence)
    (chosen : planned person)
    (intelligence : ∀ x, planned x → present knowing x)
    (later : ∀ x, planned x → ¬ existed x)
    (eternal : ∀ x, divine x → existed x) :
    (present knowing person ∧ present essence person ∧ ¬ divine person) ∧ ¬ (∀ x, present essence x → divine x) := by
  have p := the_elect_can_be_present_to_knowledge_without_existing_in_the_divine_nature person planned (present knowing) existed divine chosen intelligence later eternal
  have there : present essence person := identity ▸ p.1
  exact ⟨⟨p.1,there,p.2⟩,fun all => p.2 (all person there)⟩

/-- I.36. The beneficiaries themselves are also promised. SCTA pll1d36c1-d1e3509. -/
theorem a_promise_can_include_the_recipients_own_existence_as_well_as_a_good_to_be_given_to_that_recipient {Person Gift : Type}
    (person : Person)
    (gift : Gift)
    (promisedPerson known existed earned born : Person → Prop)
    (promisedGift given : Gift → Person → Prop)
    (promise : promisedPerson person)
    (willGive : promisedGift gift person)
    (foresees : ∀ x, promisedPerson x → known x)
    (futureBirth : ∀ x, promisedPerson x → ¬ existed x)
    (agent : ∀ x, earned x → existed x)
    (creates : ∀ x, promisedPerson x → born x)
    (fulfils : ∀ g x, promisedGift g x → born x → given g x) :
    (known person ∧ ¬ existed person ∧ ¬ earned person) ∧ (born person ∧ given gift person) ∧ ¬ (∀ g x, promisedGift g x → existed x) := by
  have p := the_future_recipient_cannot_have_already_earned_the_gift_of_being_created person promisedPerson known existed earned promise foresees futureBirth agent
  have actual := creates person promise
  exact ⟨p.1,⟨actual,fulfils gift person willGive actual⟩,fun all => p.1.2.1 (all gift person willGive)⟩

/-- I.36. Whose memory is darkened in Psalm 16. SCTA pll1d36c2-d1e3549. -/
theorem the_sinners_forgetfulness_of_god_is_compatible_with_the_judges_knowledge_of_the_hidden_fault {Person Act : Type}
    (sinner : Person)
    (fault : Act)
    (fillsMemory : Act → Person → Prop)
    (remembersGod : Person → Prop)
    (judged known approved : Act → Prop)
    (image : fillsMemory fault sinner)
    (darkness : ∀ a p, fillsMemory a p → ¬ remembersGod p)
    (sentence : judged fault)
    (justice : ∀ a, judged a → known a)
    (prohibited : ¬ approved fault) :
    (¬ remembersGod sinner ∧ known fault ∧ ¬ approved fault) ∧ ¬ (∀ a p, fillsMemory a p → ¬ known a) := by
  have p := judgment_of_an_unapproved_fault_requires_knowledge_of_it fault judged known approved sentence justice prohibited
  exact ⟨⟨darkness fault sinner image,p.1,prohibited⟩,fun all => all fault sinner image p.1⟩

/-- I.36. The missing verb and the third group in Psalm 74. SCTA pll1d36c2-d1e3564. -/
theorem the_three_groups_in_cassiodoruss_reading_of_east_west_and_desert_mountains_can_all_be_known_to_the_judge {Person : Type}
    (teacher : Person)
    (east west desert present known approved : Person → Prop)
    (orient : ∀ p, east p → present p)
    (occident : ∀ p, west p → present p)
    (mountain : ∀ p, desert p → present p)
    (judge : ∀ p, present p → known p)
    (falseTeaching : desert teacher)
    (disapproval : ¬ approved teacher) :
    (∀ p, east p ∨ west p ∨ desert p → known p) ∧ (known teacher ∧ ¬ approved teacher) ∧ ¬ (∀ p, present p → approved p) := by
  have classes : ∀ p, east p ∨ west p ∨ desert p → known p := by
    intro p casesOf
    rcases casesOf with x | y | z
    · exact judge p (orient p x)
    · exact judge p (occident p y)
    · exact judge p (mountain p z)
  exact ⟨classes,⟨judge teacher (mountain teacher falseTeaching),disapproval⟩,fun all => disapproval (all teacher (mountain teacher falseTeaching))⟩

/-- I.36. Two readings of the hidden things. SCTA pll1d36c2-d1e3591. -/
theorem cassiodoruss_two_readings_of_hidden_things_allow_both_a_disapproved_fault_and_a_good_reserved_for_the_faithful {Object : Type}
    (fault gift : Object)
    (hidden known forbidden benefit approved received grateful : Object → Prop)
    (negative : hidden fault ∧ forbidden fault)
    (positive : hidden gift ∧ benefit gift)
    (discerned : ∀ x, forbidden x → known x ∧ ¬ approved x)
    (good : ∀ x, benefit x → approved x)
    (bestowed : received gift)
    (ingratitude : ¬ grateful gift) :
    (hidden fault ∧ known fault ∧ ¬ approved fault) ∧ (hidden gift ∧ approved gift ∧ received gift ∧ ¬ grateful gift) ∧ ¬ (∀ x, hidden x → approved x) ∧ ¬ (∀ x, hidden x → ¬ approved x) := by
  have n := discerned fault negative.2
  have y := good gift positive.2
  exact ⟨⟨negative.1,n⟩,⟨positive.1,y,bestowed,ingratitude⟩,fun all => n.2 (all fault negative.1),fun all => all gift positive.1 y⟩

/-- I.36. The warning to Evodius and the limit of its application. SCTA pll1d36c2-d1e3610. -/
theorem the_pauline_warning_about_disregarding_the_lords_command_does_not_condemn_every_believer_without_a_clear_vision_of_the_divine_nature {Person : Type}
    (believer dissenter : Person)
    (faith sees disregards condemnedForDisregard : Person → Prop)
    (trust : faith believer)
    (incomplete : ¬ sees believer)
    (listens : ¬ disregards believer)
    (offence : disregards dissenter)
    (criterion : ∀ p, condemnedForDisregard p ↔ disregards p) :
    (faith believer ∧ ¬ sees believer ∧ ¬ condemnedForDisregard believer) ∧ condemnedForDisregard dissenter ∧ ¬ (∀ p, ¬ sees p → condemnedForDisregard p) := by
  have safe : ¬ condemnedForDisregard believer := fun h => listens ((criterion believer).1 h)
  exact ⟨⟨trust,incomplete,safe⟩,(criterion dissenter).2 offence,fun all => safe (all believer incomplete)⟩

/-- I.36. Life received and the work of human hands. SCTA pll1d36c3-d1e3548. -/
theorem the_dependence_of_the_living_being_in_acts_leaves_no_support_for_making_a_human_artifact_the_source_of_divine_life {Thing : Type}
    (person image : Thing)
    (fromGod throughGod inGod authored givesGodLife : Thing → Prop)
    (makes : Thing → Thing → Prop)
    (life : fromGod person)
    (source : ∀ x, fromGod x ↔ authored x)
    (agency : ∀ x, throughGod x ↔ authored x)
    (presence : ∀ x, inGod x ↔ authored x)
    (artifact : makes person image)
    (underived : ∀ x, ¬ givesGodLife x) :
    (throughGod person ∧ inGod person) ∧ (makes person image ∧ ¬ givesGodLife image) ∧ ¬ (∀ p x, inGod p → makes p x → givesGodLife x) := by
  have all := the_three_prepositions_share_the_extension_of_divine_authorship fromGod throughGod inGod authored source agency presence
  have through := ((all person).1).1 life
  have inside := ((all person).2).1 through
  exact ⟨⟨through,inside⟩,⟨artifact,underived image⟩,fun rule => underived image (rule person image inside artifact)⟩

/-- I.36. Two independent limits on what comes from God. SCTA pll1d36c5-d1e3534. -/
theorem the_house_and_the_fault_witness_two_different_failures_of_converse_in_the_summary_of_divine_causation_and_knowledge {Object : Type}
    (house fault : Object)
    (fromGod ofSubstance made known : Object → Prop)
    (building : made house)
    (maker : ∀ x, made x → fromGod x)
    (other : ∀ x, made x → ¬ ofSubstance x)
    (generation : ∀ x, ofSubstance x → fromGod x)
    (knowledge : ∀ x, fromGod x → known x)
    (evil : known fault ∧ ¬ fromGod fault) :
    (∀ x, ofSubstance x → known x) ∧ (∃ x, fromGod x ∧ ¬ ofSubstance x) ∧ (known fault ∧ ¬ fromGod fault) ∧ ¬ (∀ x, known x → fromGod x) := by
  have order := from_god_is_wider_than_of_his_substance house fromGod ofSubstance made building maker other generation
  exact ⟨fun x hx => knowledge x (order.1 x hx),order.2,evil,fun all => evil.2 (all fault evil.1)⟩

/-- I.36. The last preposition and the single recipient of glory. SCTA pll1d36c4-d1e3513. -/
theorem the_three_personal_appropriations_leave_the_single_recipient_of_the_apostolic_doxology_undivided {Word Person Deity : Type}
    (origin through finalWord : Word)
    (father son spirit : Person)
    (god : Deity)
    (refers : Word → Person)
    (deityOf : Person → Deity)
    (first : refers origin = father)
    (second : refers through = son)
    (third : refers finalWord = spirit)
    (different : father ≠ son)
    (common : ∀ p, deityOf p = god) :
    (refers origin ≠ refers through ∧ refers finalWord = spirit) ∧ (deityOf (refers origin) = deityOf (refers through) ∧ deityOf (refers through) = deityOf (refers finalWord)) ∧ ¬ (∃ x y, deityOf (refers x) ≠ deityOf (refers y)) := by
  have persons : refers origin ≠ refers through := fun eq => different (first.symm.trans (eq.trans second))
  have unity : ∀ x y, deityOf (refers x) = deityOf (refers y) := fun x y => (common (refers x)).trans (common (refers y)).symm
  exact ⟨⟨persons,third⟩,⟨unity origin through,unity through finalWord⟩,fun ⟨x,y,h⟩ => h (unity x y)⟩

end Lombard
