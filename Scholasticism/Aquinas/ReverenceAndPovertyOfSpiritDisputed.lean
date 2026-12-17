import Scholasticism.Aquinas.FearCharityAndBeginningsDisputed

namespace Aquinas.ReverenceAndPovertyOfSpiritDisputed

/-- II-II.19.9, arg. 1. The objection argues from unity of the Spirit as source of gifts and virtues and treats fear and hope as opposed in the relevant respect. -/
theorem opposition_to_a_virtue_would_exclude_a_gift_if_the_opposition_were_in_the_same_respect
    {H : Type}
    (gift virtue : H → Prop)
    (contrary : H → H → Prop)
    (fear hope : H)
    (hopeVirtue : virtue hope)
    (opposition : contrary fear hope)
    (unity : ∀ g v, gift g → virtue v → ¬ contrary g v) :
    ¬ gift fear := fun h => unity fear hope h hopeVirtue opposition

/-- II-II.19.9, arg. 2. The objection takes God as feared to specify fear in the same way that God specifies a theological virtue. -/
theorem the_appeal_to_god_as_object_needs_a_rule_that_makes_every_relation_to_god_a_formal_object
    {H : Type}
    (concernsGod formallyDivine theological : H → Prop)
    (fear : H)
    (relation : concernsGod fear)
    (identification : ∀ h, concernsGod h → formallyDivine h)
    (classification : ∀ h, formallyDivine h → theological h) :
    theological fear := classification fear (identification fear relation)

/-- II-II.19.9, arg. 3. The objection appeals to love as the origin of fear, treating origin in a theological virtue as sharing its classification. -/
theorem a_taxonomy_inherited_by_every_effect_from_its_source_would_make_fear_a_theological_virtue
    {H : Type}
    (theological : H → Prop)
    (arisesFrom : H → H → Prop)
    (fear love : H)
    (charity : theological love)
    (origin : arisesFrom fear love)
    (inheritance : ∀ x y, arisesFrom x y → theological y → theological x) :
    theological fear := inheritance fear love origin charity

/-- II-II.19.9, arg. 4. Gregory says that fear is given against pride. The objection invokes humility’s opposition to pride in order to assimilate the two remedies. -/
theorem remedies_with_a_common_opposite_would_be_identical_only_under_an_extra_uniqueness_rule
    {H V : Type}
    (opposes : H → V → Prop)
    (fear humility : H)
    (pride : V)
    (gregory : opposes fear pride)
    (humilityOffice : opposes humility pride)
    (uniqueness : ∀ x y v, opposes x v → opposes y v → x = y) :
    fear = humility := uniqueness fear humility pride gregory humilityOffice

/-- II-II.19.9, arg. 5. The objection passes from gifts as aids to virtues to a universal ranking and takes hope, directed toward good, to outrank fear. -/
theorem the_ranking_objection_requires_every_gift_to_be_more_perfect_than_every_virtue
    {H : Type}
    (gift virtue : H → Prop)
    (better : H → H → Prop)
    (fear hope : H)
    (hopeVirtue : virtue hope)
    (rankOfHope : better hope fear)
    (universalRank : ∀ g v, gift g → virtue v → better g v)
    (asymmetry : ∀ x y, better x y → ¬ better y x) :
    ¬ gift fear := fun h => asymmetry hope fear rankOfHope (universalRank fear hope h hopeVirtue)

/-- II-II.19.9, s. c.. Aquinas cites the received enumeration in Isaiah 11. The interpretation of the listed spirits as gifts of the Holy Spirit supplies its theological classification. -/
theorem the_reading_of_isaiah_eleven_places_fear_of_the_lord_among_the_gifts
    {H : Type}
    (listedByIsaiah giftOfSpirit : H → Prop)
    (fearOfLord : H)
    (isaiah : listedByIsaiah fearOfLord)
    (listInterpretation : ∀ h, listedByIsaiah h → giftOfSpirit h) :
    giftOfSpirit fearOfLord := listInterpretation fearOfLord isaiah

/-- II-II.19.9, ad 1. Filial fear regards withdrawal from divine help, while hope regards the availability of that help. The reply distinguishes the two possible failures. -/
theorem trust_in_divine_help_is_compatible_with_fearing_ones_own_withdrawal_from_it
    {P : Type}
    (trustsAid fearsWithdrawal fearsDefectOfAid : P → Prop)
    (person : P)
    (hope : trustsAid person)
    (filial : fearsWithdrawal person)
    (ground : ∀ p, trustsAid p → ¬ fearsDefectOfAid p) :
    ∃ p, trustsAid p ∧ fearsWithdrawal p ∧ ¬ fearsDefectOfAid p := ⟨person, hope, filial, ground person hope⟩

/-- II-II.19.9, ad 2. Aquinas explicitly returns to the first article of the question. God as the good from which separation is feared is distinct from the evil avoided. -/
theorem the_earlier_distinction_between_god_and_the_evil_feared_blocks_the_object_objection
    {O : Type}
    (fearedAsEvil evil : O → Prop)
    (god : O)
    (formalObject : ∀ x, fearedAsEvil x → evil x)
    (goodness : ¬ evil god) :
    ¬ fearedAsEvil god := Aquinas.ObjectsAndDirectionsOfFearDisputed.the_future_evil_aspect_of_fear_excludes_identifying_its_evil_with_god fearedAsEvil evil god formalObject goodness

/-- II-II.19.9, ad 3. The reply takes love as an origin shared by many affections. Perfection of the different affections can still require different habits. -/
theorem a_common_origin_in_love_can_support_distinct_affective_habits
    {A H : Type}
    (arisesFromLove : A → Prop)
    (perfectedBy : A → H)
    (first second : A)
    (commonSource : arisesFromLove first ∧ arisesFromLove second)
    (differentHabits : perfectedBy first ≠ perfectedBy second) :
    ¬ (∃ h, ∀ a, arisesFromLove a → perfectedBy a = h) := fun ⟨_, h⟩ => differentHabits ((h first commonSource.1).trans (h second commonSource.2).symm)

/-- II-II.19.9, ad 4. The reply reads Sirach 10 as locating pride’s beginning in refusal of subjection to God. A gift that excludes that beginning can prepare humility. -/
theorem reverence_excludes_the_refusal_of_subjection_on_which_pride_depends
    {P : Type}
    (reveres submits refusesToSubmit : P → Prop)
    (person : P)
    (reverence : reveres person)
    (filialMovement : ∀ p, reveres p → submits p)
    (contradiction : ∀ p, submits p → ¬ refusesToSubmit p) :
    ¬ refusesToSubmit person := contradiction person (filialMovement person reverence)

/-- II-II.19.9, ad 5. The brief reply refers to the preceding answer, where theological virtues are principles of gifts and gifts are principles of intellectual and moral virtues. -/
theorem the_order_of_gifts_relative_to_theological_virtues_differs_from_their_order_relative_to_moral_virtues
    {H : Type}
    (principleOf : H → H → Prop)
    (hope fear humility : H)
    (theologicalPriority : principleOf hope fear)
    (giftPriority : principleOf fear humility)
    (irreflexive : ∀ h, ¬ principleOf h h) :
    hope ≠ fear ∧ fear ≠ humility := ⟨fun e => irreflexive fear (e ▸ theologicalPriority), fun e => irreflexive humility (e ▸ giftPriority)⟩

/-- II-II.19.10, arg. 1. The objection cites Augustine on charity growing as fear diminishes and treats the scope of fear as unrestricted. -/
theorem reading_augustine_without_a_qualification_would_apply_decrease_to_every_kind_of_fear
    {K S : Type}
    (diminishes : K → S → S → Prop)
    (greaterCharity : S → S → Prop)
    (filial : K)
    (earlier later : S)
    (growth : greaterCharity later earlier)
    (broadReading : ∀ k x y, greaterCharity x y → diminishes k x y) :
    diminishes filial later earlier := broadReading filial later earlier growth

/-- II-II.19.10, arg. 2. The objection combines the growth of hope with charity and a claimed decrease of fear as hope grows. -/
theorem the_chain_from_increasing_charity_through_hope_to_lower_fear_requires_a_specified_kind_of_fear
    {S : Type}
    (greaterCharity greaterHope lowerFear : S → S → Prop)
    (hopeGrowth : ∀ x y, greaterCharity x y → greaterHope x y)
    (decrease : ∀ x y, greaterHope x y → lowerFear x y) :
    ∀ x y, greaterCharity x y → lowerFear x y := fun x y h => decrease x y (hopeGrowth x y h)

/-- II-II.19.10, arg. 3. The objection infers diminished fear from growing union through an identification of fear with the separation that union removes. -/
theorem the_union_objection_depends_on_treating_fear_as_actual_separation
    {S : Type}
    (closerUnion lessSeparation lessFear : S → S → Prop)
    (union : ∀ x y, closerUnion x y → lessSeparation x y)
    (identification : ∀ x y, lessSeparation x y → lessFear x y) :
    ∀ x y, closerUnion x y → lessFear x y := fun x y h => identification x y (union x y h)

/-- II-II.19.10, s. c.. The text from the Eighty-Three Questions describes fear as perfecting wisdom in one who loves God and neighbor. -/
theorem augustines_account_of_completed_wisdom_includes_fear_in_someone_who_loves_fully
    {P : Type}
    (perfectInWisdom lovesFully hasFearOfGod : P → Prop)
    (wise : P)
    (wisdom : perfectInWisdom wise)
    (formOfWisdom : ∀ p, perfectInWisdom p → lovesFully p)
    (augustine : ∀ p, perfectInWisdom p → hasFearOfGod p) :
    ∃ p, lovesFully p ∧ hasFearOfGod p := ⟨wise, formOfWisdom wise wisdom, augustine wise wisdom⟩

/-- II-II.19.10, ad 1. The reply restricts the cited decrease to fear of penalty. The proof applies the respondeo’s distinction of the two directions of change. -/
theorem augustines_statement_regarding_penalty_allows_filial_reverence_to_grow
    {S : Type}
    (strongerLove greaterFilial lessPenal : S → S → Prop)
    (early late : S)
    (growth : strongerLove late early)
    (reverence : ∀ x y, strongerLove x y → greaterFilial x y)
    (confidence : ∀ x y, strongerLove x y → lessPenal x y) :
    greaterFilial late early ∧ lessPenal late early := Aquinas.HopeAndFear.greater_love_can_increase_fear_of_offense_while_lowering_fear_of_penalty strongerLove greaterFilial lessPenal early late growth reverence confidence

/-- II-II.19.10, ad 2. Aquinas distinguishes diminished anxiety about punishment from increasing concern about separation from the one expected to help. -/
theorem stronger_confidence_in_a_helper_can_make_a_person_more_concerned_about_offending_the_helper
    {S : Type}
    (strongerHope moreCertainOfAid moreWaryOfOffense : S → S → Prop)
    (expectation : ∀ x y, strongerHope x y → moreCertainOfAid x y)
    (reliance : ∀ x y, moreCertainOfAid x y → moreWaryOfOffense x y) :
    ∀ x y, strongerHope x y → moreWaryOfOffense x y := fun x y h => reliance x y (expectation x y h)

/-- II-II.19.10, ad 3. The reply distinguishes being separated from wishing to avoid separation and adds that charity acknowledges God as above the lover. -/
theorem reverent_avoidance_of_separation_can_coexist_with_a_present_union_of_love
    {P : Type}
    (unitedInLove avoidsSeparation actuallySeparated : P → Prop)
    (person : P)
    (love : unitedInLove person)
    (filialConcern : avoidsSeparation person)
    (union : ∀ p, unitedInLove p → ¬ actuallySeparated p) :
    ¬ (∀ p, avoidsSeparation p → actuallySeparated p) := fun h => union person love (h person filialConcern)

/-- II-II.19.11, arg. 1. The objection reads Proverbs 1 as removing fear of evils from beatitude and extends that to every sense of fear. -/
theorem removing_every_threat_of_evil_would_remove_every_fear_only_if_all_fear_were_anxious
    {P : Type}
    (blessed anticipatesEvil hasFear : P → Prop)
    (proverbs : ∀ p, blessed p → ¬ anticipatesEvil p)
    (broadFear : ∀ p, hasFear p → anticipatesEvil p) :
    ∀ p, blessed p → ¬ hasFear p := fun p h f => proverbs p h (broadFear p f)

/-- II-II.19.11, arg. 2. First John 3 promises likeness to God. The objection extends absence of fear in God to those made like God. -/
theorem likeness_to_god_excludes_fear_only_if_likeness_transfers_every_predicate
    {P : Type}
    (likeGod fears : P → Prop)
    (god blessed : P)
    (john : likeGod blessed)
    (divineCondition : ¬ fears god)
    (completeTransfer : ∀ p, likeGod p → (fears p ↔ fears god)) :
    ¬ fears blessed := fun h => divineCondition ((completeTransfer blessed john).1 h)

/-- II-II.19.11, arg. 3. The objection compares the perfections of hope and fear, then transfers the cessation of the supposedly higher habit to the lower. -/
theorem the_inference_from_the_passing_of_hope_to_the_passing_of_fear_requires_a_rank_based_rule_of_persistence
    {H : Type}
    (superiorTo : H → H → Prop)
    (persists : H → Prop)
    (hope fear : H)
    (ranking : superiorTo hope fear)
    (hopePasses : ¬ persists hope)
    (transfer : ∀ x y, superiorTo x y → persists y → persists x) :
    ¬ persists fear := fun h => hopePasses (transfer hope fear ranking h)

/-- II-II.19.11, s. c.. The cited Psalm says that holy fear endures forever. The formal reading conditions persistence at beatitude on the scope of that temporal phrase. -/
theorem the_psalms_enduring_holy_fear_requires_a_sense_capable_of_persisting
    {S : Type}
    (includedInEverlasting : S → Prop)
    (hasHolyFear : S → Prop)
    (beatitude : S)
    (psalm : ∀ s, includedInEverlasting s → hasHolyFear s)
    (scope : includedInEverlasting beatitude) :
    hasHolyFear beatitude := psalm beatitude scope

/-- II-II.19.11, ad 1. Aquinas invokes Augustine’s distinction between solicitous watchfulness for evil and secure fear. -/
theorem the_security_in_proverbs_excludes_anxiety_while_permitting_a_reverence_free_of_danger
    {P : Type}
    (secure anticipatesPenalty reveres : P → Prop)
    (blessed : P)
    (beatitude : secure blessed)
    (absenceOfDanger : ∀ p, secure p → ¬ anticipatesPenalty p)
    (reverence : reveres blessed) :
    reveres blessed ∧ ¬ anticipatesPenalty blessed := Aquinas.HopeAndFear.secure_beatitude_excludes_anxiety_while_preserving_reverence secure anticipatesPenalty reveres blessed beatitude absenceOfDanger reverence

/-- II-II.19.11, ad 2. The reply invokes Dionysius on likeness and unlikeness and identifies an asymmetry between cause and creature. -/
theorem a_creature_can_resemble_god_in_beatitude_while_remaining_subject_to_god
    {P : Type}
    (resemblesGod hasSuperior : P → Prop)
    (god blessed : P)
    (likeness : resemblesGod blessed)
    (subjection : hasSuperior blessed)
    (divineIndependence : ¬ hasSuperior god) :
    ¬ (∀ p, resemblesGod p → (hasSuperior p ↔ hasSuperior god)) := fun h => divineIndependence ((h blessed likeness).1 subjection)

/-- II-II.19.11, ad 3. The present fruition of beatitude takes away the condition of hope, while the creature’s relation to God remains a ground for reverence. -/
theorem the_end_of_futurity_and_the_persistence_of_creaturely_dependence_have_different_consequences
    {P : Type}
    (stillAwaitsBeatitude hasHope dependent persistsInReverence : P → Prop)
    (blessed : P)
    (enjoyment : ¬ stillAwaitsBeatitude blessed)
    (future : ∀ p, hasHope p → stillAwaitsBeatitude p)
    (creature : dependent blessed)
    (reverence : ∀ p, dependent p → persistsInReverence p) :
    ¬ hasHope blessed ∧ persistsInReverence blessed := ⟨fun h => enjoyment (future blessed h), reverence blessed creature⟩

/-- II-II.19.12, arg. 1. The objector puts fear at the beginning and reads the command to sell one’s goods in Matthew 19 as an invitation to perfection. -/
theorem the_objection_from_matthew_assumes_an_initial_gift_cannot_correspond_to_an_act_of_perfection
    {G B : Type}
    (initial : G → Prop)
    (perfectAct : B → Prop)
    (corresponds : G → B → Prop)
    (fear : G)
    (poverty : B)
    (beginning : initial fear)
    (matthew : perfectAct poverty)
    (exclusion : ∀ g b, initial g → perfectAct b → ¬ corresponds g b) :
    ¬ corresponds fear poverty := exclusion fear poverty beginning matthew

/-- II-II.19.12, arg. 2. The Psalm associates fear with bodily restraint, which the objection connects most closely with mourning. -/
theorem the_objection_picks_mourning_by_treating_restraint_of_bodily_pleasure_as_the_principal_correspondence
    {G B : Type}
    (restrainsBody : G → Prop)
    (chieflyExpressesRestraint : B → Prop)
    (bestMatch : G → B → Prop)
    (fear : G)
    (mourning : B)
    (psalm : restrainsBody fear)
    (proposedBeatitude : chieflyExpressesRestraint mourning)
    (matching : ∀ g b, restrainsBody g → chieflyExpressesRestraint b → bestMatch g b) :
    bestMatch fear mourning := matching fear mourning psalm proposedBeatitude

/-- II-II.19.12, arg. 3. The objector joins the hope of filial glory in Romans 5 with the beatitude of the peacemakers who are called children of God. -/
theorem the_argument_for_peacemaking_needs_a_rule_transferring_correspondence_from_hope_to_fear
    {H B : Type}
    (allied : H → H → Prop)
    (fitting : H → B → Prop)
    (fear hope : H)
    (peacemaking : B)
    (pairing : allied fear hope)
    (filialGlory : fitting hope peacemaking)
    (transfer : ∀ x y b, allied x y → fitting y b → fitting x b) :
    fitting fear peacemaking := transfer fear hope peacemaking pairing filialGlory

/-- II-II.19.12, arg. 4. The objection supposes that no fruit corresponds to fear and uses the correspondence of fruits with beatitudes to exclude a beatitude too. -/
theorem the_negative_inference_from_the_list_of_fruits_requires_a_fruit_for_each_corresponding_beatitude
    {H B F : Type}
    (beatitudeOf : H → B → Prop)
    (fruitOf : H → F → Prop)
    (fear : H)
    (objectorsInventory : ∀ f, ¬ fruitOf fear f)
    (correspondence : ∀ h b, beatitudeOf h b → ∃ f, fruitOf h f) :
    ¬ (∃ b, beatitudeOf fear b) := fun ⟨b, h⟩ => let ⟨f, hf⟩ := correspondence fear b h; objectorsInventory f hf

/-- II-II.19.12, s. c.. Augustine’s commentary on the Sermon on the Mount connects the humble with the poor in spirit and deems fear fitting for the humble. -/
theorem augustines_reading_of_poverty_of_spirit_meets_fear_at_humility
    {P : Type}
    (poorInSpirit humble fittingFear : P → Prop)
    (person : P)
    (beatitude : poorInSpirit person)
    (augustinianReading : ∀ p, poorInSpirit p → humble p)
    (fittingness : ∀ p, humble p → fittingFear p) :
    fittingFear person := fittingness person (augustinianReading person beatitude)

/-- II-II.19.12, ad 1. The reply reads Matthew’s renunciation in relation to spiritual perfection and retains a role for reverence in mature wisdom. -/
theorem renunciation_can_be_a_way_toward_perfection_without_of_itself_being_its_completion
    {A : Type}
    (renunciation ordersToPerfection completesPerfection : A → Prop)
    (act : A)
    (poverty : renunciation act)
    (way : ∀ a, renunciation a → ordersToPerfection a)
    (incomplete : ¬ completesPerfection act) :
    ¬ (∀ a, ordersToPerfection a → completesPerfection a) := fun h => incomplete (h act (way act poverty))

/-- II-II.19.12, ad 2. The reply identifies the direct point of contact as the displacement of undue self-magnification. Mourning enters through a further consequence. -/
theorem reverent_subjection_directly_opposes_the_self_exaltation_excluded_by_spiritual_poverty
    {P : Type}
    (reveres submits inflatesSelf : P → Prop)
    (person : P)
    (fear : reveres person)
    (deference : ∀ p, reveres p → submits p)
    (humility : ∀ p, submits p → ¬ inflatesSelf p) :
    ¬ inflatesSelf person := Aquinas.HopeAndFear.reverent_submission_can_displace_inflated_self_estimation reveres submits inflatesSelf person fear deference humility

/-- II-II.19.12, ad 3. Hope regards the end toward which movement tends. Fear concerns withdrawal from impediments to subjection to God and thereby fits the first beatitude. -/
theorem moving_toward_an_end_and_withdrawing_from_an_obstacle_distinguish_two_orders_of_correspondence
    {H B : Type}
    (pointsToEnd withdrawsFromObstacle : H → Prop)
    (terminal initial : B → Prop)
    (fitsEnd fitsBeginning : H → B → Prop)
    (hope fear : H)
    (finalBeatitude poverty : B)
    (hopefulMotion : pointsToEnd hope)
    (fearfulMotion : withdrawsFromObstacle fear)
    (lastPlace : terminal finalBeatitude)
    (firstPlace : initial poverty)
    (endMatch : ∀ h b, pointsToEnd h → terminal b → fitsEnd h b)
    (beginningMatch : ∀ h b, withdrawsFromObstacle h → initial b → fitsBeginning h b) :
    fitsEnd hope finalBeatitude ∧ fitsBeginning fear poverty := ⟨endMatch hope finalBeatitude hopefulMotion lastPlace, beginningMatch fear poverty fearfulMotion firstPlace⟩

/-- II-II.19.12, ad 4. Aquinas points to modesty, continence and chastity as fruits whose moderation of temporal goods fits the gift of fear. -/
theorem the_moderation_of_temporal_goods_supplies_examples_among_the_fruits
    {F : Type}
    (isFruit moderatesTemporalUse fittingForFear : F → Prop)
    (modesty : F)
    (paulineFruit : isFruit modesty)
    (moderation : moderatesTemporalUse modesty)
    (correspondence : ∀ f, isFruit f → moderatesTemporalUse f → fittingForFear f) :
    ∃ f, isFruit f ∧ fittingForFear f := ⟨modesty, paulineFruit, correspondence modesty paulineFruit moderation⟩

end Aquinas.ReverenceAndPovertyOfSpiritDisputed
