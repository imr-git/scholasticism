import Scholasticism.Lombard.PerseveranceAndDivineLoveArguments
namespace Lombard

/-- III.33.3. The cessation of relief of misery does not require cessation of justice in subjection to God. SCTA pl-l3d33c1-d1e118, pl-l3d33c3-d1e124, pl-l3d33c3-d1e133, pl-l3d33c3-d1e139. -/
theorem the_cessation_of_misery_ends_almsgiving_without_ending_justice {State : Type}
    (glory : State)
    (misery givesRelief subjectToGod just : State → Prop)
    (blessed : ¬ misery glory)
    (relief : ∀ s, givesRelief s → misery s)
    (order : subjectToGod glory)
    (justice : ∀ s, subjectToGod s → just s) :
    just glory ∧ ¬ givesRelief glory := by
  exact ⟨justice glory order, fun helps => blessed (relief glory helps)⟩

/-- III.33.3. A proper future act of prudence need not involve anticipating dangers. SCTA pl-l3d33c1-d1e118, pl-l3d33c3-d1e129, pl-l3d33c3-d1e133, pl-l3d33c3-d1e139. -/
theorem prudence_can_order_goods_even_where_practical_danger_has_ceased {State : Type}
    (glory : State)
    (ordersGoods prudent danger : State → Prop)
    (ranking : ordersGoods glory)
    (wise : ∀ s, ordersGoods s → prudent s)
    (secure : ¬ danger glory) :
    prudent glory ∧ ¬ (∀ s, prudent s → danger s) := by
  have virtue := wise glory ranking
  exact ⟨virtue, fun needsDanger => secure (needsDanger glory virtue)⟩

/-- III.34.1–3,8. Persistence of the gift with the reverential use alone. SCTA pl-l3d34c3-d1e163. -/
theorem retention_of_reverence_preserves_a_use_of_fear_after_risk_of_separation_ceases {State : Type}
    (glory : State)
    (reverence giftFear separationRisk : State → Prop)
    (submission : reverence glory)
    (useOfGift : ∀ s, reverence s → giftFear s)
    (security : ¬ separationRisk glory) :
    giftFear glory ∧ ¬ (∀ s, giftFear s → separationRisk s) := by
  have gift := useOfGift glory submission
  exact ⟨gift, fun all => security (all glory gift)⟩

/-- III.34.7. A beginning by preparation differs from a beginning within a good already present. SCTA pl-l3d34c7-d1e115, pl-l3d34c7-d1e121, pl-l3d34c7-d1e128. -/
theorem servile_and_initial_fear_can_both_be_beginnings_without_coexisting_with_wisdom_in_the_same_way {Fear : Type}
    (servile initial : Fear)
    (beginning coexistsWithWisdom prepares belongsToWisdom : Fear → Prop)
    (first : prepares servile)
    (second : belongsToWisdom initial)
    (preparation : ∀ f, prepares f → beginning f)
    (inception : ∀ f, belongsToWisdom f → beginning f ∧ coexistsWithWisdom f)
    (departure : ¬ coexistsWithWisdom servile) :
    (beginning servile ∧ beginning initial) ∧ servile ≠ initial := by
  have mixed := inception initial second
  exact ⟨⟨preparation servile first, mixed.1⟩, fun eq => departure (eq ▸ mixed.2)⟩

/-- III.34.8–9. Christ’s natural shrinking from suffering supplies no servile dread. SCTA pl-l3d34c8-d1e121, pl-l3d34c9-d1e115, pl-l3d34c9-d1e118, pl-l3d34c9-d1e121. -/
theorem natural_aversion_to_death_in_christ_need_not_be_servile_fear {Person : Type}
    (christ : Person)
    (fearsPain fearsCondemnation servile : Person → Prop)
    (nature : fearsPain christ)
    (innocence : ¬ fearsCondemnation christ)
    (criterion : ∀ p, servile p → fearsCondemnation p) :
    fearsPain christ ∧ ¬ (∀ p, fearsPain p → servile p) := by
  exact ⟨nature, fun all => innocence (criterion christ (all christ nature))⟩

/-- III.34. Why two kinds of fear can be listed alongside four. SCTA pl-l3d34c4-d1e115, pl-l3d34c4-d1e140. -/
theorem bedes_two_names_and_the_fourfold_account_group_fears_differently {Kind Name : Type}
    (servile initial : Kind)
    (classification : Kind → Name)
    (distinct : servile ≠ initial)
    (commonName : classification servile = classification initial) :
    ¬ (∀ x y, classification x = classification y → x = y) := by
  exact fun separates => distinct (separates servile initial commonName)

/-- III.34. Ambrose reads Isaiah’s many designations with the singular giver. SCTA pl-l3d34c2-d1e124. -/
theorem several_named_gifts_can_be_distributed_by_the_one_spirit {Gift Giver : Type}
    (wisdom understanding : Gift)
    (spirit : Giver)
    (distributor : Gift → Giver)
    (distinct : wisdom ≠ understanding)
    (wisdomGift : distributor wisdom = spirit)
    (understandingGift : distributor understanding = spirit) :
    (∃ x y, x ≠ y ∧ distributor x = distributor y) ∧ ¬ (∀ x y, distributor x = distributor y → x = y) := by
  have one := wisdomGift.trans understandingGift.symm
  exact ⟨⟨wisdom, understanding, distinct, one⟩, fun rule => distinct (rule wisdom understanding one)⟩

/-- III.34. Augustine reconciles the permanence of chaste fear with charity expelling the fear of punishment. SCTA pl-l3d34c5-d1e115, pl-l3d34c5-d1e136. -/
theorem the_fear_of_punishment_excluded_by_perfect_charity_and_the_chaste_fear_praised_by_the_psalm_have_different_objects {Person Fear : Type}
    (lover : Person)
    (penal chaste : Fear)
    (persists : Person → Fear → Prop)
    (concernsPenalty seeksCommunion : Fear → Prop)
    (fearOfPenalty : concernsPenalty penal)
    (desireForGood : seeksCommunion chaste)
    (perfectLove : ¬ persists lover penal)
    (psalm : persists lover chaste) :
    (concernsPenalty penal ∧ ¬ persists lover penal) ∧ (seeksCommunion chaste ∧ persists lover chaste) ∧ penal ≠ chaste := by
  exact ⟨⟨fearOfPenalty, perfectLove⟩, ⟨desireForGood, psalm⟩, fun equal => perfectLove (equal ▸ psalm)⟩

/-- III.34. Ambrose places the seven sanctifications in the blessed angels. Their example rules out a necessary exclusion of the seven gifts from the state of glory. Application to future saints needs the further premise about the gifts common to the blessed. SCTA pl-l3d34c2-d1e115, pl-l3d34c2-d1e142. -/
theorem the_angelic_possession_of_the_seven_gifts_refutes_their_necessary_incompatibility_with_glory {Gift Recipient : Type}
    (angel saint : Recipient)
    (seven : Gift → Prop)
    (glorified : Recipient → Prop)
    (holds : Recipient → Gift → Prop)
    (angelicGlory : glorified angel)
    (ambrose : ∀ g, seven g → holds angel g)
    (humanGlory : glorified saint)
    (commonGifts : ∀ x g, glorified x → seven g → holds angel g → holds x g) :
    (∃ x, glorified x ∧ (∀ g, seven g → holds x g)) ∧ (∀ g, seven g → holds saint g) ∧ ¬ (∀ x, glorified x → (∃ g, seven g ∧ ¬ holds x g)) := by
  refine ⟨⟨angel, angelicGlory, ambrose⟩, fun g gift => commonGifts saint g humanGlory gift (ambrose g gift), ?_⟩
  intro excludes
  obtain ⟨g, gift, missing⟩ := excludes angel angelicGlory
  exact missing (ambrose g gift)

/-- III.34. Identifying the bearer of Isaiah’s shoot-and-flower oracle with Christ transfers the listed gifts to him. The predicate called shoot here denotes the messianic bearer. The comparison with Jerome below handles readings on which the rod itself denotes Mary. Isaiah includes the fear of the Lord in the series. SCTA pl-l3d34c3-d1e115. -/
theorem the_spirit_resting_on_the_shoot_of_jesse_supports_each_gift_in_christ_including_fear {Gift Person : Type}
    (christ : Person)
    (fear : Gift)
    (shoot : Person → Prop)
    (seven : Gift → Prop)
    (restsOn possessed : Person → Gift → Prop)
    (messianic : shoot christ)
    (isaiah : ∀ p g, shoot p → seven g → restsOn p g)
    (reading : ∀ p g, restsOn p g → possessed p g)
    (lastGift : seven fear) :
    (∀ g, seven g → possessed christ g) ∧ possessed christ fear ∧ ¬ (∀ p, shoot p → ¬ possessed p fear) := by
  have allGifts := fun g (hg : seven g) => reading christ g (isaiah christ g messianic hg)
  have fearGift := allGifts fear lastGift
  exact ⟨allGifts, fearGift, fun rule => rule christ messianic fearGift⟩

/-- III.34. Bede on Proverbs distinguishes fear of the angry master and fear of offending the beloved father. His expressed conclusion about their cessation is paired with the permanence of charity in knowing God. SCTA pl-l3d34c3-d1e121, pl-l3d34c3-d1e157. -/
theorem the_cessation_of_fear_of_punishment_and_of_offense_does_not_entail_the_cessation_of_charity {State : Type}
    (glory : State)
    (fearsPenalty fearsOffense charity knowsGod : State → Prop)
    (first : ¬ fearsPenalty glory)
    (second : ¬ fearsOffense glory)
    (completion : knowsGod glory)
    (wisdom : ∀ s, knowsGod s → charity s) :
    (¬ fearsPenalty glory ∧ ¬ fearsOffense glory) ∧ charity glory ∧ ¬ (∀ s, charity s → fearsPenalty s ∨ fearsOffense s) := by
  have love := wisdom glory completion
  exact ⟨⟨first, second⟩, love, fun all => (all glory love).elim first second⟩

/-- III.34. Augustine on Psalm 5 distinguishes worship toward the temple during progress from entrance into the house upon fulfillment of the promise. Fear helps the pilgrim while perfect love expels it in the friend who arrives. SCTA pl-l3d34c3-d1e144, pl-l3d34c3-d1e157. -/
theorem the_approach_to_the_temple_and_entry_into_the_house_distinguish_the_two_stages_of_fear {State : Type}
    (journey arrival : State)
    (towardTemple entersHouse protectiveFear friend : State → Prop)
    (approach : towardTemple journey)
    (advance : ∀ s, towardTemple s → protectiveFear s)
    (promise : entersHouse arrival)
    (fulfilled : ∀ s, entersHouse s → friend s)
    (perfectLove : ∀ s, friend s → ¬ protectiveFear s) :
    (protectiveFear journey ∧ ¬ protectiveFear arrival) ∧ journey ≠ arrival ∧ ¬ (∀ s, entersHouse s → protectiveFear s) := by
  have before := advance journey approach
  have after := perfectLove arrival (fulfilled arrival promise)
  exact ⟨⟨before, after⟩, (fun eq => after (eq ▸ before)), fun all => after (all arrival promise)⟩

/-- III.34. The objection generalizes the cited cessation of fear. If fear is wholly absent from a blessed subject, one member of the seven is absent there. SCTA pl-l3d34c3-d1e157, pl-l3d34c3-d1e160. -/
theorem denying_every_use_of_fear_in_glory_would_exclude_the_full_sevenfold_gift {Gift Recipient : Type}
    (blessed : Recipient)
    (fear : Gift)
    (seven : Gift → Prop)
    (holds : Recipient → Gift → Prop)
    (lastGift : seven fear)
    (cessation : ¬ holds blessed fear) :
    (∃ g, seven g ∧ ¬ holds blessed g) ∧ ¬ (∀ g, seven g → holds blessed g) := by
  exact ⟨⟨fear, lastGift, cessation⟩, fun complete => cessation (complete fear lastGift)⟩

/-- III.34. Lombard answers the missing-member objection by keeping reverence as an exercise of filial fear without supposing any fear of offending or separation among the blessed. SCTA pl-l3d34c3-d1e163, pl-l3d34c8-d1e115, pl-l3d34c8-d1e121. -/
theorem retaining_reverence_answers_the_missing_gift_objection_without_retaining_fear_of_offense {Gift State : Type}
    (fear : Gift)
    (glory : State)
    (seven : Gift → Prop)
    (holds : State → Gift → Prop)
    (reverence separationRisk fearsOffense : State → Prop)
    (otherGifts : ∀ g, seven g → g ≠ fear → holds glory g)
    (submission : reverence glory)
    (useOfGift : ∀ s, reverence s → holds s fear)
    (security : ¬ separationRisk glory)
    (innocence : ¬ fearsOffense glory) :
    (∀ g, seven g → holds glory g) ∧ holds glory fear ∧ (¬ fearsOffense glory ∧ ¬ separationRisk glory) ∧ ¬ (∀ s, holds s fear → separationRisk s) := by
  have enduring := retention_of_reverence_preserves_a_use_of_fear_after_risk_of_separation_ceases glory reverence (fun s => holds s fear) separationRisk submission useOfGift security
  refine ⟨?_, enduring.1, ⟨innocence, security⟩, enduring.2⟩
  intro g member
  by_cases same : g = fear
  · exact same ▸ enduring.1
  · exact otherGifts g member same

/-- III.34. The reported minority position ascribes fear in Christ and angels only by its effect. A shared effect supplies no sufficient reason for equating that reading with a continuing gift. SCTA pl-l3d34c3-d1e172. -/
theorem the_effect_only_reading_of_fear_and_the_reading_of_a_persisting_gift_differ_despite_their_common_effect {Reading : Type}
    (lombard effectOnly : Reading)
    (reverence giftInItself : Reading → Prop)
    (shared : reverence lombard ∧ reverence effectOnly)
    (habit : giftInItself lombard)
    (restricted : ¬ giftInItself effectOnly) :
    lombard ≠ effectOnly ∧ ¬ (∀ x, reverence x → giftInItself x) ∧ (∃ x, reverence x ∧ giftInItself x) := by
  exact ⟨(fun eq => restricted (eq ▸ habit)), (fun all => restricted (all effectOnly shared.2)), ⟨lombard, shared.1, habit⟩⟩

/-- III.33. Wisdom 8.7 names sobriety and virtue alongside prudence and justice. Lombard takes the first term for temperance and the last for fortitude in the fourfold classification. SCTA pl-l3d33c1-d1e127. -/
theorem the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names {Name Virtue : Type}
    (sobriety prudence justice virtue : Name)
    (temperance prudential just strength : Virtue)
    (signifies : Name → Virtue)
    (cited : Name → Prop)
    (list : cited sobriety ∧ cited prudence ∧ cited justice ∧ cited virtue)
    (first : signifies sobriety = temperance)
    (second : signifies prudence = prudential)
    (third : signifies justice = just)
    (fourth : signifies virtue = strength) :
    (∃ n, cited n ∧ signifies n = temperance) ∧ (∃ n, cited n ∧ signifies n = prudential) ∧ (∃ n, cited n ∧ signifies n = just) ∧ (∃ n, cited n ∧ signifies n = strength) := by
  exact ⟨⟨sobriety, list.1, first⟩, ⟨prudence, list.2.1, second⟩, ⟨justice, list.2.2.1, third⟩, ⟨virtue, list.2.2.2, fourth⟩⟩

/-- III.33. The objection in Ciceros Hortensius takes away each earthly occasion in turn. Augustine grants the cessation of those works while questioning the inference to a cessation of the virtues themselves. SCTA pl-l3d33c3-d1e115, pl-l3d33c3-d1e120, pl-l3d33c3-d1e133. -/
theorem the_absence_of_the_occasions_for_four_earthly_exercises_does_not_by_itself_remove_every_virtue {Virtue : Type}
    (justice prudence fortitude temperance : Virtue)
    (earthlyAct earthlyOccasion presentInGlory : Virtue → Prop)
    (conditions : ∀ v, earthlyAct v → earthlyOccasion v)
    (noEarthlyWork : ¬ earthlyOccasion justice ∧ ¬ earthlyOccasion prudence ∧ ¬ earthlyOccasion fortitude ∧ ¬ earthlyOccasion temperance)
    (immortality : presentInGlory justice) :
    (¬ earthlyAct justice ∧ ¬ earthlyAct prudence ∧ ¬ earthlyAct fortitude ∧ ¬ earthlyAct temperance) ∧ ¬ (∀ v, ¬ earthlyAct v → ¬ presentInGlory v) := by
  have ends := fun v (absent : ¬ earthlyOccasion v) (work : earthlyAct v) => absent (conditions v work)
  have just := ends justice noEarthlyWork.1
  exact ⟨⟨just, ends prudence noEarthlyWork.2.1, ends fortitude noEarthlyWork.2.2.1, ends temperance noEarthlyWork.2.2.2⟩, fun inference => inference justice just immortality⟩

/-- III.33. Augustine identifies the best nature contemplated with the creator and takes subjection to its governance as the enduring exercise of justice. SCTA pl-l3d33c3-d1e124. -/
theorem the_creator_whom_the_blessed_contemplate_is_the_ruler_in_subjection_to_whom_they_are_just {State Nature : Type}
    (glory : State)
    (creator : Nature)
    (contemplates subjectTo : State → Nature → Prop)
    (rules : Nature → Prop)
    (misery givesRelief just : State → Prop)
    (vision : contemplates glory creator)
    (government : rules creator)
    (obedience : ∀ s n, contemplates s n → rules n → subjectTo s n)
    (criterion : ∀ s, subjectTo s creator → just s)
    (blessed : ¬ misery glory)
    (relief : ∀ s, givesRelief s → misery s) :
    (contemplates glory creator ∧ subjectTo glory creator) ∧ just glory ∧ ¬ givesRelief glory := by
  have submitted := obedience glory creator vision government
  have enduring := the_cessation_of_misery_ends_almsgiving_without_ending_justice glory misery givesRelief (fun s => subjectTo s creator) just blessed relief submitted criterion
  exact ⟨⟨vision, submitted⟩, enduring⟩

/-- III.33. Augustine proposes different operations for fortitude and temperance without their former difficulties. His tentative wording for these virtues is stronger in Lombards summary. SCTA pl-l3d33c3-d1e129, pl-l3d33c3-d1e139. -/
theorem steadfast_adherence_and_ordered_delight_can_belong_to_glory_without_suffering_or_disordered_desire {State : Type}
    (glory : State)
    (adheres enjoysNoHarmfulDefect fortitude temperance suffers disorderedDesire : State → Prop)
    (steadfast : adheres glory)
    (delight : enjoysNoHarmfulDefect glory)
    (strength : ∀ s, adheres s → fortitude s)
    (moderation : ∀ s, enjoysNoHarmfulDefect s → temperance s)
    (blessed : ¬ suffers glory ∧ ¬ disorderedDesire glory) :
    (fortitude glory ∧ temperance glory) ∧ ¬ (∀ s, fortitude s → suffers s) ∧ ¬ (∀ s, temperance s → disorderedDesire s) := by
  have firm := strength glory steadfast
  have temperate := moderation glory delight
  exact ⟨⟨firm, temperate⟩, (fun law => blessed.1 (law glory firm)), fun law => blessed.2 (law glory temperate)⟩

/-- III.33. Bede interprets the four pillars of Exodus 26.32 as heavenly powers adorned with four virtues. His explanation names the works of the earthly and heavenly states expressly. SCTA pl-l3d33c3-d1e145. -/
theorem a_choice_between_fortitude_and_its_present_exercise_misreads_the_four_pillars_of_the_veil {State : Type}
    (heaven : State)
    (ranksGoods prudent danger adheres strong : State → Prop)
    (heavenlyOrder : ranksGoods heaven)
    (ordering : ∀ s, ranksGoods s → prudent s)
    (security : ¬ danger heaven)
    (adherence : adheres heaven)
    (fortitude : ∀ s, adheres s → strong s) :
    (prudent heaven ∧ strong heaven) ∧ ¬ (∀ s, prudent s → danger s) ∧ ¬ (∀ s, strong s → danger s) := by
  have heavenlyPrudence := prudence_can_order_goods_even_where_practical_danger_has_ceased heaven ranksGoods prudent danger heavenlyOrder ordering security
  have firm := fortitude heaven adherence
  exact ⟨⟨heavenlyPrudence.1, firm⟩, heavenlyPrudence.2, fun law => security (law heaven firm)⟩

/-- III.33. Lombard attributes the exercises of the homeland and some exercises of the way to the virtues of the one Christ. SCTA pl-l3d33c2-d1e115. -/
theorem a_virtue_can_have_some_exercises_of_the_way_and_all_its_exercises_of_glory_in_one_christ {Person Act : Type}
    (christ : Person)
    (earthly : Act)
    (ofGlory ofWay : Act → Prop)
    (exercises : Person → Act → Prop)
    (perfect : ∀ a, ofGlory a → exercises christ a)
    (way : ofWay earthly)
    (temporal : exercises christ earthly)
    (difference : ¬ ofGlory earthly) :
    (∀ a, ofGlory a → exercises christ a) ∧ (∃ a, ofWay a ∧ exercises christ a) ∧ ¬ (∀ a, exercises christ a → ofGlory a) := by
  exact ⟨perfect, ⟨earthly, way, temporal⟩, fun exclusive => difference (exclusive earthly temporal)⟩

/-- III.33. The comparative reading pairs the usual Vulgate virtutem with the veritatem printed in Brady and Magister. Both versions of the gloss identify the fourth item as fortitude in this verse. Brady II, p. 188, and Quaracchi II, p. 697, apparatus a. -/
theorem the_truth_and_virtue_readings_of_wisdom_guide_the_reader_to_the_same_fourth_cardinal_virtue {Name Virtue : Type}
    (sobriety prudence justice virtue truth : Name)
    (temperance prudential just strength : Virtue)
    (signifies : Name → Virtue)
    (firstList secondList : Name → Prop)
    (firstWitness : firstList sobriety ∧ firstList prudence ∧ firstList justice ∧ firstList virtue)
    (secondWitness : secondList sobriety ∧ secondList prudence ∧ secondList justice ∧ secondList truth)
    (first : signifies sobriety = temperance)
    (second : signifies prudence = prudential)
    (third : signifies justice = just)
    (usual : signifies virtue = strength)
    (alternate : signifies truth = strength)
    (distinctWords : virtue ≠ truth) :
    (∀ x, x = temperance ∨ x = prudential ∨ x = just ∨ x = strength → (∃ n, firstList n ∧ signifies n = x) ∧ (∃ n, secondList n ∧ signifies n = x)) ∧ (virtue ≠ truth ∧ signifies virtue = signifies truth) := by
  have one := the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names sobriety prudence justice virtue temperance prudential just strength signifies firstList firstWitness first second third usual
  have two := the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names sobriety prudence justice truth temperance prudential just strength signifies secondList secondWitness first second third alternate
  refine ⟨?_, distinctWords, usual.trans alternate.symm⟩
  intro x cardinal
  rcases cardinal with h | h | h | h <;> subst x
  · exact ⟨one.1, two.1⟩
  · exact ⟨one.2.1, two.2.1⟩
  · exact ⟨one.2.2.1, two.2.2.1⟩
  · exact ⟨one.2.2.2, two.2.2.2⟩

/-- III.33. The virtues by which mortals live well have led to the eternal good. Augustine raises the question whether their task on the way implies their cessation, and supplies justice as a counterexample. SCTA pl-l3d33c1-d1e137, pl-l3d33c3-d1e115. -/
theorem justice_that_has_guided_the_mortal_life_can_endure_after_its_work_of_relief_has_ceased {State Virtue : Type}
    (glory : State)
    (justice : Virtue)
    (ledToEnd : Virtue → Prop)
    (presentIn : Virtue → State → Prop)
    (misery givesRelief subjectToGod : State → Prop)
    (guide : ledToEnd justice)
    (blessed : ¬ misery glory)
    (relief : ∀ s, givesRelief s → misery s)
    (order : subjectToGod glory)
    (criterion : ∀ s, subjectToGod s → presentIn justice s) :
    (ledToEnd justice ∧ presentIn justice glory ∧ ¬ givesRelief glory) ∧ ¬ (∀ v, ledToEnd v → ¬ presentIn v glory) := by
  have lasting := the_cessation_of_misery_ends_almsgiving_without_ending_justice glory misery givesRelief subjectToGod (presentIn justice) blessed relief order criterion
  exact ⟨⟨guide, lasting⟩, fun finished => finished justice guide lasting.1⟩

/-- III.34. The opening asks whether these gifts are virtues. The answer from Ambrose asserts that each of the seven is a spiritual virtue. This direction of predication does not give the converse. Aquinas makes the distinction between the generic and the specially enumerated senses explicit. SCTA pl-l3d34c1-d1e115, pl-l3d34c2-d1e142. -/
theorem calling_each_of_the_seven_a_virtue_does_not_identify_the_biblical_list_with_every_perfection_received_from_god {Quality : Type}
    (justice fear : Quality)
    (enumerated infused goodAct gift virtue : Quality → Prop)
    (perfections : ∀ q, enumerated q → goodAct q)
    (received : ∀ q, enumerated q → infused q)
    (genericVirtue : ∀ q, goodAct q → virtue q)
    (genericGift : ∀ q, infused q → gift q)
    (justiceCase : infused justice ∧ goodAct justice ∧ ¬ enumerated justice)
    (fearInList : enumerated fear) :
    (∀ q, enumerated q → gift q ∧ virtue q) ∧ (gift justice ∧ virtue justice ∧ ¬ enumerated justice) ∧ fear ≠ justice ∧ ¬ (∀ q, gift q → virtue q → enumerated q) := by
  have allNamed := fun q (h : enumerated q) => And.intro (genericGift q (received q h)) (genericVirtue q (perfections q h))
  have jGift := genericGift justice justiceCase.1
  have jVirtue := genericVirtue justice justiceCase.2.1
  exact ⟨allNamed,⟨jGift,jVirtue,justiceCase.2.2⟩,fun e => justiceCase.2.2 (e ▸ fearInList),fun reverse => justiceCase.2.2 (reverse justice jGift jVirtue)⟩

/-- III.34. In the Greek and medieval Latin the sixth and seventh designations name piety and fear separately. Hebrew has fear at the end of verse 2 and again at the start of verse 3. The Nova Vulgata gives delight in fear in verse 3. The proof compares direct textual enumeration only. SCTA pl-l3d34c2-d1e124, pl-l3d34c3-d1e115. -/
theorem the_two_witnesses_to_isaiah_agree_about_fear_but_only_the_differentiated_reading_has_a_separate_place_for_piety {Gift : Type}
    (piety fear : Gift)
    (firstFive greekLatin hebrew : Gift → Prop)
    (different : piety ≠ fear)
    (sixthName : ¬ firstFive piety)
    (listSeven : ∀ g, greekLatin g ↔ (firstFive g ∨ g = piety ∨ g = fear))
    (repeatFear : ∀ g, hebrew g ↔ (firstFive g ∨ g = fear)) :
    (greekLatin fear ∧ hebrew fear) ∧ (greekLatin piety ∧ ¬ hebrew piety) ∧ (∀ g, g ≠ piety → (greekLatin g ↔ hebrew g)) ∧ ¬ (∀ g, greekLatin g ↔ hebrew g) := by
  have yes := (listSeven piety).mpr (Or.inr (Or.inl rfl))
  have no : ¬ hebrew piety := fun h => ((repeatFear piety).mp h).elim sixthName different
  have same : ∀ g, g ≠ piety → (greekLatin g ↔ hebrew g) := by
    intro g apart
    rw [listSeven,repeatFear]
    constructor
    · intro h
      exact h.elim Or.inl (fun last => last.elim (fun e => False.elim (apart e)) Or.inr)
    · exact fun h => h.elim Or.inl (fun e => Or.inr (Or.inr e))
  exact ⟨⟨(listSeven fear).mpr (Or.inr (Or.inr rfl)),(repeatFear fear).mpr (Or.inr rfl)⟩,⟨yes,no⟩,same,fun all => no ((all piety).mp yes)⟩

/-- III.34. The Master reads the prophecy as endowing Christ. In his Commentary on Isaiah IV Jerome reports an interpretation identifying both rod and flower with the Lord and offers his own assigning the rod to Mary and the flower to Christ. Both have the Spirit rest on the same flower. SCTA pl-l3d34c3-d1e115. -/
theorem a_change_in_the_referent_of_the_rod_leaves_the_sevenfold_endowment_of_the_flower_unchanged_in_jeromes_two_readings {Person Reading Gift : Type}
    (christ mary : Person)
    (unified marian : Reading)
    (rod flower : Reading → Person)
    (fear : Gift)
    (seven : Gift → Prop)
    (restsOn possessed : Person → Gift → Prop)
    (persons : mary ≠ christ)
    (oneRod : rod unified = christ)
    (otherRod : rod marian = mary)
    (flowers : flower unified = christ ∧ flower marian = christ)
    (prophecy : ∀ r g, seven g → restsOn (flower r) g)
    (reading : ∀ p g, restsOn p g → possessed p g)
    (lastGift : seven fear) :
    (rod unified ≠ rod marian ∧ flower unified = flower marian) ∧ (∀ g, seven g → possessed christ g) ∧ possessed christ fear ∧ ¬ (∀ r, rod r = flower r) := by
  have identifying : ∀ p g, p = flower unified → seven g → restsOn p g := by
    intro p g h listed
    exact h.symm ▸ prophecy unified g listed
  have prior := the_spirit_resting_on_the_shoot_of_jesse_supports_each_gift_in_christ_including_fear christ fear (fun p => p = flower unified) seven restsOn possessed flowers.1.symm identifying reading lastGift
  have rods : rod unified ≠ rod marian := fun e => persons (otherRod.symm.trans (e.symm.trans oneRod))
  exact ⟨⟨rods,flowers.1.trans flowers.2.symm⟩,prior.1,prior.2.1,fun same => persons (otherRod.symm.trans ((same marian).trans flowers.2))⟩

/-- III.34. In Augustine on 1 John IX.4 the bristle draws the thread through and must give way to it. The Master uses this to distinguish a beginning by preparation from something present in incipient wisdom. The location and order are the features of the analogy. SCTA pl-l3d34c5-d1e115, pl-l3d34c7-d1e121. -/
theorem augustines_bristle_can_prepare_the_way_for_the_thread_without_remaining_while_the_thread_occupies_its_place {Stage Fear : Type}
    (earlier later : Stage)
    (bristle thread : Stage → Prop)
    (servile initial : Fear)
    (beginning coexists prepares belongs : Fear → Prop)
    (entry : bristle earlier)
    (sewing : thread later)
    (givesWay : ∀ t, thread t → ¬ bristle t)
    (first : prepares servile)
    (second : belongs initial)
    (preparation : ∀ f, prepares f → beginning f)
    (inception : ∀ f, belongs f → beginning f ∧ coexists f)
    (departure : ¬ coexists servile) :
    (bristle earlier ∧ thread later ∧ ¬ bristle later ∧ earlier ≠ later) ∧ (beginning servile ∧ beginning initial) ∧ (servile ≠ initial ∧ ¬ (∀ f, beginning f → coexists f)) := by
  have gone := givesWay later sewing
  have distinct : earlier ≠ later := fun h => gone (h ▸ entry)
  have kinds := servile_and_initial_fear_can_both_be_beginnings_without_coexisting_with_wisdom_in_the_same_way servile initial beginning coexists prepares belongs first second preparation inception departure
  exact ⟨⟨entry,sewing,gone,distinct⟩,kinds.1,kinds.2,fun all => departure (all servile kinds.1.1)⟩

/-- III.34. Augustine on 1 John IX.6 compares two married women who give an identical first answer but fear their husbands for opposite reasons. IX.8 returns to the two biblical witnesses. The object feared and the welcome given to the husband distinguish the cases. SCTA pl-l3d34c6-d1e115, pl-l3d34c6-d1e133. -/
theorem the_two_wives_can_both_profess_fear_of_their_husbands_while_wishing_opposite_things_about_their_presence {Person Fear : Type}
    (unfaithful faithful : Person)
    (penal chaste : Fear)
    (admitsFear fearsArrival fearsDeparture welcomes : Person → Prop)
    (persists : Person → Fear → Prop)
    (concernsPenalty seeksCommunion : Fear → Prop)
    (answers : admitsFear unfaithful ∧ admitsFear faithful)
    (first : fearsArrival unfaithful)
    (second : fearsDeparture faithful)
    (burden : ∀ p, fearsArrival p → ¬ welcomes p)
    (presence : ∀ p, fearsDeparture p → welcomes p)
    (punishment : concernsPenalty penal)
    (communion : seeksCommunion chaste)
    (expelled : ¬ persists faithful penal)
    (preserved : persists faithful chaste) :
    (admitsFear unfaithful ∧ admitsFear faithful ∧ ¬ welcomes unfaithful ∧ welcomes faithful) ∧ (unfaithful ≠ faithful ∧ penal ≠ chaste) ∧ ¬ (∀ x y, admitsFear x → admitsFear y → (welcomes x ↔ welcomes y)) := by
  have weighed := burden unfaithful first
  have desired := presence faithful second
  have different : unfaithful ≠ faithful := fun h => weighed (h.symm ▸ desired)
  have scripture := the_fear_of_punishment_excluded_by_perfect_charity_and_the_chaste_fear_praised_by_the_psalm_have_different_objects faithful penal chaste persists concernsPenalty seeksCommunion punishment communion expelled preserved
  exact ⟨⟨answers.1,answers.2,weighed,desired⟩,⟨different,scripture.2.2⟩,fun all => weighed ((all unfaithful faithful answers.1 answers.2).mpr desired)⟩

/-- III.34. The Master draws his own inference from the two uses of faith and the distinction between doing something good and doing it well. Even the beginner in charity believes into God and performs the good in the right manner. Therefore the fear remaining in this beginner cannot be merely servile. SCTA pl-l3d34c4-d1e149, pl-l3d34c6-d1e149. -/
theorem the_masters_test_of_believing_into_god_and_doing_good_well_excludes_merely_servile_fear_even_from_inchoate_charity {Person : Type}
    (beginner servant : Person)
    (hasCharity purelyServile assents trusts doesGood doesWell : Person → Prop)
    (love : hasCharity beginner)
    (motive : purelyServile servant)
    (outward : assents servant ∧ doesGood servant)
    (charity : ∀ p, hasCharity p → trusts p ∧ doesWell p)
    (servility : ∀ p, purelyServile p → ¬ trusts p ∧ ¬ doesWell p) :
    (trusts beginner ∧ doesWell beginner ∧ ¬ purelyServile beginner) ∧ (assents servant ∧ doesGood servant ∧ ¬ trusts servant ∧ ¬ doesWell servant) ∧ ¬ (∀ p, assents p → doesGood p → hasCharity p) := by
  have sincere := charity beginner love
  have lacking := servility servant motive
  have noPure : ¬ purelyServile beginner := fun h => (servility beginner h).1 sincere.1
  exact ⟨⟨sincere.1,sincere.2,noPure⟩,⟨outward.1,outward.2,lacking⟩,fun all => lacking.1 (charity servant (all servant outward.1 outward.2)).1⟩

/-- III.34. Lombard specifies the respect in which initial fear diminishes as love grows: its penal dread and torment of conscience. Its incipient concern about offending the beloved is a separate feature. He maintains reverence in the final state in c.8. SCTA pl-l3d34c6-d1e149, pl-l3d34c7-d1e128. -/
theorem the_initial_fear_of_punishment_can_decrease_as_charity_grows_without_a_corresponding_loss_of_reverence {Stage : Type}
    (early later : Stage)
    (dread : Stage → Nat)
    (lovesJustice fearsOffence reveres : Stage → Prop)
    (beginner : lovesJustice early ∧ fearsOffence early)
    (penalty : 0 < dread early)
    (declines : dread later < dread early)
    (love : ∀ t, lovesJustice t → reveres t)
    (persists : reveres early → reveres later) :
    (lovesJustice early ∧ fearsOffence early ∧ 0 < dread early) ∧ (dread later < dread early ∧ reveres early ∧ reveres later) ∧ ¬ (∀ x y, dread y < dread x → ¬ reveres y) := by
  have respect := love early beginner.1
  have laterRespect := persists respect
  exact ⟨⟨beginner.1,beginner.2,penalty⟩,⟨declines,respect,laterRespect⟩,fun correlate => correlate early later declines laterRespect⟩

/-- III.34. Lombard makes fault committed for the sake of escaping bodily danger or temporal loss the distinguishing condition of the condemned worldly fear. His later treatment of natural shrinking in Christ provides the contrasting case. SCTA pl-l3d34c4-d1e118. -/
theorem the_culpable_fear_of_bodily_loss_in_the_fourfold_division_depends_on_the_fault_committed_to_avoid_it {Person : Type}
    (offender christ : Person)
    (fearsLoss abandonsRight worldly fearsCondemnation servile : Person → Prop)
    (peril : fearsLoss offender ∧ fearsLoss christ)
    (choice : abandonsRight offender)
    (innocence : ¬ abandonsRight christ)
    (world : ∀ p, worldly p ↔ fearsLoss p ∧ abandonsRight p)
    (noSentence : ¬ fearsCondemnation christ)
    (servileRule : ∀ p, servile p → fearsCondemnation p) :
    (worldly offender ∧ ¬ worldly christ) ∧ (fearsLoss christ ∧ ¬ (∀ p, fearsLoss p → servile p)) ∧ ¬ (∀ p, fearsLoss p → worldly p) := by
  have fault := (world offender).2 ⟨peril.1,choice⟩
  have blameless : ¬ worldly christ := fun h => innocence ((world christ).1 h).2
  have natural := natural_aversion_to_death_in_christ_need_not_be_servile_fear christ fearsLoss fearsCondemnation servile peril.2 noSentence servileRule
  exact ⟨⟨fault,blameless⟩,natural,fun all => blameless (all christ peril.2)⟩

/-- III.34. Under the purely punitive motive the agent refrains from sin and can become accustomed to outward justice. The transition to initial fear adds love for what had formerly seemed hard. An instrument of that transition need not itself suffice for the later love. SCTA pl-l3d34c4-d1e127, pl-l3d34c4-d1e134. -/
theorem habitual_restraint_can_prepare_for_love_of_justice_before_the_good_previously_felt_as_hard_is_itself_loved {Stage : Type}
    (early later : Stage)
    (dreads refrains repeats practices accustomed lovesJustice : Stage → Prop)
    (penalty : dreads early)
    (restraint : ∀ t, dreads t → refrains t)
    (repetition : repeats early)
    (practice : ∀ t, refrains t → repeats t → practices t)
    (training : ∀ t, practices t → accustomed t)
    (burdensome : ¬ lovesJustice early)
    (begins : lovesJustice later) :
    (refrains early ∧ practices early ∧ accustomed early ∧ ¬ lovesJustice early) ∧ (lovesJustice later ∧ early ≠ later) ∧ ¬ (∀ t, accustomed t → lovesJustice t) := by
  have abstains := restraint early penalty
  have trained := practice early abstains repetition
  have disposition := training early trained
  have shift : early ≠ later := fun h => burdensome (h.symm ▸ begins)
  exact ⟨⟨abstains,trained,disposition,burdensome⟩,⟨begins,shift⟩,fun enough => burdensome (enough early disposition)⟩

/-- III.34. Friendly fear attends to lateness, departure, offense and deprivation of a loved good. Augustine’s faithful wife illustrates the distinct object and motive. Her fear is compatible with desiring the husband’s arrival. SCTA pl-l3d34c4-d1e137, pl-l3d34c6-d1e115. -/
theorem desiring_the_beloveds_presence_explains_fear_of_departure_without_making_punishment_its_motive {Person : Type}
    (faithful : Person)
    (lovesBeloved seeksPresence fearsDeparture fearsSentence : Person → Prop)
    (love : lovesBeloved faithful)
    (welcoming : ∀ p, lovesBeloved p → seeksPresence p)
    (loss : ∀ p, lovesBeloved p → fearsDeparture p)
    (uncondemned : ¬ fearsSentence faithful) :
    (seeksPresence faithful ∧ fearsDeparture faithful ∧ ¬ fearsSentence faithful) ∧ ¬ (∀ p, fearsDeparture p → fearsSentence p) ∧ ¬ (∀ p, seeksPresence p → ¬ fearsDeparture p) := by
  have sought := welcoming faithful love
  have fear := loss faithful love
  exact ⟨⟨sought,fear,uncondemned⟩,fun identify => uncondemned (identify faithful fear),fun exclude => exclude faithful sought fear⟩

end Lombard
