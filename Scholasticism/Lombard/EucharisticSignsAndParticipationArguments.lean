import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments
namespace Lombard

/-- IV.8.3–5. The order of the institution meal does not impose later reception after other food. SCTA pl-l4d8c3-d1e118, pl-l4d8c3-d1e121, pl-l4d8c5-d1e112, pl-l4d8c5-d1e115, pl-l4d8c5-d1e118, pl-l4d8c5-d1e124. -/
theorem an_initial_supper_after_food_is_compatible_with_an_apostolic_rule_of_fasting {Celebration : Type}
    (institution later : Celebration)
    (afterFood appropriatelyFasting : Celebration → Prop)
    (supper : afterFood institution)
    (apostolicOrder : appropriatelyFasting later)
    (distinction : ∀ c, appropriatelyFasting c → ¬ afterFood c) :
    afterFood institution ∧ ¬ (∀ c, afterFood c) := by
  exact ⟨supper, fun all => distinction later apostolicOrder (all later)⟩

/-- IV.8.6–7. The body is contained and signified, the ecclesial unity signified but uncontained. SCTA pl-l4d8c6-d1e115, pl-l4d8c6-d1e118, pl-l4d8c7-d1e112, pl-l4d8c7-d1e118, pl-l4d8c7-d1e127, pl-l4d8c7-d1e133. -/
theorem the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment {Reality : Type}
    (body unity : Reality)
    (signifies contains : Reality → Prop)
    (bodySign : signifies body)
    (bodyPresent : contains body)
    (churchSign : signifies unity)
    (churchNotContained : ¬ contains unity) :
    (signifies body ∧ contains body) ∧ (signifies unity ∧ ¬ contains unity) ∧ body ≠ unity := by
  refine ⟨⟨bodySign, bodyPresent⟩, ⟨churchSign, churchNotContained⟩, ?_⟩
  intro same
  exact churchNotContained (same ▸ bodyPresent)

/-- IV.8.7. The personal body occupies both sides of the signifying relation. SCTA pl-l4d8c7-d1e127, pl-l4d8c7-d1e133, pl-l4d8c7-d1e140, pl-l4d8c7-d1e146, pl-l4d8c7-d1e158. -/
theorem the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity {Reality : Type}
    (species body unity : Reality)
    (pointsTo : Reality → Reality → Prop)
    (visible : pointsTo species body)
    (ecclesial : pointsTo body unity) :
    ∃ r, pointsTo species r ∧ pointsTo r unity := by
  exact ⟨body, visible, ecclesial⟩

/-- IV.9.1–2. The transition from the two realities of IV.8.7 to two modes of participation. SCTA pl-l4d9c1-d1e115, pl-l4d9c1-d1e121, pl-l4d9c1-d1e133, pl-l4d9c1-d1e146, pl-l4d9c1-d1e152, pl-l4d9c1-d1e158, pl-l4d9c2-d1e115, pl-l4d9c2-d1e118, pl-l4d9c2-d1e125, pl-l4d9c2-d1e146, pl-l4d9c2-d1e155. -/
theorem an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union {Reality : Type}
    (body unity : Reality)
    (signifies contains receives : Reality → Prop)
    (bodilySign : signifies body)
    (presence : contains body)
    (ecclesialSign : signifies unity)
    (uncontained : ¬ contains unity)
    (underSpecies : ∀ x, contains x → receives x)
    (discord : ¬ receives unity) :
    (receives body ∧ body ≠ unity) ∧ ¬ (∀ x, signifies x → receives x) := by
  have distinction := the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment body unity signifies contains bodilySign presence ecclesialSign uncontained
  exact ⟨⟨underSpecies body distinction.1.2, distinction.2.2⟩, fun all => discord (all unity distinction.2.1.1)⟩

/-- IV.9.2. The bad result for the recipient does not convert the sacramental good into an evil object. SCTA pl-l4d9c2-d1e134, pl-l4d9c2-d1e146. -/
theorem receiving_a_good_thing_to_ones_harm_does_not_make_the_received_thing_evil {Object : Type}
    (sacred : Object)
    (good harmfulReception : Object → Prop)
    (holiness : good sacred)
    (indignity : harmfulReception sacred) :
    ∃ x, harmfulReception x ∧ good x := by
  exact ⟨sacred, indignity, holiness⟩

/-- IV.9.3. The two distinct modes allow eating in one sense without eating in the other, in either direction. SCTA pl-l4d9c3-d1e115, pl-l4d9c3-d1e118, pl-l4d9c3-d1e131, pl-l4d9c3-d1e137, pl-l4d9c3-d1e149. -/
theorem the_two_senses_of_eating_allow_the_apparent_contradiction_in_both_directions {Person : Type}
    (member unworthy : Person)
    (sacramental spiritual : Person → Prop)
    (joined : spiritual member)
    (absent : ¬ sacramental member)
    (external : sacramental unworthy)
    (discord : ¬ spiritual unworthy) :
    ¬ (∀ p, spiritual p → sacramental p) ∧ ¬ (∀ p, sacramental p → spiritual p) := by
  exact ⟨fun first => absent (first member joined), fun second => discord (second unworthy external)⟩

/-- IV.8. The sequence in Exodus as a figure. SCTA pl-l4d8c2-d1e115, pl-l4d8c2-d1e121. -/
theorem the_order_of_sea_and_manna_supports_the_order_of_regeneration_and_eucharistic_food {Stage : Type}
    (crossing manna baptism food : Stage)
    (prefigures : Stage → Stage)
    (before : Stage → Stage → Prop)
    (exodus : before crossing manna)
    (interpreted : ∀ a b, before a b → before (prefigures a) (prefigures b))
    (sea : prefigures crossing = baptism)
    (bread : prefigures manna = food) :
    before baptism food := by
  rw [← sea, ← bread]
  exact interpreted crossing manna exodus

/-- IV.8. Words of institution and associated prayers. SCTA pl-l4d8c4-d1e115, pl-l4d8c4-d1e118, pl-l4d8c4-d1e130. -/
theorem a_prayer_in_the_liturgy_need_not_be_an_instituting_word_of_consecration {Utterance : Type}
    (institution intercession : Utterance)
    (partOfRite consecratory : Utterance → Prop)
    (form : consecratory institution)
    (prayer : partOfRite intercession)
    (office : ¬ consecratory intercession) :
    institution ≠ intercession ∧ ¬ (∀ u, partOfRite u → consecratory u) := by
  exact ⟨fun h => office (h ▸ form), fun general => office (general intercession prayer)⟩

/-- IV.8. Ambrose infers priority from Melchizedek’s offering of bread and wine. SCTA pl-l4d8c2-d1e128, pl-l4d8c2-d1e131. -/
theorem the_earlier_figure_of_bread_and_wine_establishes_priority_in_figure {Rite : Type}
    (offering mosaic : Rite)
    (date : Rite → Nat)
    (foreshadowsEucharist belongsToMosaicOrder : Rite → Prop)
    (figure : foreshadowsEucharist offering)
    (law : belongsToMosaicOrder mosaic)
    (earlier : date offering < date mosaic) :
    (∃ r s, foreshadowsEucharist r ∧ belongsToMosaicOrder s ∧ date r < date s) ∧ offering ≠ mosaic := by
  refine ⟨⟨offering, mosaic, figure, law, earlier⟩, ?_⟩
  intro same
  exact (Nat.lt_irrefl _) (same ▸ earlier)

/-- IV.8. Lombard motivates the Eucharistic name by distinguishing an increase of grace from reception of its source. SCTA pl-l4d8c1-d1e115. -/
theorem receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account {Gift : Type}
    (increase christ : Gift)
    (received aGraceEffect sourceOfGrace : Gift → Prop)
    (increaseReceived : received increase)
    (increaseIsGrace : aGraceEffect increase)
    (communicant : received christ)
    (source : sourceOfGrace christ)
    (distinction : ∀ x, sourceOfGrace x → ¬ aGraceEffect x) :
    increase ≠ christ ∧ (∃ x, received x ∧ aGraceEffect x) ∧ ¬ (∀ x, received x → aGraceEffect x) := by
  have principal := distinction christ source
  exact ⟨fun e => principal (e ▸ increaseIsGrace), ⟨increase, increaseReceived, increaseIsGrace⟩, fun only => principal (only christ communicant)⟩

/-- IV.8. Blood and water from the side of Christ identify two sacramental references through the blood of the paschal lamb and the water of the sea. The episode gives two different deliverances in Israel’s history. SCTA pl-l4d8c2-d1e124. -/
theorem the_lamb_and_sea_point_to_distinct_gifts_through_the_blood_and_water_from_christs_side {Figure Sign Gift Danger : Type}
    (lamb sea : Figure)
    (blood water : Sign)
    (redemption ablution : Gift)
    (destroyer pursuers : Danger)
    (pointsTo : Figure → Sign)
    (signifies : Sign → Gift)
    (deliveredFrom : Figure → Danger)
    (figures : pointsTo lamb = blood ∧ pointsTo sea = water)
    (gifts : signifies blood = redemption ∧ signifies water = ablution)
    (different : redemption ≠ ablution)
    (exodus : deliveredFrom lamb = destroyer ∧ deliveredFrom sea = pursuers)
    (dangers : destroyer ≠ pursuers) :
    (signifies (pointsTo lamb) = redemption ∧ signifies (pointsTo sea) = ablution) ∧ blood ≠ water ∧ lamb ≠ sea ∧ deliveredFrom lamb ≠ deliveredFrom sea := by
  have first := (congrArg signifies figures.1).trans gifts.1
  have second := (congrArg signifies figures.2).trans gifts.2
  have separate := (redemption_and_cleansing_distinguish_the_two_signs_from_christs_side blood water redemption ablution signifies gifts different).2
  exact ⟨⟨first, second⟩, separate, fun same => separate (figures.1.symm.trans ((congrArg pointsTo same).trans figures.2)), fun same => dangers (exodus.1.symm.trans (same.trans exodus.2))⟩

/-- IV.9. Fulgentius XII.26 concludes in his own voice, having cited Augustine in §25. He adds baptism explicitly to incorporation. Lombard’s abridgment premises membership and death in unity before the first meal. SCTA pl-l4d9c1-d1e152. -/
theorem the_member_who_dies_before_eating_can_receive_the_benefit_of_the_unity_signified_by_the_eucharist {Person : Type}
    (departing : Person)
    (baptized incorporated diesInUnity receivesOrally participates sharesBenefit : Person → Prop)
    (washing : baptized departing)
    (membership : ∀ p, baptized p → incorporated p)
    (abides : diesInUnity departing)
    (beforeMeal : ¬ receivesOrally departing)
    (fellowship : ∀ p, incorporated p → diesInUnity p → participates p)
    (signified : ∀ p, participates p → sharesBenefit p) :
    (incorporated departing ∧ participates departing ∧ sharesBenefit departing ∧ ¬ receivesOrally departing) ∧ ¬ (∀ p, sharesBenefit p → receivesOrally p) := by
  have member := membership departing washing
  have participation := fellowship departing member abides
  have fruit := signified departing participation
  exact ⟨⟨member,participation,fruit,beforeMeal⟩,fun rule => beforeMeal (rule departing fruit)⟩

/-- IV.9. The end of the same SCTA paragraph turns to Augustine’s Sermon 229.1. The preceding quotation in Fulgentius XII.25 uses 1 Corinthians 10:17 to explain the commitment made in saying Amen. Augustine 229.2 sees an adverse testimony when division is chosen in reception. SCTA pl-l4d9c1-d1e152, pl-l4d9c1-d1e158. -/
theorem the_confession_at_the_table_names_an_ecclesial_unity_that_the_discordant_recipient_can_contradict {Reality Person : Type}
    (species body unity : Reality)
    (person : Person)
    (pointsTo : Reality → Reality → Prop)
    (communicates assentsToUnity seeksDivision maintainsUnity : Person → Prop)
    (visible : pointsTo species body)
    (ecclesial : pointsTo body unity)
    (receives : communicates person)
    (confession : ∀ p, communicates p → assentsToUnity p)
    (disorder : seeksDivision person)
    (incompatible : ∀ p, seeksDivision p → ¬ maintainsUnity p) :
    (∃ r, pointsTo species r ∧ pointsTo r unity) ∧ (assentsToUnity person ∧ ¬ maintainsUnity person) ∧ ¬ (∀ p, assentsToUnity p → maintainsUnity p) := by
  have meaning := the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity species body unity pointsTo visible ecclesial
  have profession := confession person receives
  have discord := incompatible person disorder
  exact ⟨meaning,⟨profession,discord⟩,fun rule => discord (rule person profession)⟩

/-- IV.9. A person dying in unity before the meal and the discordant daily communicant are independent witnesses. The Master’s third chapter explicitly resolves the seemingly contradictory uses of eating in these two directions. SCTA pl-l4d9c1-d1e152, pl-l4d9c1-d1e158, pl-l4d9c3-d1e118. -/
theorem death_before_the_meal_and_discord_at_the_meal_supply_opposite_witnesses_about_the_two_modes_of_participation {Person : Type}
    (departing daily : Person)
    (baptized incorporated diesInUnity receivesOrally participates sharesBenefit discordant : Person → Prop)
    (washing : baptized departing)
    (membership : ∀ p, baptized p → incorporated p)
    (abides : diesInUnity departing)
    (beforeMeal : ¬ receivesOrally departing)
    (fellowship : ∀ p, incorporated p → diesInUnity p → participates p)
    (signified : ∀ p, participates p → sharesBenefit p)
    (dailyMeal : receivesOrally daily)
    (division : discordant daily)
    (exclusion : ∀ p, discordant p → ¬ participates p) :
    (departing ≠ daily ∧ sharesBenefit departing) ∧ ¬ (∀ p, participates p → receivesOrally p) ∧ ¬ (∀ p, receivesOrally p → participates p) := by
  have death := the_member_who_dies_before_eating_can_receive_the_benefit_of_the_unity_signified_by_the_eucharist departing baptized incorporated diesInUnity receivesOrally participates sharesBenefit washing membership abides beforeMeal fellowship signified
  have negative := exclusion daily division
  have neither := the_two_senses_of_eating_allow_the_apparent_contradiction_in_both_directions departing daily receivesOrally participates death.1.2.1 beforeMeal dailyMeal negative
  exact ⟨⟨fun eq => beforeMeal (eq.symm ▸ dailyMeal),death.1.2.2.1⟩,neither⟩

/-- IV.8. The appearances retain the names of the former bread and wine. Lanfranc’s answer to the argument from relative terms and the canonical wording distinguish naming from substantial persistence. SCTA pl-l4d8c6-d1e118. -/
theorem the_names_of_bread_and_wine_can_remain_with_the_appearances_after_the_named_substances_have_ceased_to_remain {Appearance Substance : Type}
    (loaf cup : Appearance)
    (bread wine : Substance)
    (formerlyOf bearsNameOf : Appearance → Substance → Prop)
    (remains : Substance → Prop)
    (former : formerlyOf loaf bread ∧ formerlyOf cup wine)
    (retains : ∀ x s, formerlyOf x s → bearsNameOf x s)
    (conversion : ¬ remains bread ∧ ¬ remains wine) :
    (bearsNameOf loaf bread ∧ ¬ remains bread) ∧ (bearsNameOf cup wine ∧ ¬ remains wine) ∧ ¬ (∀ x s, bearsNameOf x s → remains s) := by
  have first := retains loaf bread former.1
  have second := retains cup wine former.2
  exact ⟨⟨first,conversion.1⟩,⟨second,conversion.2⟩,fun rule => conversion.1 (rule loaf bread first)⟩

/-- IV.8. Augustine distinguishes the appearance presented to the senses from the further thing it brings before the mind. Lombard applies the distinction to a sacred sign in the Eucharist. SCTA pl-l4d8c6-d1e118. -/
theorem an_appearance_can_remind_the_beholder_of_a_sacred_reality_without_the_sensible_appearance_being_that_reality {Thing : Type}
    (appearance body : Thing)
    (seen considered sacred : Thing → Prop)
    (signifies : Thing → Thing → Prop)
    (sensible : seen appearance)
    (further : ¬ seen body)
    (meaning : signifies appearance body)
    (thinking : ∀ s r, seen s → signifies s r → considered r)
    (holy : sacred body) :
    (seen appearance ∧ considered body ∧ sacred body) ∧ appearance ≠ body ∧ ¬ (∀ s r, seen s → signifies s r → seen r) := by
  have directed := thinking appearance body sensible meaning
  exact ⟨⟨sensible,directed,holy⟩,fun eq => further (eq ▸ sensible),fun rule => further (rule appearance body sensible meaning)⟩

/-- IV.8. Jerome on Ephesians 1:7 first sets John’s spiritual food beside the flesh crucified and the blood shed by the spear. The Master reverses the order and adds the separate premise identifying the signified ecclesial unity. SCTA pl-l4d8c7-d1e118. -/
theorem the_spear_and_the_spiritual_food_in_jeromes_twofold_reading_do_not_alone_supply_the_ecclesial_identification {Reality : Type}
    (crucified unity : Reality)
    (signifies contains : Reality → Prop)
    (spiritualTermInFirst spiritualTermInSecond : Reality)
    (takenOrally : Reality → Prop)
    (bodilySign : signifies crucified)
    (present : contains crucified)
    (ecclesial : signifies unity)
    (uncontained : ¬ contains unity)
    (master : spiritualTermInFirst = unity)
    (food : takenOrally spiritualTermInSecond)
    (community : ¬ takenOrally unity) :
    (signifies crucified ∧ contains crucified ∧ signifies unity ∧ ¬ contains unity) ∧ crucified ≠ unity ∧ spiritualTermInFirst ≠ spiritualTermInSecond := by
  have distinct := the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment crucified unity signifies contains bodilySign present ecclesial uncontained
  exact ⟨⟨distinct.1.1,distinct.1.2,distinct.2.1.1,distinct.2.1.2⟩,distinct.2.2,fun eq => community ((eq.symm.trans master) ▸ food)⟩

/-- IV.9. Lanfranc follows a quotation of Gregory, Dialogues IV.59, with his own distinction of reality and salutary efficacy for an unworthy communicant. The Master includes the latter sentence under Gregory’s name. SCTA pl-l4d9c2-d1e125. -/
theorem failure_of_salutary_effect_in_the_unworthy_recipient_does_not_remove_the_reality_of_the_body_received {Reality : Type}
    (body unity : Reality)
    (signifies contains receives : Reality → Prop)
    (salutaryEffect : Prop)
    (bodilySign : signifies body)
    (presence : contains body)
    (ecclesialSign : signifies unity)
    (uncontained : ¬ contains unity)
    (underSpecies : ∀ x, contains x → receives x)
    (discord : ¬ receives unity)
    (fruit : salutaryEffect → receives unity) :
    (receives body ∧ body ≠ unity ∧ ¬ salutaryEffect) ∧ ¬ (receives body → salutaryEffect) ∧ ¬ (∀ x, signifies x → receives x) := by
  have reality := an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union body unity signifies contains receives bodilySign presence ecclesialSign uncontained underSpecies discord
  have loss : ¬ salutaryEffect := fun f => discord (fruit f)
  exact ⟨⟨reality.1.1,reality.1.2,loss⟩,fun rule => loss (rule reality.1.1),reality.2⟩

/-- IV.9. The Master combines phrases from two Johannine tractates. Augustine gives living bread; the Master’s bread and wine does not change the personal reference of believing in him and eating him. SCTA pl-l4d9c1-d1e133. -/
theorem the_person_named_as_the_one_believed_in_and_eaten_remains_christ_under_both_readings_of_the_bread_clause {Reading Person : Type}
    (homily master : Reading)
    (christ : Person)
    (believedIn eatenInwardly : Reading → Person)
    (mentionsWine : Reading → Prop)
    (first : believedIn homily = christ)
    (second : believedIn master = christ)
    (exegesis : ∀ r, eatenInwardly r = believedIn r)
    (living : ¬ mentionsWine homily)
    (twoSpecies : mentionsWine master) :
    (eatenInwardly homily = christ ∧ eatenInwardly master = christ) ∧ (homily ≠ master ∧ eatenInwardly homily = eatenInwardly master) ∧ ¬ (∀ r s, eatenInwardly r = eatenInwardly s → (mentionsWine r ↔ mentionsWine s)) := by
  have one := (exegesis homily).trans first
  have two := (exegesis master).trans second
  have common := one.trans two.symm
  have different : homily ≠ master := fun h => living (h ▸ twoSpecies)
  exact ⟨⟨one,two⟩,⟨different,common⟩,fun transfer => living ((transfer homily master common).2 twoSpecies)⟩

/-- IV.9. Augustine continues from inner nourishment through faith to the difference between unwilling approach to the altar and believing with the heart. This clarifies the spiritual sense of the clauses Lombard brings together. SCTA pl-l4d9c1-d1e133. -/
theorem unwilling_sacramental_reception_is_possible_in_augustines_example_while_the_interior_eating_described_as_belief_requires_willing {Recipient : Type}
    (reluctant believer : Recipient)
    (comesToAltar receivesSacrament believesInChrist willing eatsInwardly : Recipient → Prop)
    (unwilling : ¬ willing reluctant)
    (external : comesToAltar reluctant ∧ receivesSacrament reluctant)
    (heart : ∀ p, believesInChrist p → willing p)
    (feeding : ∀ p, eatsInwardly p ↔ believesInChrist p)
    (faith : believesInChrist believer) :
    (receivesSacrament reluctant ∧ ¬ eatsInwardly reluctant) ∧ (eatsInwardly believer ∧ willing believer) ∧ ¬ (∀ p, comesToAltar p → eatsInwardly p) := by
  have missing : ¬ eatsInwardly reluctant := fun h => unwilling (heart reluctant ((feeding reluctant).1 h))
  exact ⟨⟨external.2,missing⟩,⟨(feeding believer).2 faith,heart believer faith⟩,fun all => missing (all reluctant external.1)⟩

/-- IV.9. Augustine reads abiding in Christ and Christ abiding in the person as the sense in which a person eats and drinks to life. The one who receives the sacrament outside this unity is a counterexample only to a transfer across those senses. SCTA pl-l4d9c1-d1e146. -/
theorem sacramental_reception_without_abiding_does_not_disprove_the_promise_about_the_person_who_eats_in_the_spiritual_sense {Reality : Type}
    (body unity : Reality)
    (signifies contains receives : Reality → Prop)
    (eatsToLife : Prop)
    (bodySign : signifies body)
    (presence : contains body)
    (unitySign : signifies unity)
    (uncontained : ¬ contains unity)
    (underSpecies : ∀ x, contains x → receives x)
    (discord : ¬ receives unity)
    (abiding : eatsToLife → receives unity) :
    (receives body ∧ ¬ eatsToLife) ∧ ¬ (receives body → eatsToLife) ∧ ¬ (∀ x, signifies x → receives x) := by
  have recipient := an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union body unity signifies contains receives bodySign presence unitySign uncontained underSpecies discord
  have absent : ¬ eatsToLife := fun x => discord (abiding x)
  exact ⟨⟨recipient.1.1,absent⟩,fun transfer => absent (transfer recipient.1.1),recipient.2⟩

/-- IV.8. Paschasius XV.1 differentiates the evangelist’s narration from Christ’s instituting words within the same priestly utterance and differentiates both from other prayers. The command to repeat the rite defeats restriction of those words to the one historical loaf. SCTA pl-l4d8c4-d1e115, pl-l4d8c4-d1e130. -/
theorem the_priests_reporting_the_evangelists_and_speaking_the_instituting_words_distinguishes_two_voices_within_one_rite {Utterance Occasion : Type}
    (narrative institution petition : Utterance)
    (supper later : Occasion)
    (inRite consecratory : Utterance → Prop)
    (uses : Occasion → Utterance → Prop)
    (words : consecratory institution)
    (report : inRite narrative ∧ ¬ consecratory narrative)
    (prayer : inRite petition ∧ ¬ consecratory petition)
    (voice : uses supper institution ∧ uses later institution)
    (repetition : supper ≠ later) :
    (narrative ≠ institution ∧ institution ≠ petition) ∧ ¬ (∀ v, inRite v → consecratory v) ∧ (∃ t, t ≠ supper ∧ uses t institution) ∧ uses supper institution := by
  have distinct := a_prayer_in_the_liturgy_need_not_be_an_instituting_word_of_consecration institution petition inRite consecratory words prayer.1 prayer.2
  exact ⟨⟨(fun same => report.2 (same ▸ words)),distinct.1⟩,distinct.2,⟨later,Ne.symm repetition,voice.2⟩,voice.1⟩

/-- IV.8. Augustine first considers whether supper could mean the sacramental meal itself once the body had been received. The cup after that supper then does not locate ordinary food. He turns to Matthew’s narrative of an already begun meal as evidence that the first disciples were not fasting. SCTA pl-l4d8c5-d1e112, pl-l4d8c5-d1e124. -/
theorem the_cup_after_supper_alone_does_not_fix_the_position_of_other_food_while_matthews_meal_scene_supplies_that_order {Ordering : Type}
    (literal sacramental : Ordering)
    (cupAfterSupper mealBeforeBread : Ordering → Prop)
    (evidence : cupAfterSupper literal ∧ cupAfterSupper sacramental)
    (matthew : mealBeforeBread literal)
    (otherReading : ¬ mealBeforeBread sacramental) :
    (literal ≠ sacramental ∧ cupAfterSupper literal ∧ mealBeforeBread literal) ∧ ¬ (∀ r, cupAfterSupper r → mealBeforeBread r) ∧ ¬ (∀ r, cupAfterSupper r → ¬ mealBeforeBread r) := by
  exact ⟨⟨(fun same => otherReading (same ▸ matthew)),evidence.1,matthew⟩,(fun follows => otherReading (follows sacramental evidence.2)),fun excludes => excludes literal evidence.1 matthew⟩

/-- IV.8. Lombard associates the completed Passover with the termination of the old sacramental signs in the Passion. Giving the memorial last and giving it precedence over food in later receptions have different explanations. Augustine adds Paul’s proposed oral ordering after the letter in 1 Corinthians 11:34. SCTA pl-l4d8c5-d1e115, pl-l4d8c5-d1e118, pl-l4d8c5-d1e124. -/
theorem the_last_action_at_the_institution_and_the_first_food_in_the_later_discipline_serve_different_ends {Celebration : Type}
    (supper ordinary : Celebration)
    (afterFood fasting finalMemorial honorsFirst : Celebration → Prop)
    (meal : afterFood supper)
    (discipline : fasting ordinary)
    (fastRule : ∀ t, fasting t → ¬ afterFood t)
    (farewell : finalMemorial supper)
    (precedence : ∀ t, fasting t → honorsFirst t) :
    (afterFood supper ∧ finalMemorial supper) ∧ (honorsFirst ordinary ∧ ¬ afterFood ordinary) ∧ supper ≠ ordinary ∧ ¬ (∀ t, afterFood t) := by
  have chronology := an_initial_supper_after_food_is_compatible_with_an_apostolic_rule_of_fasting supper ordinary afterFood fasting meal discipline fastRule
  have noMeal := fastRule ordinary discipline
  exact ⟨⟨chronology.1,farewell⟩,⟨precedence ordinary discipline,noMeal⟩,(fun same => noMeal (same ▸ meal)),chronology.2⟩

/-- IV.8. Augustine’s next paragraph gives his considered response to an anniversary practice. He neither requires eating beforehand nor dares prohibit it. He reports morning and evening celebration in some communities. Common ordinary fasting therefore cannot serve as an absolute description of everything permitted on the anniversary. SCTA pl-l4d8c5-d1e124. -/
theorem an_anniversary_permission_can_leave_both_the_general_fasting_custom_and_the_absence_of_a_compulsory_prior_meal_intact {Occasion : Type}
    (ordinary annual : Occasion)
    (premealPermitted premealRequired requiredFast : Occasion → Prop)
    (disciplined : requiredFast ordinary)
    (restriction : ∀ t, requiredFast t → ¬ premealPermitted t)
    (tolerated : premealPermitted annual)
    (noCoercion : ¬ premealRequired annual) :
    (ordinary ≠ annual ∧ ¬ premealPermitted ordinary ∧ premealPermitted annual) ∧ ¬ (∀ t, premealPermitted t → premealRequired t) ∧ ¬ (∀ t, requiredFast t) := by
  have refusal := restriction ordinary disciplined
  exact ⟨⟨(fun same => refusal (same ▸ tolerated)),refusal,tolerated⟩,(fun all => noCoercion (all annual tolerated)),fun all => restriction annual (all annual) tolerated⟩

end Lombard
