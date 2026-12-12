import Scholasticism.Aquinas.RelationalGroundsAndTheDifferentSubjectsOfSuffering

namespace Aquinas.BethlehemNazarethAndTheMeasureOfDaylight

/-- III.35.7, arg. 1. The objection reads Isaiah 2:3 on the word going forth from Jerusalem as a geographical assertion about the birth of the personal Word. This requires both identifying the referent and treating going forth as birth. -/
theorem the_word_going_forth_from_jerusalem_requires_a_further_identification_to_determine_the_place_of_the_words_birth
    {P C : Type}
    (son word : P)
    (jerusalem : C)
    (goesForth bornAt : P → C → Prop)
    (isaiah : goesForth word jerusalem)
    (reference : word = son)
    (meaning : ∀ p c, goesForth p c → bornAt p c) :
    bornAt son jerusalem := reference ▸ meaning _ _ isaiah

/-- III.35.7, ad 1. Aquinas distinguishes David’s birthplace from the city of his royal seat. Bethlehem is therefore available as the sign of Davidic birth, and Jerusalem as the royal and priestly city of the Passion. The designation of the latter does not displace the former. -/
theorem davids_place_of_birth_and_his_royal_city_can_supply_distinct_signs_for_christs_nativity_and_passion
    {C : Type}
    (bethlehem jerusalem : C)
    (davidBirth christsBirth davidSeat christsPassion : C)
    (city : davidBirth = bethlehem)
    (royal : davidSeat = jerusalem)
    (sign : christsBirth = davidBirth)
    (office : christsPassion = davidSeat)
    (different : bethlehem ≠ jerusalem) :
    (christsBirth = bethlehem ∧ christsPassion = jerusalem) ∧ christsBirth ≠ christsPassion := ⟨⟨sign.trans city,office.trans royal⟩,fun eq => different ((sign.trans city).symm.trans (eq.trans (office.trans royal)))⟩

/-- III.35.7, arg. 2. The objection links Matthew 2:23 and Isaiah 11 through the flower and the name Nazareth. Inferring birth there from the name assumes the place supplying a person’s name always is that person’s birthplace. -/
theorem reading_nazarene_as_a_birthplace_requires_a_rule_excluding_formation_or_upbringing_as_the_source_of_the_name
    {P C : Type}
    (christ : P)
    (nazareth : C)
    (namedFrom : P → C → Prop)
    (birthplace : P → C)
    (title : namedFrom christ nazareth)
    (naming : ∀ p c, namedFrom p c → birthplace p = c) :
    birthplace christ = nazareth := naming _ _ title

/-- III.35.7, ad 2. Aquinas reads flourishing in Nazareth of conduct and upbringing, while taking the birth at Bethlehem as a birth away from home. If the towns differ, the name derived from upbringing does not determine birthplace. -/
theorem a_name_from_the_town_of_upbringing_can_fit_the_life_of_someone_born_as_a_traveler_elsewhere
    {C : Type}
    (upbringing birthplace nazareth bethlehem : C)
    (suppliesName : C → Prop)
    (education : upbringing = nazareth)
    (nativity : birthplace = bethlehem)
    (different : nazareth ≠ bethlehem)
    (naming : suppliesName upbringing) :
    suppliesName nazareth ∧ nazareth ≠ birthplace := ⟨education ▸ naming,fun eq => different (eq.trans nativity)⟩

/-- III.35.7, arg. 3. The objector uses John 18 on witnessing to truth and Romans 1 on the Roman faith being reported widely. The inference to being born at Rome imports a rule that the city most effective for dissemination must be the birthplace. -/
theorem privileging_the_city_best_placed_for_publicizing_faith_would_select_rome_only_if_that_advantage_decided_birthplace
    {C : Type}
    (rome : C)
    (widestReach fittingBirthplace : C → Prop)
    (empire : widestReach rome)
    (priority : ∀ c, widestReach c → fittingBirthplace c) :
    fittingBirthplace rome := priority _ empire

/-- III.35.7, ad 3. The cited sermon distinguishes the social status of the birthplace from the later prominence of Rome in the Church. Aquinas’s account opposes interpreting the spread of faith as a benefit inherited through imperial birth. -/
theorem choosing_an_obscure_birthplace_and_a_prominent_later_center_prevents_using_that_center_as_evidence_of_an_imperial_origin
    {C : Type}
    (birthplace laterCenter : C)
    (politicallyProminent : C → Prop)
    (humble : ¬ politicallyProminent birthplace)
    (roman : politicallyProminent laterCenter) :
    birthplace ≠ laterCenter ∧ ¬ (politicallyProminent laterCenter → politicallyProminent birthplace) := ⟨fun eq => humble (eq ▸ roman),fun all => humble (all roman)⟩

/-- III.35.7, s. c.. Micah 5:2 names Bethlehem Ephrathah as the place from which a ruler comes forth. The identification of the promised ruler with Christ transfers this designation in the messianic reading. -/
theorem micahs_ruler_coming_from_bethlehem_supplies_the_place_once_the_promised_ruler_is_identified
    {P C : Type}
    (ruler christ : P)
    (bethlehem : C)
    (comesFrom : P → C → Prop)
    (governsIsrael : P → Prop)
    (micah : comesFrom ruler bethlehem ∧ governsIsrael ruler)
    (promise : ruler = christ) :
    comesFrom christ bethlehem ∧ governsIsrael christ := promise ▸ micah

/-- III.35.8, arg. 1. The objection contrasts the aim of liberation with the census recorded in Luke 2. Its inference assumes that the condition to which others are to be restored must already characterize the circumstances of the deliverer’s birth. -/
theorem liberation_would_exclude_birth_under_an_imperial_census_only_if_the_liberator_must_be_born_in_a_time_already_free
    {T : Type}
    (census : T)
    (alreadyFree fittingForLiberator : T → Prop)
    (servitude : ¬ alreadyFree census)
    (likeness : ∀ t, fittingForLiberator t → alreadyFree t) :
    ¬ fittingForLiberator census := fun apt => servitude (likeness _ apt)

/-- III.35.8, ad 1. The reply appeals to Bede’s contrast of voluntarily entering the census and bringing others to freedom. As with mortality and life, the condition initially assumed and the end intended for others can be different. -/
theorem entering_the_condition_from_which_others_are_to_be_freed_can_be_an_appropriate_starting_point_for_deliverance
    {P S : Type}
    (christ people : P)
    (servitude freedom : S)
    (enters intendsFor : P → S → Prop)
    (census : enters christ servitude)
    (mission : intendsFor people freedom)
    (contrary : servitude ≠ freedom) :
    ∃ a e, enters christ a ∧ intendsFor people e ∧ a ≠ e := ⟨servitude,freedom,census,mission,contrary⟩

/-- III.35.8, arg. 2. The objector infers from Romans 9 on the recipients of the promises that fulfillment requires a ruler from those recipients. The temporal conclusion needs the assumption that a foreign ruler prevents a promise to Israel being fulfilled. -/
theorem israels_receipt_of_the_promises_would_exclude_herods_reign_only_if_the_recipient_and_the_ruling_power_must_coincide
    {T : Type}
    (herod : T)
    (nativeRule suitable : T → Prop)
    (foreign : ¬ nativeRule herod)
    (need : ∀ t, suitable t → nativeRule t) :
    ¬ suitable herod := fun apt => foreign (need _ apt)

/-- III.35.8, ad 2. Aquinas interprets Jacob’s words about Judah’s scepter in Genesis 49 as pointing to the coming one. The situation of foreign rule which the objection took as a disqualifier can itself supply the relevant sign. The allusion to the physician in the Catena comes from the Opus imperfectum on Matthew. -/
theorem the_cessation_of_the_native_scepter_can_supply_a_sign_instead_of_disqualifying_the_time_of_its_fulfillment
    {T : Type}
    (herodsReign : T)
    (foreign nativeScepterEnded sign : T → Prop)
    (rule : foreign herodsReign)
    (cessation : ∀ t, foreign t → nativeScepterEnded t)
    (prophecy : ∀ t, nativeScepterEnded t → sign t) :
    sign herodsReign ∧ ¬ (∀ t, foreign t → ¬ sign t) := by
  have identified := prophecy _ (cessation _ rule)
  exact ⟨identified,fun all => all _ rule identified⟩

/-- III.35.8, arg. 3. The objection takes the image of Christ as light as a reason to prefer a longer day. If maximizing duration alone supplies the criterion then a shorter winter day cannot be maximal. -/
theorem maximizing_the_amount_of_daylight_would_favor_the_long_summer_day_over_the_short_winter_day
    {D : Type}
    (winter summer : D)
    (duration : D → Nat)
    (seasons : duration winter < duration summer) :
    ¬ (∀ d, duration d ≤ duration winter) := fun greatest => Nat.not_le_of_gt seasons (greatest summer)

/-- III.35.8, ad 3. Ambrosiaster’s Questions 53 reads the date by the beginning of an increase in light. A winter day can exceed its predecessor and remain shorter than a summer day. The two orderings separate increase from maximum. Luke 1 supplies the spiritual application. -/
theorem an_increase_in_light_can_occur_at_a_day_that_is_still_shorter_than_a_summer_day
    (prior winter summer : Nat)
    (increasing : prior < winter)
    (summerLonger : winter < summer) :
    (prior < winter ∧ winter < summer) ∧ ¬ (summer ≤ winter) := ⟨⟨increasing,summerLonger⟩,Nat.not_le_of_gt summerLonger⟩

/-- III.35.8, s. c.. Galatians 4:4 assigns the sending to the fullness of time and describes one Son born of a woman and under the law. The interval and the two descriptions belong to one mission. -/
theorem pauls_fullness_of_time_places_the_birth_from_a_woman_and_subjection_to_law_in_the_same_mission
    {T P : Type}
    (fullness : T)
    (son : P)
    (sentAt : P → T → Prop)
    (bornOfWoman underLaw : P → Prop)
    (paul : sentAt son fullness ∧ bornOfWoman son ∧ underLaw son) :
    ∃ p, sentAt p fullness ∧ bornOfWoman p ∧ underLaw p := ⟨son,paul⟩

end Aquinas.BethlehemNazarethAndTheMeasureOfDaylight
