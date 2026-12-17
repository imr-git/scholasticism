import Scholasticism.Aquinas.RaptureAndKnowledge
import Scholasticism.Aquinas.PropheticSightAndKnowledgeFromEffects
import Scholasticism.Aquinas.MosesDavidSamuelAndTheStagesOfRevelationDisputed

namespace Aquinas.TheEndDesiredThePowerOfLoveAndTheThirdHeavenDisputed

/-- II-II.175.1, arg. 1. Augustine’s restless heart in Confessions I.1 concerns the end toward which human beings are made. The objector assumes that every route to that end is natural in its mode as well. Two approaches can have the same end while only one proceeds by ordinary sensory activity. -/
theorem an_inclination_toward_the_divine_end_does_not_supply_the_ordinary_sensory_mode_in_every_approach_to_it
    {E G : Type}
    (endOf : E → G)
    (ordinary sensesActive : E → Prop)
    (ascent customary : E)
    (sameEnd : endOf ascent = endOf customary)
    (ordinaryRoute : ordinary customary)
    (sensoryMode : ∀ e, ordinary e → sensesActive e)
    (withdrawal : ¬ sensesActive ascent) :
    endOf ascent = endOf customary ∧ ordinary customary ∧ ¬ ordinary ascent := ⟨sameEnd,ordinaryRoute,fun h => withdrawal (sensoryMode _ h)⟩

/-- II-II.175.1, arg. 2. Dionysius relates divine justice to the mode and dignity of each creature. Aquinas distinguishes the good fitting a creature made in God’s image from the creature’s unaided power to reach that good. A good exceeding such power calls for the further premise about aid; it need not be an unfitting end. -/
theorem a_good_proportioned_to_the_dignity_of_an_image_bearer_can_exceed_the_bearers_power_to_attain_it
    {G : Type}
    (fitting exceeds unaided : G → Prop)
    (divineGood : G)
    (image : fitting divineGood)
    (disparity : exceeds divineGood)
    (limits : ∀ g, unaided g → ¬ exceeds g) :
    fitting divineGood ∧ ¬ (∀ g, fitting g → unaided g) := ⟨image,fun all => limits _ (all _ image) disparity⟩

/-- II-II.175.1, arg. 3. Damascene denies coercion in what humans are to do. Aquinas distinguishes the source and manner of an action from agreement with the end. The recipient can desire the good toward which he is carried while lacking the natural power to produce this manner of arriving. -/
theorem an_exterior_elevation_can_exceed_our_power_without_a_will_opposed_to_the_end_reached
    {E : Type}
    (raised beyond selfMoved endDesired : E → Prop)
    (ascent : E)
    (gift : raised ascent)
    (excess : beyond ascent)
    (ordinary : ∀ e, selfMoved e → ¬ beyond e)
    (desire : endDesired ascent) :
    (∃ e, raised e ∧ ¬ selfMoved e) ∧ endDesired ascent := ⟨Aquinas.RaptureAndKnowledge.an_external_elevation_can_exceed_the_subjects_natural_mode raised beyond selfMoved ascent gift excess ordinary,desire⟩

/-- II-II.175.1, s. c.. Paul reports a man caught up to the third heaven. Lombard’s commentary on 2 Corinthians 12 glosses rapture as an elevation contrary to nature. Aquinas restricts the implied opposition to the manner. Desire for the end and an externally received elevation can therefore both be affirmed. -/
theorem the_pauline_gloss_uses_elevation_beyond_nature_for_the_mode_of_an_act_whose_end_can_be_desired
    {E : Type}
    (raised beyond selfMoved endDesired : E → Prop)
    (ascent : E)
    (gift : raised ascent)
    (excess : beyond ascent)
    (ordinary : ∀ e, selfMoved e → ¬ beyond e)
    (desire : endDesired ascent) :
    (∃ e, raised e ∧ ¬ selfMoved e) ∧ endDesired ascent := an_exterior_elevation_can_exceed_our_power_without_a_will_opposed_to_the_end_reached raised beyond selfMoved endDesired ascent gift excess ordinary desire

/-- II-II.175.1, ad 1. The reply appeals to Romans 1 for an ordinary movement from the things made to the things unseen. Aquinas assigns withdrawal from the senses to the exceptional act. Holding the end fixed explains how this route differs from the ordinary one. -/
theorem romans_one_and_the_rapture_model_two_different_modes_of_tending_to_god
    {E G : Type}
    (endOf : E → G)
    (ordinary sensesActive : E → Prop)
    (ascent customary : E)
    (sameEnd : endOf ascent = endOf customary)
    (ordinaryRoute : ordinary customary)
    (sensoryMode : ∀ e, ordinary e → sensesActive e)
    (withdrawal : ¬ sensesActive ascent) :
    endOf ascent = endOf customary ∧ ordinary customary ∧ ¬ ordinary ascent := an_inclination_toward_the_divine_end_does_not_supply_the_ordinary_sensory_mode_in_every_approach_to_it endOf ordinary sensesActive ascent customary sameEnd ordinaryRoute sensoryMode withdrawal

/-- II-II.175.1, ad 2. Aquinas connects being made in the image of God with a fitting end and connects divine transcendence with the need for grace. The proof separates these two comparisons and shows why fittingness alone cannot establish unaided reach. -/
theorem supernatural_help_can_answer_a_limit_of_power_where_the_end_remains_fitting_to_human_dignity
    {G : Type}
    (fitting exceeds unaided : G → Prop)
    (divineGood : G)
    (image : fitting divineGood)
    (disparity : exceeds divineGood)
    (limits : ∀ g, unaided g → ¬ exceeds g) :
    fitting divineGood ∧ ¬ (∀ g, fitting g → unaided g) := a_good_proportioned_to_the_dignity_of_an_image_bearer_can_exceed_the_bearers_power_to_attain_it fitting exceeds unaided divineGood image disparity limits

/-- II-II.175.1, ad 3. The answer restricts Damascene’s claim to the actions assigned to human choice. For a good that exceeds that power, being moved from without in a particular respect does not make the end unwelcome. -/
theorem a_preferred_end_can_be_attained_by_a_mode_above_free_choices_power
    {E : Type}
    (raised beyond selfMoved endDesired : E → Prop)
    (ascent : E)
    (gift : raised ascent)
    (excess : beyond ascent)
    (ordinary : ∀ e, selfMoved e → ¬ beyond e)
    (desire : endDesired ascent) :
    (∃ e, raised e ∧ ¬ selfMoved e) ∧ endDesired ascent := an_exterior_elevation_can_exceed_our_power_without_a_will_opposed_to_the_end_reached raised beyond selfMoved endDesired ascent gift excess ordinary desire

/-- II-II.175.2, arg. 1. Dionysius says that divine love produces ecstasy. Aquinas distinguishes the appetite as moving cause or seat of ensuing delight from the act of knowledge in which rapture terminates. The conclusion keeps all three predicates indexed to the same event. -/
theorem love_as_the_cause_of_an_ecstasy_does_not_fix_the_faculty_by_which_its_object_is_known
    {E : Type}
    (movedByLove knows truthDisclosed enjoys : E → Prop)
    (ascent : E)
    (love : movedByLove ascent)
    (contemplation : knows ascent)
    (manifestation : ∀ e, knows e → truthDisclosed e)
    (delight : ∀ e, truthDisclosed e → enjoys e) :
    movedByLove ascent ∧ knows ascent ∧ enjoys ascent := ⟨love,Aquinas.RaptureAndKnowledge.delight_in_what_is_seen_need_not_be_the_power_in_which_rapture_terminates knows enjoys truthDisclosed ascent contemplation manifestation delight⟩

/-- II-II.175.2, arg. 2. Gregory contrasts the prodigal fallen below himself and Peter raised above ordinary attention. A shared predicate of excess does not specify whether intellective or sensitive appetite governs the movement. Aquinas also asks separately whether voluntary resistance is possible. -/
theorem gregorys_prodigal_and_peter_show_that_going_beyond_ones_ordinary_attention_has_more_than_one_direction
    {E : Type}
    (excess followsHigher followsLower : E → Prop)
    (prodigal peter : E)
    (fall : excess prodigal ∧ followsLower prodigal)
    (elevation : excess peter ∧ followsHigher peter)
    (opposition : ∀ e, followsLower e → ¬ followsHigher e) :
    prodigal ≠ peter ∧ ¬ (∀ e, excess e → followsHigher e) := ⟨fun same => opposition _ fall.2 (same ▸ elevation.2),fun all => opposition _ fall.2 (all _ fall.1)⟩

/-- II-II.175.2, arg. 3. The psalm title gloss contrasts recoil from earthly fear and elevation to things above. Fear and love can both account for withdrawal. The faculty in which a cause is found therefore cannot by itself determine the object of the resulting attention. -/
theorem two_distinct_affective_causes_can_explain_a_withdrawal_without_identifying_its_object
    {C E : Type}
    (causes : C → E → Prop)
    (fear love : C)
    (frightened delighted : E)
    (withdraws : E → Prop)
    (distinction : fear ≠ love)
    (first : causes fear frightened)
    (second : causes love delighted)
    (effect : ∀ c e, causes c e → withdraws e) :
    (∃ c d, c ≠ d ∧ causes c frightened ∧ causes d delighted) ∧ withdraws frightened ∧ withdraws delighted := ⟨⟨fear,love,distinction,first,second⟩,effect _ _ first,effect _ _ second⟩

/-- II-II.175.2, s. c.. The gloss on Psalm 115 in the Vulgate echoes Augustine’s Enarration on that psalm, §3. Its instance of elevation by revelation without fear disproves any inference from ecstasy alone to fear. It does not rule out an affective moving cause such as love. -/
theorem augustines_psalm_distinguishes_an_ecstasy_of_revelation_from_alienation_by_fear
    {E : Type}
    (undergoes receives fears : E → Prop)
    (episode : E)
    (inspiration : receives episode)
    (reading : ∀ e, receives e → undergoes e)
    (calm : ¬ fears episode) :
    undergoes episode ∧ ¬ (∀ e, undergoes e → fears e) := ⟨reading _ inspiration,fun h => calm (h _ (reading _ inspiration))⟩

/-- II-II.175.2, ad 1. Aquinas distinguishes ecstasy in the broad sense of going beyond oneself from rapture with its additional external motion. Even if Dionysius uses the stricter term, his point about love can specify its cause. The proof isolates this second reading. -/
theorem dionysiuss_love_can_move_attention_beyond_itself_while_the_intellect_knows_and_delight_follows
    {E : Type}
    (movedByLove knows truthDisclosed enjoys : E → Prop)
    (ascent : E)
    (love : movedByLove ascent)
    (contemplation : knows ascent)
    (manifestation : ∀ e, knows e → truthDisclosed e)
    (delight : ∀ e, truthDisclosed e → enjoys e) :
    movedByLove ascent ∧ knows ascent ∧ enjoys ascent := love_as_the_cause_of_an_ecstasy_does_not_fix_the_faculty_by_which_its_object_is_known movedByLove knows truthDisclosed enjoys ascent love contemplation manifestation delight

/-- II-II.175.2, ad 2. The answer distinguishes reason’s appetite from sensitive appetite, and the possibility of resisting passion from a loss of the use of reason. The proof tests the comparison between the prodigal and Peter at the first of those distinctions. -/
theorem the_prodigals_lower_appetite_does_not_exemplify_the_same_direction_as_attention_to_divine_things
    {E : Type}
    (excess followsHigher followsLower : E → Prop)
    (prodigal peter : E)
    (fall : excess prodigal ∧ followsLower prodigal)
    (elevation : excess peter ∧ followsHigher peter)
    (opposition : ∀ e, followsLower e → ¬ followsHigher e) :
    prodigal ≠ peter ∧ ¬ (∀ e, excess e → followsHigher e) := gregorys_prodigal_and_peter_show_that_going_beyond_ones_ordinary_attention_has_more_than_one_direction excess followsHigher followsLower prodigal peter fall elevation opposition

/-- II-II.175.2, ad 3. The reply connects fear with evil and love with good, and cites Augustine for fear arising from love. What follows immediately for the objection is that the common effect admits more than one affective cause. The proof models that consequence. -/
theorem fear_of_an_evil_and_love_of_a_good_can_each_move_the_mind_out_of_its_usual_attention
    {C E : Type}
    (causes : C → E → Prop)
    (fear love : C)
    (frightened delighted : E)
    (withdraws : E → Prop)
    (distinction : fear ≠ love)
    (first : causes fear frightened)
    (second : causes love delighted)
    (effect : ∀ c e, causes c e → withdraws e) :
    (∃ c d, c ≠ d ∧ causes c frightened ∧ causes d delighted) ∧ withdraws frightened ∧ withdraws delighted := two_distinct_affective_causes_can_explain_a_withdrawal_without_identifying_its_object causes fear love frightened delighted withdraws distinction first second effect

/-- II-II.175.3, arg. 1. Acts 10 describes Peter in ecstasy and 2 Corinthians 12 describes Paul caught up. Aquinas treats the former as a vision in likenesses and the latter, with Augustine, as direct sight. The common description of withdrawal does not establish knowledge of the same object in the same mode. -/
theorem peters_and_pauls_raptures_can_differ_in_object_even_if_both_withdraw_from_the_senses
    {P : Type}
    (rapt seesEssence seesFigure : P → Prop)
    (peter paul : P)
    (petersVision : rapt peter ∧ seesFigure peter ∧ ¬ seesEssence peter)
    (paulsVision : rapt paul ∧ seesEssence paul) :
    peter ≠ paul ∧ ¬ (∀ p q, rapt p → rapt q → (seesEssence p ↔ seesEssence q)) := ⟨fun eq => petersVision.2.2 (eq ▸ paulsVision.2),fun h => petersVision.2.2 ((h _ _ petersVision.1 paulsVision.1).2 paulsVision.2)⟩

/-- II-II.175.3, arg. 2. The return to ordinary life prompts the objection from beatitude. Aquinas answers by distinguishing the act granted to Paul and the permanent light of the blessed. A passing act supplies a counterexample to the claim of permanent enjoyment. Bodily glorification would require the further condition about permanence. -/
theorem withdrawal_of_a_granted_vision_excludes_its_permanent_possession_even_if_the_act_has_the_same_object
    {T : Type}
    (sees : T → Prop)
    (permanent : Prop)
    (ascent returnToLife : T)
    (vision : sees ascent)
    (withdrawal : ¬ sees returnToLife)
    (continuingState : permanent → ∀ t, sees t) :
    (∃ t, sees t) ∧ ¬ permanent := Aquinas.MosesDavidSamuelAndTheStagesOfRevelationDisputed.an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it sees permanent ascent returnToLife vision withdrawal continuingState

/-- II-II.175.3, arg. 3. First Corinthians distinguishes faith and sight. The reply concedes that the act of faith was absent while Paul saw and retains the habit of faith. If the truth seen compels assent while the act of faith is freely assented to under obscurity, the two acts are excluded in that respect. A persisting habit supplies no counterexample. -/
theorem a_retained_disposition_of_faith_does_not_require_its_actual_exercise_during_a_vision_of_the_same_truth
    {E : Type}
    (sees compels beliefAct hasHabit : E → Prop)
    (rapture : E)
    (vision : sees rapture)
    (evident : ∀ e, sees e → compels e)
    (assent : ∀ e, beliefAct e → ¬ compels e)
    (habit : hasHabit rapture) :
    hasHabit rapture ∧ ¬ beliefAct rapture ∧ ¬ (∀ e, hasHabit e → beliefAct e) := by
  have exclusion : ¬ beliefAct rapture := fun h => assent _ h (evident _ vision)
  exact ⟨habit,exclusion,fun general => exclusion (general _ habit)⟩

/-- II-II.175.3, arg. 4. The objector treats the words third heaven and paradise as evidence that Paul saw a bodily likeness. The gloss instead allows the evocation of the contemplative life of angels and saints. Naming a place in this sense and knowing what it signifies do not entail an image of a body. -/
theorem a_preacher_can_name_a_spiritual_state_by_its_place_without_claiming_to_have_seen_a_corporeal_likeness
    {E P : Type}
    (namesPlace contemplates : E → P → Prop)
    (seesBodilyImage : E → Prop)
    (ascent : E)
    (heaven : P)
    (expression : namesPlace ascent heaven)
    (reading : contemplates ascent heaven)
    (intellectual : ¬ seesBodilyImage ascent) :
    (∃ p, namesPlace ascent p ∧ contemplates ascent p) ∧ ¬ (∀ e p, namesPlace e p → seesBodilyImage e) := ⟨⟨heaven,expression,reading⟩,fun all => intellectual (all _ _ expression)⟩

/-- II-II.175.3, s. c.. The counter names Augustine’s letter to Paulina, and the body also cites his literal commentary on Genesis. Aquinas treats the report of ineffable words as a sign of the mode of the blessed and judges that Paul saw the divine essence. The final step therefore needs an interpretive premise beyond the wording of 2 Corinthians. -/
theorem the_identification_of_the_pauline_vision_with_vision_of_the_essence_depends_on_augustines_reading_of_the_ineffable_words
    {E : Type}
    (heard shares sees : E → Prop)
    (paul : E)
    (testimony : heard paul)
    (augustine : ∀ e, heard e → shares e)
    (object : ∀ e, shares e → sees e) :
    sees paul := Aquinas.RaptureAndKnowledge.pauls_ineffable_hearing_supports_an_exceptional_vision_given_the_augustinian_reading heard shares sees paul testimony augustine object

/-- II-II.175.3, ad 1. The reply distinguishes Peter’s imaginative vision, David’s intellectual knowledge through effects, and the sight attributed to Moses and Paul. Two members of this threefold account suffice to defeat an inference from the common name to the same object seen. -/
theorem acts_ten_and_second_corinthians_twelve_support_different_readings_of_the_common_term_rapture
    {P : Type}
    (rapt seesEssence seesFigure : P → Prop)
    (peter paul : P)
    (petersVision : rapt peter ∧ seesFigure peter ∧ ¬ seesEssence peter)
    (paulsVision : rapt paul ∧ seesEssence paul) :
    peter ≠ paul ∧ ¬ (∀ p q, rapt p → rapt q → (seesEssence p ↔ seesEssence q)) := peters_and_pauls_raptures_can_differ_in_object_even_if_both_withdraw_from_the_senses rapt seesEssence seesFigure peter paul petersVision paulsVision

/-- II-II.175.3, ad 2. Aquinas distinguishes participation in the light of glory as an abiding form and as a passing reception. He applies the second to Paul. This explains why he accepts a vision of the same object without attributing to Paul a lasting beatitude overflowing into the body. -/
theorem the_light_of_glory_can_be_understood_as_a_passing_participation_while_the_beatific_state_is_permanent
    {T : Type}
    (sees : T → Prop)
    (permanent : Prop)
    (ascent returnToLife : T)
    (vision : sees ascent)
    (withdrawal : ¬ sees returnToLife)
    (continuingState : permanent → ∀ t, sees t) :
    (∃ t, sees t) ∧ ¬ permanent := withdrawal_of_a_granted_vision_excludes_its_permanent_possession_even_if_the_act_has_the_same_object sees permanent ascent returnToLife vision withdrawal continuingState

/-- II-II.175.3, ad 3. The reply expressly places the habit but not the act of faith in Paul during the vision. The proof distinguishes the power to make an act at another time from its current exercise. The objection’s reference to hope is not expanded into a separate thesis about its habit. -/
theorem the_distinction_of_habit_and_act_reconciles_pauls_retained_faith_with_the_act_of_vision
    {E : Type}
    (sees compels beliefAct hasHabit : E → Prop)
    (rapture : E)
    (vision : sees rapture)
    (evident : ∀ e, sees e → compels e)
    (assent : ∀ e, beliefAct e → ¬ compels e)
    (habit : hasHabit rapture) :
    hasHabit rapture ∧ ¬ beliefAct rapture ∧ ¬ (∀ e, hasHabit e → beliefAct e) := a_retained_disposition_of_faith_does_not_require_its_actual_exercise_during_a_vision_of_the_same_truth sees compels beliefAct hasHabit rapture vision evident assent habit

/-- II-II.175.3, ad 4. Lombard’s commentary on 2 Corinthians 12 describes the spiritual heaven of angels and holy souls. Aquinas also offers a third level in the order of powers, the order of objects, or the angelic hierarchies. The proof isolates the spiritual reading. The word paradise can express delight consequent upon vision. -/
theorem the_pauline_gloss_interprets_the_third_heaven_as_the_life_in_which_god_is_contemplated
    {E P : Type}
    (namesPlace contemplates : E → P → Prop)
    (seesBodilyImage : E → Prop)
    (ascent : E)
    (heaven : P)
    (expression : namesPlace ascent heaven)
    (reading : contemplates ascent heaven)
    (intellectual : ¬ seesBodilyImage ascent) :
    (∃ p, namesPlace ascent p ∧ contemplates ascent p) ∧ ¬ (∀ e p, namesPlace e p → seesBodilyImage e) := a_preacher_can_name_a_spiritual_state_by_its_place_without_claiming_to_have_seen_a_corporeal_likeness namesPlace contemplates seesBodilyImage ascent heaven expression reading intellectual

end Aquinas.TheEndDesiredThePowerOfLoveAndTheThirdHeavenDisputed
