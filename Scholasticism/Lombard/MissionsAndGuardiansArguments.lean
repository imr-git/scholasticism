import Mathlib.Data.Fintype.Card
import Scholasticism.Lombard.BodiesAndOrdersArguments
namespace Lombard

/-- II.10.2 §§2–3. SCTA pll2d10c2-d1e3550, pll2d10c2-d1e3561. The mediated reading distinguishes participation in announcement from direct external appearance. -/
theorem passing_a_command_down_the_orders_does_not_require_every_order_to_appear_to_humans {Rank : Type}
    (high middle low : Rank)
    (transmits : Rank → Rank → Prop)
    (appears : Rank → Prop)
    (first : transmits high middle)
    (second : transmits middle low)
    (externalMission : appears low)
    (attendance : ¬ appears high) :
    (∃ i j, transmits high i ∧ transmits i j ∧ appears j) ∧ ¬ appears high := by
  exact ⟨⟨middle, low, first, second, externalMission⟩, attendance⟩

/-- II.11.1 §§3–4. SCTA pll2d11c1-d1e3558, pll2d11c1-d1e3561, pll2d11c1-d1e3573. The finite pigeonhole argument yields two distinct recipients with a common assigned guardian. -/
theorem more_people_than_guardians_force_two_distinct_people_to_share_a_guardian
    (people elect guardians : Nat)
    (assigned : Nat → Nat)
    (count : guardians = elect)
    (population : elect < people)
    (inRange : ∀ p, p < people → assigned p < guardians) :
    ∃ p q, p < people ∧ q < people ∧ p ≠ q ∧ assigned p = assigned q := by
  have excess := number_of_people_exceeds_individual_guardian_slots people elect guardians count population
  let guardian : Fin people → Fin guardians := fun p => ⟨assigned p.val, inRange p.val p.isLt⟩
  have fewer : Fintype.card (Fin guardians) < Fintype.card (Fin people) := by
    simpa using Nat.lt_of_not_ge excess
  obtain ⟨p, q, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt guardian fewer
  exact ⟨p.val, q.val, p.isLt, q.isLt, fun eq => distinct (Fin.ext eq), congrArg Fin.val same⟩

/-- II.11.2 §§3–6. SCTA pll2d11c2-d1e3571, pll2d11c2-d1e3591, pll2d11c2-d1e3611. Haymo reconciles the testimonies by rank, stage, and extent of knowledge. -/
theorem later_knowledge_of_fulfilment_can_coexist_with_earlier_knowledge_by_some_messengers {Angel : Type}
    (herald lower : Angel)
    (knowsBefore knowsFulfilled : Angel → Prop)
    (announcement : knowsBefore herald)
    (notYet : ¬ knowsBefore lower)
    (completion : ∀ a, knowsFulfilled a) :
    (∃ a, knowsBefore a ∧ knowsFulfilled a) ∧ (∃ a, ¬ knowsBefore a ∧ knowsFulfilled a) := by
  exact ⟨⟨herald, announcement, completion herald⟩, ⟨lower, notYet, completion lower⟩⟩

/-- II.11.2 §§7–8, alternative account. SCTA pll2d11c2-d1e3632. More acts done do not alone imply a stronger charity as their source. -/
theorem more_meritorious_acts_need_not_increase_the_strength_of_charity
    (earlyActs laterActs earlyCharity laterCharity : Nat)
    (activity : earlyActs < laterActs)
    (sameLove : earlyCharity = laterCharity) :
    earlyActs < laterActs ∧ ¬ (earlyCharity < laterCharity) := by
  omega

/-- II.10 c.1, SCTA pll2d10c1-d1e3589, pll2d10c1-d1e3592. On the universal-mission reading, the order name is reserved for those usually sent as an office. -/
theorem an_occasional_mission_does_not_confer_the_office_of_regular_messenger {Angel : Type}
    (higher ordinary : Angel)
    (sent regular bearsName : Angel → Prop)
    (mission : sent higher)
    (rare : ¬ regular higher)
    (commission : regular ordinary)
    (designation : ∀ a, bearsName a ↔ regular a) :
    bearsName ordinary ∧ (∃ a, sent a ∧ ¬ bearsName a) := by
  exact ⟨(designation ordinary).2 commission, ⟨higher, mission, fun h => rare ((designation higher).1 h)⟩⟩

/-- II.11 c.2, SCTA pll2d11c2-d1e3641, pll2d11c2-d1e3660. Gregory is restricted to truths whose knowledge constitutes beatitude, while knowledge of a historical mystery may increase. -/
theorem knowing_all_blessedness_conferring_truths_does_not_exclude_learning_another_mystery {Truth : Type}
    (mystery : Truth)
    (beatifying knownBefore knownAfter : Truth → Prop)
    (vision : ∀ x, beatifying x → knownBefore x)
    (unrevealed : ¬ knownBefore mystery)
    (disclosed : knownAfter mystery) :
    ¬ beatifying mystery ∧ (∃ x, knownAfter x ∧ ¬ knownBefore x) := by
  exact ⟨fun h => unrevealed (vision mystery h), ⟨mystery, disclosed, unrevealed⟩⟩

/-- II.11 c.2 §2. A model of the first school's distinction of abiding possession
and increasing degree. The arithmetic measures no actual angelic perfection.
SCTA pll2d11c2-d1e3517. -/
theorem the_first_accounts_increasing_measure_can_coexist_with_continued_possession_of_beatitude (initial : Nat) :
    ∃ (possesses : Nat → Prop) (degree : Nat → Nat), degree 0 = initial ∧
      (∀ n, possesses n) ∧ (∀ n, degree n < degree (n + 1)) := by
  refine ⟨fun _ => True, fun n => initial + n, Nat.add_zero initial, fun _ => True.intro, ?_⟩
  intro n
  exact Nat.lt_succ_self (initial + n)

/-- II.11. Gregory distinguishes the common concern of good angels from the special encouragement due to a personal commission. SCTA pll2d11c1-d1e3544. -/
theorem the_good_common_to_every_guardian_does_not_identify_the_angel_specially_assigned_to_one_person {Angel Person : Type}
    (ward : Person)
    (guardian other : Angel)
    (good : Angel → Prop)
    (desiresSalvation assigned exhorts : Angel → Person → Prop)
    (angels : good guardian ∧ good other)
    (different : guardian ≠ other)
    (common : ∀ a p, good a → desiresSalvation a p)
    (office : assigned guardian ward)
    (oneGuardian : ∀ a, assigned a ward → a = guardian)
    (charge : ∀ a p, assigned a p → exhorts a p) :
    (desiresSalvation guardian ward ∧ exhorts guardian ward) ∧ (desiresSalvation other ward ∧ ¬ assigned other ward) ∧ ¬ (∀ a p, desiresSalvation a p → assigned a p) := by
  have otherGood := common other ward angels.2
  have noOffice : ¬ assigned other ward := fun h => different (oneGuardian other h).symm
  exact ⟨⟨common guardian ward angels.1, charge guardian ward office⟩, ⟨otherGood, noOffice⟩, fun universal => noOffice (universal other ward otherGood)⟩

/-- II.10. The mission school interprets attending always in Daniel by perpetual contemplation. Rarity of an external mission does not preclude one. The Isaiah application is conditional on reading the Seraph as high in rank. SCTA pll2d10c2-d1e3550. -/
theorem continuous_contemplation_and_a_rare_external_mission_can_belong_to_one_and_the_same_spirit {Spirit Occasion : Type}
    (seraph : Spirit)
    (mission usual : Occasion)
    (high : Spirit → Prop)
    (sent contemplates : Spirit → Occasion → Prop)
    (rankReading : high seraph)
    (errand : sent seraph mission)
    (ordinarily : ¬ sent seraph usual)
    (attendance : ∀ t, contemplates seraph t) :
    (sent seraph mission ∧ contemplates seraph mission) ∧ (¬ sent seraph usual ∧ contemplates seraph usual) ∧ mission ≠ usual ∧ ¬ (∀ a, high a → ¬ sent a mission) := by
  have exception := isaiahs_seraph_tests_the_rule_for_external_mission seraph high (fun a => sent a mission) errand rankReading
  exact ⟨⟨errand, attendance mission⟩, ⟨ordinarily, attendance usual⟩, fun eq => ordinarily (eq ▸ errand), exception⟩

/-- II.10. Lombard distinguishes a fixed personal bearer of an angelic name from naming the messenger by the character of the assignment. The two assignments are compared conditionally for healing missions. SCTA pll2d10c2-d1e3537. -/
theorem a_name_taken_from_the_work_and_a_name_fixed_to_one_spirit_diverge_if_the_work_has_two_ministers {Spirit Occasion : Type}
    (firstSpirit otherSpirit : Spirit)
    (firstTask otherTask : Occasion)
    (heals namedByOffice fixedBearer : Spirit → Occasion → Prop)
    (different : firstSpirit ≠ otherSpirit)
    (earlier : heals firstSpirit firstTask)
    (later : heals otherSpirit otherTask)
    (office : ∀ a t, heals a t → namedByOffice a t)
    (personal : ∀ a t, fixedBearer a t → a = firstSpirit)
    (properFirst : fixedBearer firstSpirit firstTask) :
    (namedByOffice firstSpirit firstTask ∧ fixedBearer firstSpirit firstTask) ∧ (namedByOffice otherSpirit otherTask ∧ ¬ fixedBearer otherSpirit otherTask) ∧ ¬ (∀ a t, namedByOffice a t → fixedBearer a t) := by
  have namesake := office otherSpirit otherTask later
  have notProper : ¬ fixedBearer otherSpirit otherTask := fun h => different (personal otherSpirit otherTask h).symm
  exact ⟨⟨office firstSpirit firstTask earlier, properFirst⟩, ⟨namesake, notProper⟩, fun implies => notProper (implies otherSpirit otherTask namesake)⟩

/-- II.10. Lombard cites the Latin Psalm 103:4 as the ground for distinguishing a constant spiritual nature, a messenger’s temporary office and the name proper to an order. SCTA pll2d10c1-d1e3595. -/
theorem the_psalmists_messenger_name_can_follow_the_occasion_while_the_spirit_and_its_rank_persist {Spirit Occasion Rank : Type}
    (higher : Spirit)
    (mission ordinary : Occasion)
    (designatedOrder : Rank)
    (rankOf : Spirit → Rank)
    (isSpirit : Spirit → Prop)
    (sent messengerTitle : Spirit → Occasion → Prop)
    (nature : isSpirit higher)
    (otherRank : rankOf higher ≠ designatedOrder)
    (errand : sent higher mission)
    (usual : ¬ sent higher ordinary)
    (office : ∀ a t, messengerTitle a t ↔ sent a t) :
    isSpirit higher ∧ (messengerTitle higher mission ∧ ¬ messengerTitle higher ordinary) ∧ ¬ (∀ a t, messengerTitle a t → rankOf a = designatedOrder) := by
  have called := (office higher mission).2 errand
  exact ⟨nature, ⟨called, fun h => usual ((office higher ordinary).1 h)⟩, fun ranks => otherRank (ranks higher mission called)⟩

/-- II.10. The Creator’s descent supplies an argument concerning the fittingness of a mission for an exalted subject. The evidence adduced for actual missions is distinct. SCTA pll2d10c1-d1e3586. -/
theorem the_creators_descent_answers_an_objection_of_dignity_without_settling_which_orders_are_sent {Being : Type}
    (creator : Being)
    (exalted descends dishonored : Being → Prop)
    (highest : exalted creator)
    (coming : descends creator)
    (dignity : ¬ dishonored creator) :
    (∃ x, exalted x ∧ descends x ∧ ¬ dishonored x) ∧ ¬ (∀ x, exalted x → descends x → dishonored x) := by
  exact ⟨⟨creator, highest, coming, dignity⟩, fun degradation => dignity (degradation creator highest coming)⟩

/-- II.11. Jerome’s each from birth concerns the individual who has an angel, while the later counting argument concerns how many distinct individuals a particular angel can guard. SCTA pll2d11c1-d1e3519. -/
theorem a_guardian_for_each_soul_from_birth_is_compatible_with_two_people_having_the_same_guardian
    (people elect guardians : Nat)
    (assigned birth : Nat → Nat)
    (guards : Nat → Nat → Nat → Prop)
    (count : guardians = elect)
    (population : elect < people)
    (inRange : ∀ p, p < people → assigned p < guardians)
    (commission : ∀ p t, p < people → birth p ≤ t → guards (assigned p) p t) :
    (∀ p, p < people → guards (assigned p) p (birth p)) ∧ (∃ p q g, p < people ∧ q < people ∧ p ≠ q ∧ guards g p (birth p) ∧ guards g q (birth q)) := by
  obtain ⟨p, q, pIn, qIn, distinct, common⟩ := more_people_than_guardians_force_two_distinct_people_to_share_a_guardian people elect guardians assigned count population inRange
  have own := fun p inside => commission p (birth p) inside (Nat.le_refl _)
  exact ⟨own, p, q, assigned p, pIn, qIn, distinct, own p pIn, common ▸ own q qIn⟩

/-- II.11. Lombard’s counting argument requires sharing somewhere across all human lives. It does not require simultaneous sharing. The explicit alternative of distinct living wards having distinct guardians at any time is logically compatible with successive assignment. Compare pll2d11c1-d1e3514, pll2d11c1-d1e3519 and pll2d11c1-d1e3561. SCTA pll2d11c1-d1e3573. -/
theorem a_guardian_shared_across_the_whole_human_population_need_not_have_two_wards_alive_at_the_same_time
    (people elect guardians : Nat)
    (assigned birth : Nat → Nat)
    (alive : Nat → Nat → Prop)
    (count : guardians = elect)
    (population : elect < people)
    (inRange : ∀ x, x < people → assigned x < guardians)
    (atBirth : ∀ x, x < people → alive x (birth x))
    (simultaneous : ∀ x y t, alive x t → alive y t → assigned x = assigned y → x = y) :
    ∃ x y, x < people ∧ y < people ∧ x ≠ y ∧ assigned x = assigned y ∧ birth x ≠ birth y ∧ ¬ (∃ t, alive x t ∧ alive y t) := by
  obtain ⟨x,y,xIn,yIn,apart,shared⟩ := more_people_than_guardians_force_two_distinct_people_to_share_a_guardian people elect guardians assigned count population inRange
  have apartInTime : ¬ (∃ t, alive x t ∧ alive y t) := fun ⟨t,both⟩ => apart (simultaneous x y t both.1 both.2 shared)
  have differentBirths : birth x ≠ birth y := by
    intro same
    exact apartInTime ⟨birth y,same ▸ atBirth x xIn,atBirth y yIn⟩
  exact ⟨x,y,xIn,yIn,apart,shared,differentBirths,apartInTime⟩

/-- II.11. On Ephesians 3:10 Lombard follows Haymo in dividing the recipients by office. Participation in an announcement yields partial foreknowledge for some. Completion and preaching can give further knowledge to both groups. Augustine’s own V.19.38–39 also distinguishes revelation in God from manifestation in the event. Compare pll2d11c2-d1e3533, pll2d11c2-d1e3537, pll2d11c2-d1e3571, pll2d11c2-d1e3591, pll2d11c2-d1e3611 and pll2d11c2-d1e3626. SCTA pll2d11c2-d1e3608. -/
theorem the_heralds_partial_advance_disclosure_and_the_other_angels_later_discovery_can_both_end_in_full_knowledge_of_the_event {Angel : Type}
    (herald lower : Angel)
    (informed completeBefore completeAfter : Angel → Prop)
    (announcement : informed herald)
    (incomplete : ¬ completeBefore herald)
    (unrevealed : ¬ informed lower)
    (presupposes : ∀ a, completeBefore a → informed a)
    (manifest : ∀ a, completeAfter a) :
    (∃ a, informed a ∧ ¬ completeBefore a ∧ completeAfter a) ∧ (∃ a, ¬ informed a ∧ ¬ completeBefore a ∧ completeAfter a) ∧ herald ≠ lower ∧ ¬ (∀ a, completeAfter a → ¬ informed a) := by
  have histories := later_knowledge_of_fulfilment_can_coexist_with_earlier_knowledge_by_some_messengers herald lower informed completeAfter announcement unrevealed manifest
  have noLower : ¬ completeBefore lower := fun h => unrevealed (presupposes lower h)
  have different : herald ≠ lower := fun h => unrevealed (h ▸ announcement)
  exact ⟨⟨herald,announcement,incomplete,manifest herald⟩,⟨lower,unrevealed,noLower,manifest lower⟩,different,fun reverse => (histories.1.elim fun a both => reverse a both.2 both.1)⟩

/-- II.11. The preferred account of progress adds a terminal qualification at the consummation. Truncating an increasing witness gives a model that grows at every earlier step and is stable after judgment. This tests the compatibility of the temporal claims, not the historical or metaphysical truth of either opinion. Compare pll2d11c2-d1e3514, pll2d11c2-d1e3517, pll2d11c2-d1e3626 and pll2d11c2-d1e3632. SCTA pll2d11c2-d1e3635. -/
theorem the_reported_growth_of_angelic_beatitude_can_stop_at_judgment_without_erasing_either_its_earlier_presence_or_its_increase
    (initial lastStage : Nat) :
    ∃ (possesses : Nat → Prop) (degree : Nat → Nat), degree 0 = initial ∧ (∀ t, possesses t) ∧ (∀ t, t < lastStage → degree t < degree (t + 1)) ∧ (∀ t, lastStage ≤ t → degree t = degree lastStage) := by
  obtain ⟨possesses,degree,start,always,grows⟩ := the_first_accounts_increasing_measure_can_coexist_with_continued_possession_of_beatitude initial
  refine ⟨possesses,fun t => degree (min t lastStage),by simpa using start,always,?_,?_⟩
  · intro t earlier
    simpa [Nat.min_eq_left (Nat.le_of_lt earlier),Nat.min_eq_left (Nat.succ_le_of_lt earlier)] using grows t
  · intro t later
    simp [Nat.min_eq_right later]

/-- II.11. Gregory Dialogues IV.33 in the Migne numbering speaks of departed saints recognizing ancient fathers they had never met. Lombard applies the question about knowing the omniscient One to angels and restricts its object to truths whose knowledge confers beatitude. Isidore’s preceding sentence gives divine revelation as the origin of knowledge of futures. Compare pll2d11c2-d1e3638 and pll2d11c2-d1e3641. SCTA pll2d11c2-d1e3660. -/
theorem gregorys_recognition_of_a_father_known_by_his_deeds_requires_neither_a_previous_meeting_nor_knowledge_of_every_mystery {Person Truth : Type}
    (father : Person)
    (mystery : Truth)
    (formerlyMet knewByDeeds recognizes : Person → Prop)
    (beatifying knownBefore knownAfter : Truth → Prop)
    (oldWitness : knewByDeeds father)
    (neverMet : ¬ formerlyMet father)
    (recognition : ∀ p, knewByDeeds p → recognizes p)
    (vision : ∀ x, beatifying x → knownBefore x)
    (unseen : ¬ knownBefore mystery)
    (revealed : knownAfter mystery) :
    (recognizes father ∧ ¬ formerlyMet father) ∧ ¬ (∀ p, recognizes p → formerlyMet p) ∧ ¬ beatifying mystery ∧ ¬ (∀ x, knownAfter x → knownBefore x) := by
  have person := recognition father oldWitness
  have truths := knowing_all_blessedness_conferring_truths_does_not_exclude_learning_another_mystery mystery beatifying knownBefore knownAfter vision unseen revealed
  exact ⟨⟨person,neverMet⟩,fun all => neverMet (all father person),truths.1,fun all => truths.2.elim fun obj h => h.2 (all obj h.1)⟩

/-- II.10. Gregory Hom. ev. II.34.13 distinguishes the explicit command from the unsettled identity of a high-ranking agent in another vision. One angel commissions another in Zechariah. The text offers no corresponding identification of this pair with the visitor of Isaiah. SCTA pll2d10c1-d1e3534. -/
theorem the_command_in_zechariah_establishes_a_second_angelic_agent_without_identifying_the_order_of_isaiahs_messenger {Angel : Type}
    (sender envoy : Angel)
    (commissions : Angel → Angel → Prop)
    (addressesYoungMan : Angel → Prop)
    (command : commissions sender envoy)
    (differentRoles : ∀ p, ¬ commissions p p)
    (task : addressesYoungMan envoy) :
    (sender ≠ envoy ∧ ∃ p r, commissions p r ∧ addressesYoungMan r) ∧ ¬ (∀ p r, commissions p r → p = r) ∧ (∃ inHighestOrder : Angel → Prop, ¬ inHighestOrder sender ∧ ¬ inHighestOrder envoy) := by
  have apart : sender ≠ envoy := by
    intro same
    subst envoy
    exact differentRoles sender command
  exact ⟨⟨apart,⟨sender,envoy,command,task⟩⟩,(fun all => apart (all sender envoy command)),⟨(fun _ => False),(fun h => h),(fun h => h)⟩⟩

/-- II.10. Gregory’s ground for joining mission with attendance is the contrast between a circumscribed angel and the uncircumscribed divine spirit. The account of enduring vision adds a contemplative relation in which spatial transfer does not displace the object. SCTA pll2d10c2-d1e3550. -/
theorem a_messenger_with_a_determinate_location_can_remain_in_the_presence_of_the_uncircumscribed_one_at_each_place_of_service {Occasion Place : Type}
    (sent resting : Occasion)
    (whereAt : Occasion → Place)
    (hereThere : Place → Prop)
    (doesWork beholds : Occasion → Prop)
    (move : whereAt sent ≠ whereAt resting)
    (service : doesWork sent)
    (ordinary : ¬ doesWork resting)
    (uncircumscribed : ∀ p, hereThere p)
    (contemplation : ∀ t, hereThere (whereAt t) → beholds t) :
    (hereThere (whereAt sent) ∧ hereThere (whereAt resting)) ∧ (beholds sent ∧ beholds resting) ∧ ¬ (∀ t, doesWork t → ¬ beholds t) ∧ sent ≠ resting ∧ ¬ doesWork resting := by
  have atMission := uncircumscribed (whereAt sent)
  have atRest := uncircumscribed (whereAt resting)
  have sight := contemplation sent atMission
  exact ⟨⟨atMission,atRest⟩,⟨sight,contemplation resting atRest⟩,(fun rule => rule sent service sight),(fun same => move (congrArg whereAt same)),ordinary⟩

/-- II.10. The second school offers two accounts of Hebrews 1:14. All the ranks enter the communication by receiving, conveying or announcing the command. Alternatively, every individual quantified over belongs to the orders sent out. Neither construction requires the external appearance of a high angel. SCTA pll2d10c2-d1e3561. -/
theorem the_ministering_spirits_of_hebrews_can_be_counted_by_participation_in_the_command_or_by_members_of_the_outwardly_sent_orders {Rank : Type}
    (high middle low : Rank)
    (transmits : Rank → Rank → Prop)
    (appears belongsToLower serves : Rank → Prop)
    (first : transmits high middle)
    (second : transmits middle low)
    (mission : appears low)
    (attendance : ¬ appears high)
    (lower : belongsToLower low)
    (scope : ∀ r, belongsToLower r → appears r)
    (service : ∀ r, appears r → serves r)
    (conveys : ∀ p r, transmits p r → serves p) :
    (serves high ∧ serves middle ∧ serves low) ∧ (∀ r, belongsToLower r → serves r) ∧ (∃ i j, transmits high i ∧ transmits i j ∧ appears j) ∧ ¬ (∀ r, serves r → appears r) ∧ ¬ belongsToLower high ∧ belongsToLower low := by
  have relay := passing_a_command_down_the_orders_does_not_require_every_order_to_appear_to_humans high middle low transmits appears first second mission attendance
  have highServes := conveys high middle first
  exact ⟨⟨highServes,conveys middle low second,service low mission⟩,(fun r h => service r (scope r h)),relay.1,(fun all => relay.2 (all high highServes)),(fun h => attendance (scope high h)),lower⟩

/-- II.10. Dionysius XIII reports the subordinate agent named Seraph for the purifying act, and the distinct account of a higher hierarch through whom the agent learned to purify. The lower agent can execute and the higher be credited through him; the two explanations locate the reference of the Seraphic description differently. SCTA pll2d10c2-d1e3561. -/
theorem in_the_two_readings_of_isaiahs_seraph_the_name_can_derive_from_the_work_or_the_work_can_be_credited_to_a_higher_cause {Spirit : Type}
    (subordinate chief : Spirit)
    (burnsImmediately highRank namedFromBurning credited : Spirit → Prop)
    (communicates : Spirit → Spirit → Prop)
    (fire : burnsImmediately subordinate)
    (exterior : ¬ burnsImmediately chief)
    (lower : ¬ highRank subordinate)
    (higher : highRank chief)
    (office : ∀ p, burnsImmediately p → namedFromBurning p)
    (teaching : communicates chief subordinate)
    (hierarchy : ∀ p r, communicates p r → burnsImmediately r → credited p) :
    (namedFromBurning subordinate ∧ ¬ highRank subordinate) ∧ (credited chief ∧ ¬ burnsImmediately chief) ∧ chief ≠ subordinate ∧ ¬ (∀ p, namedFromBurning p → highRank p) ∧ ¬ (∀ p, credited p → burnsImmediately p) := by
  have title := office subordinate fire
  have attribution := hierarchy chief subordinate teaching fire
  have apart : chief ≠ subordinate := fun same => lower (same ▸ higher)
  exact ⟨⟨title,lower⟩,⟨attribution,exterior⟩,apart,(fun all => lower (all subordinate title)),fun all => exterior (all chief attribution)⟩

end Lombard
