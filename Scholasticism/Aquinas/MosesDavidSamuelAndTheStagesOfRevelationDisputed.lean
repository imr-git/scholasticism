import Scholasticism.Aquinas.HopeAndTheStateOfItsBearerDisputed
import Scholasticism.Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed
import Scholasticism.Aquinas.ThePsalterGlossAndTheOrderOfPropheticKnowledgeDisputed

namespace Aquinas.MosesDavidSamuelAndTheStagesOfRevelationDisputed

/-- II-II.174.4, arg. 1. Lombard opens the Psalter by calling David outstanding among the prophets. Aquinas attributes to David a fuller expression of the mystery of the Incarnation, and to Moses preeminence in the general comparison. These rankings may have opposite directions when one is restricted to a particular respect. -/
theorem a_reading_of_david_as_preeminent_in_speaking_of_christ_can_coexist_with_mosess_general_preeminence
    {P R : Type}
    (surpasses : P → P → R → Prop)
    (leads : P → P → Prop)
    (moses david : P)
    (incarnation : R)
    (psalmist : surpasses david moses incarnation)
    (deuteronomy : leads moses david) :
    ∃ p q, leads p q ∧ (∃ r, surpasses q p r) := Aquinas.DegreesOfProphecy.preeminence_overall_does_not_require_supremacy_in_every_particular surpasses leads moses david incarnation psalmist deuteronomy

/-- II-II.174.4, arg. 2. The objection compares the particular marvels attributed to Joshua, Isaiah, and Elijah with the passing through the sea. Aquinas distinguishes magnitude of the deed and the public scope of Moses’s signs. If one comparison is asymmetric and the rankings point in opposing directions, there is no single ordering identical with both. -/
theorem greater_magnitude_of_a_particular_sign_and_wider_public_attestation_can_favor_different_witnesses
    {P : Type}
    (magnitude publicScope : P → P → Prop)
    (one moses : P)
    (event : magnitude one moses)
    (audience : publicScope moses one)
    (asymmetry : ∀ x y, publicScope x y → ¬ publicScope y x) :
    ¬ (∀ x y, magnitude x y ↔ publicScope x y) := fun same => asymmetry _ _ audience ((same _ _).1 event)

/-- II-II.174.4, arg. 3. Matthew 11 praises John the Baptist. The reply places John on the new-covenant side of the comparison of ministries in 2 Corinthians 3. A priority over an earlier class can coexist with another minister outside that class who is more openly instructed. -/
theorem an_old_testament_comparison_can_remain_true_while_john_belongs_to_a_different_range
    {P : Type}
    (inOld subordinateToMoses moreOpen : P → Prop)
    (john : P)
    (oldRange : ∀ p, inOld p → subordinateToMoses p)
    (laterMinister : ¬ inOld john ∧ moreOpen john)
    (priority : ∀ p, moreOpen p → ¬ subordinateToMoses p) :
    (∀ p, inOld p → subordinateToMoses p) ∧ ¬ (∀ p, subordinateToMoses p) := ⟨oldRange,fun h => priority _ laterMinister.2 (h _)⟩

/-- II-II.174.4, s. c.. Deuteronomy 34 joins face-to-face knowledge and signs before Egypt. Aquinas also regards giving the law to a people as different from later prophets recalling it. The illustration formalizes the order between promulgating a norm and recalling the already given norm. -/
theorem deuteronomys_testimony_about_moses_can_refer_to_how_the_people_encountered_the_promulgation_of_the_law
    {P L : Type}
    (gave recalled : P → L → Prop)
    (binding : L → Prop)
    (moses follower : P)
    (law : L)
    (legislator : gave moses law)
    (exhortation : recalled follower law)
    (reference : ∀ p l, recalled p l → binding l) :
    ∃ l, gave moses l ∧ recalled follower l ∧ binding l := ⟨law,legislator,exhortation,reference _ _ exhortation⟩

/-- II-II.174.4, ad 1. David and Moses both receive supernatural truth intellectually. Moses’s greater knowledge of the divinity and David’s fuller knowledge and expression of the Incarnation give distinct grounds of comparison. General preeminence therefore does not deny the particular excellence attributed to the psalmist. -/
theorem a_difference_in_knowledge_of_the_incarnation_can_persist_despite_common_intellectual_illumination
    {P R : Type}
    (advantage : P → P → R → Prop)
    (leads : P → P → Prop)
    (moses david : P)
    (mystery : R)
    (expression : advantage david moses mystery)
    (total : leads moses david) :
    ∃ p q, leads p q ∧ (∃ r, advantage q p r) := a_reading_of_david_as_preeminent_in_speaking_of_christ_can_coexist_with_mosess_general_preeminence advantage leads moses david mystery expression total

/-- II-II.174.4, ad 2. The reply grants the objector the magnitude of certain individual signs while giving priority to Moses in the manner of manifestation before an entire people. The inference to an identical ranking fails precisely where the two comparisons run in opposite directions. -/
theorem a_signs_substance_and_its_manner_of_public_witness_do_not_supply_an_identical_ranking
    {P : Type}
    (extent publicReach : P → P → Prop)
    (other moses : P)
    (fact : extent other moses)
    (manifestation : publicReach moses other)
    (direction : ∀ x y, publicReach x y → ¬ publicReach y x) :
    ¬ (∀ x y, extent x y ↔ publicReach x y) := greater_magnitude_of_a_particular_sign_and_wider_public_attestation_can_favor_different_witnesses extent publicReach other moses fact manifestation direction

/-- II-II.174.4, ad 3. The reply refers to the greater openness accorded to ministers of the new covenant. Restricting the judgment about Moses to the earlier range avoids extending a conclusion past the people compared in it. -/
theorem pauls_comparison_of_ministries_supplies_the_range_qualification_for_the_baptists_case
    {P : Type}
    (ancient rankedBelow moreOpen : P → Prop)
    (baptist : P)
    (previous : ∀ p, ancient p → rankedBelow p)
    (newCovenant : ¬ ancient baptist ∧ moreOpen baptist)
    (distinction : ∀ p, moreOpen p → ¬ rankedBelow p) :
    (∀ p, ancient p → rankedBelow p) ∧ ¬ (∀ p, rankedBelow p) := an_old_testament_comparison_can_remain_true_while_john_belongs_to_a_different_range ancient rankedBelow moreOpen baptist previous newCovenant distinction

/-- II-II.174.5, arg. 1. The objector likens the vision attributed to Moses to the vision of the blessed. Aquinas distinguishes an episode of rapture from lasting beatitude. A vision granted on one occasion and withdrawn at another cannot be permanent throughout those occasions. -/
theorem an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it
    {T : Type}
    (sees : T → Prop)
    (permanent : Prop)
    (mountain later : T)
    (vision : sees mountain)
    (passing : ¬ sees later)
    (beatitude : permanent → ∀ t, sees t) :
    (∃ t, sees t) ∧ ¬ permanent := Aquinas.NatureOfProphecy.intermittent_illumination_fails_the_condition_for_a_standing_habit sees permanent mountain later vision passing beatitude

/-- II-II.174.5, arg. 2. The objection treats every divine revelation as prophetic. Aquinas says that an angel united to God can receive revelation without either form of distance. Combining that counterexample with the article’s necessary condition shows why revelation has greater extension. -/
theorem the_revelation_received_by_a_blessed_angel_lacks_the_two_forms_of_distance_named_in_the_article
    {P : Type}
    (receives fromAfar wayfarer prophetic : P → Prop)
    (angel : P)
    (communication : receives angel)
    (directVision : ¬ fromAfar angel)
    (joined : ¬ wayfarer angel)
    (distance : ∀ p, prophetic p → fromAfar p ∨ wayfarer p) :
    receives angel ∧ ¬ (∀ p, receives p → prophetic p) := ⟨communication,fun h => Aquinas.DegreesOfProphecy.direct_vision_in_the_fulfilled_state_removes_both_senses_of_prophetic_distance fromAfar wayfarer prophetic angel directVision joined distance (h _ communication)⟩

/-- II-II.174.5, arg. 3. Matthew 13 applies the title of prophet to Christ. The objection also credits him with beatific vision from conception. Aquinas distinguishes Christ’s present fruition and his continuing status on the way in respect of a good still to come. The former and latter respects cannot be collapsed if an expected bodily good is absent as such. -/
theorem the_gospel_title_prophet_and_the_vision_attributed_to_christ_need_to_be_indexed_by_respect
    {G : Type}
    (possessed expected : G → Prop)
    (vision impassibility : G)
    (fruition : possessed vision)
    (wayfarer : expected impassibility)
    (futureGood : ∀ g, expected g → ¬ possessed g) :
    vision ≠ impassibility := Aquinas.HopeAndTheStateOfItsBearerDisputed.the_two_respects_in_christ_allow_present_fruition_and_an_expected_bodily_good possessed expected vision impassibility fruition wayfarer futureGood

/-- II-II.174.5, arg. 4. Sirach recounts Samuel speaking from the earth. Aquinas considers Samuel acting with divine permission while still awaiting beatitude and an appearance identified by the bystanders as Samuel. On neither reading did Saul’s chosen means compel the saint. This common consequence survives the open narrative question. -/
theorem ecclesiasticuss_description_of_samuel_leaves_open_two_readings_of_the_speaker_in_sauls_story
    {N : Type}
    (permitted appearance underControl : N → Prop)
    (episode : N)
    (alternatives : permitted episode ∨ appearance episode)
    (free : ∀ n, permitted n → ¬ underControl n)
    (likeness : ∀ n, appearance n → ¬ underControl n) :
    ¬ underControl episode := Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed.augustines_two_readings_of_samuel_both_leave_sauls_chosen_means_without_the_power_claimed_for_them permitted appearance underControl episode alternatives free likeness

/-- II-II.174.5, s. c.. The counter uses the image of a lamp in a dark place in 2 Peter 1. Aquinas treats prophetic distance as arising from a mediated mode or from the wayfarer’s state. Exclusion of both is needed in the argument about beatitude. -/
theorem peters_lamp_in_a_dark_place_marks_a_condition_absent_in_the_fulfilled_state
    {P : Type}
    (figures onWay prophetic : P → Prop)
    (blessed : P)
    (immediacy : ¬ figures blessed)
    (arrival : ¬ onWay blessed)
    (distance : ∀ p, prophetic p → figures p ∨ onWay p) :
    ¬ prophetic blessed := Aquinas.DegreesOfProphecy.direct_vision_in_the_fulfilled_state_removes_both_senses_of_prophetic_distance figures onWay prophetic blessed immediacy arrival distance

/-- II-II.174.5, ad 1. Aquinas grants what Moses saw and distinguishes the transience of his seeing. Removing the permanence inference leaves room for distance on the side of the seer. This is the temporal part of his answer. -/
theorem mosess_passing_vision_can_share_an_object_with_beatific_vision_without_giving_him_the_permanent_state
    {T : Type}
    (sees : T → Prop)
    (permanent : Prop)
    (rapture later : T)
    (first : sees rapture)
    (returns : ¬ sees later)
    (permanence : permanent → ∀ t, sees t) :
    (∃ t, sees t) ∧ ¬ permanent := an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it sees permanent rapture later first returns permanence

/-- II-II.174.5, ad 2. The reply places angelic revelation in a state of union. Its consequence is that the word revelation alone does not entail prophecy in the proper sense Aquinas uses in this article. -/
theorem receiving_a_disclosure_in_union_with_god_does_not_supply_the_prophetic_distance_of_a_wayfarer
    {P : Type}
    (receives indirect onWay prophetic : P → Prop)
    (angel : P)
    (revelation : receives angel)
    (immediate : ¬ indirect angel)
    (united : ¬ onWay angel)
    (distance : ∀ p, prophetic p → indirect p ∨ onWay p) :
    receives angel ∧ ¬ (∀ p, receives p → prophetic p) := the_revelation_received_by_a_blessed_angel_lacks_the_two_forms_of_distance_named_in_the_article receives indirect onWay prophetic angel revelation immediate united distance

/-- II-II.174.5, ad 3. The reply applies the title to Christ in respect of being on the way. Elsewhere Aquinas distinguishes possession of divine fruition from expectation of bodily impassibility. The proof supplies the difference of the respects. It does not make an ordinary wayfarer already blessed. -/
theorem one_person_can_be_described_as_comprehensor_and_wayfarer_under_distinct_respects
    {G : Type}
    (possessed expected : G → Prop)
    (vision bodilyGood : G)
    (enjoyment : possessed vision)
    (expectation : expected bodilyGood)
    (futurity : ∀ g, expected g → ¬ possessed g) :
    vision ≠ bodilyGood := the_gospel_title_prophet_and_the_vision_attributed_to_christ_need_to_be_indexed_by_respect possessed expected vision bodilyGood enjoyment expectation futurity

/-- II-II.174.5, ad 4. The reply distinguishes the saint known and named by bystanders from the actual speaker. Aquinas leaves open whether God permitted Samuel to speak or the appearance was taken for Samuel. The inference to another’s power over the departed fails on both alternatives. -/
theorem on_either_reading_of_the_encounter_with_saul_no_power_to_compel_the_departed_saint_follows
    {N : Type}
    (permitted appearance compelled : N → Prop)
    (samuelEpisode : N)
    (alternatives : permitted samuelEpisode ∨ appearance samuelEpisode)
    (freedom : ∀ n, permitted n → ¬ compelled n)
    (report : ∀ n, appearance n → ¬ compelled n) :
    ¬ compelled samuelEpisode := ecclesiasticuss_description_of_samuel_leaves_open_two_readings_of_the_speaker_in_sauls_story permitted appearance compelled samuelEpisode alternatives freedom report

/-- II-II.174.6, arg. 1. Gregory speaks of increasing knowledge through the succession of times. Aquinas restricts the saying in his reply to knowledge of the Incarnation before the advent. The prior distinction concerning explicit articles supplies a model: earlier articles are retained, and what is newly stated was included in some previous article. Explicit statements can increase even when their inclusive range stays the same. -/
theorem growth_in_what_is_explicit_can_preserve_the_contents_already_included_in_the_prior_confession
    {C : Type}
    (early late : C → Prop)
    (includes : C → C → Prop)
    (preserved : ∀ p, early p → late p)
    (contained : ∀ p, late p → (∃ q, early q ∧ includes q p))
    (transitive : ∀ a b c, includes a b → includes b c → includes a c)
    (growth : ∃ p, late p ∧ ¬ early p) :
    (∀ c, (∃ p, late p ∧ includes p c) ↔ (∃ p, early p ∧ includes p c)) ∧ ¬ (∀ p, late p → early p) := Aquinas.ObjectOfFaith.growth_in_explicitation early late includes preserved contained transitive growth

/-- II-II.174.6, arg. 2. The objector adduces the rarity of the word before Samuel and the later growth of prophetic writing. In the reply Augustine interprets writing as testimony for the nations. An example can have a new reader while a prior witness remains higher in rank. Breadth of audience alone cannot establish a universal increase in grade. -/
theorem more_surviving_writings_can_extend_testimony_to_another_audience_without_increasing_every_prophets_grade
    {P H : Type}
    (readBy : P → H → Prop)
    (above : P → P → Prop)
    (earlier later : P)
    (newReader : H)
    (wider : readBy later newReader ∧ ¬ readBy earlier newReader)
    (priority : above earlier later)
    (asymmetry : ∀ x y, above x y → ¬ above y x) :
    (∃ h, readBy later h ∧ ¬ readBy earlier h) ∧ ¬ above later earlier := ⟨⟨newReader,wider⟩,asymmetry _ _ priority⟩

/-- II-II.174.6, arg. 3. Matthew marks a terminus at John while Ephesians compares the instruction of the apostles with previous generations. Aquinas distinguishes anticipation before Christ’s arrival, fuller disclosure of its significance, and later guidance in decisions. Where such guidance is needed and the rule of providence supplies it, a new article of doctrine need not follow. -/
theorem the_end_of_prophecy_about_an_approaching_advent_leaves_room_for_guidance_after_the_advent
    {T : Type}
    (needs guided newArticle : T → Prop)
    (apostolic : T)
    (occasion : needs apostolic)
    (providence : ∀ t, needs t → guided t)
    (doctrine : ¬ newArticle apostolic) :
    ∃ t, guided t ∧ ¬ newArticle t := Aquinas.DegreesOfProphecy.guidance_for_conduct_can_continue_after_a_stage_of_doctrinal_manifestation needs guided newArticle apostolic occasion providence doctrine

/-- II-II.174.6, s. c.. Moses stands earlier than later prophets to whom Aquinas gives him overall precedence. The conjunction of those claims refutes a universal rule that a later prophet is always higher in general degree. It leaves open specific growth in the disclosure of the Incarnation. -/
theorem the_earlier_moses_blocks_a_strictly_increasing_ranking_of_all_individual_prophets
    {P : Type}
    (earlier above : P → P → Prop)
    (moses successor : P)
    (dates : earlier moses successor)
    (mosesFirst : above moses successor)
    (ranking : ∀ x y, above x y → ¬ above y x) :
    ¬ (∀ x y, earlier x y → above y x) := fun h => ranking _ _ mosesFirst (h _ _ dates)

/-- II-II.174.6, ad 1. The reply identifies the content and the period of Gregory’s claim. Under the earlier article’s premises about contained truths, one can gain an explicit earlier-implicit article without increasing the whole scope of what was contained. The proof isolates that possible meaning of doctrinal growth. -/
theorem gregorys_temporal_growth_can_be_read_of_knowledge_of_the_incarnation_before_its_fulfilment
    {C : Type}
    (earlier later : C → Prop)
    (impliesContent : C → C → Prop)
    (retention : ∀ p, earlier p → later p)
    (inclusion : ∀ p, later p → (∃ q, earlier q ∧ impliesContent q p))
    (transitive : ∀ a b c, impliesContent a b → impliesContent b c → impliesContent a c)
    (increase : ∃ p, later p ∧ ¬ earlier p) :
    (∀ c, (∃ p, later p ∧ impliesContent p c) ↔ (∃ p, earlier p ∧ impliesContent p c)) ∧ ¬ (∀ p, later p → earlier p) := growth_in_what_is_explicit_can_preserve_the_contents_already_included_in_the_prior_confession earlier later impliesContent retention inclusion transitive increase

/-- II-II.174.6, ad 2. The reply appeals to Augustine’s City of God XVIII.27 on public writing destined for peoples beyond Israel and to political conditions under Israel’s kings. The wider written audience can coexist with the superiority assigned to an earlier witness. The argument does not date individual biblical texts. -/
theorem augustines_account_of_prophetic_writing_explains_a_change_in_audience_without_a_uniform_rise_in_rank
    {P H : Type}
    (reached : P → H → Prop)
    (higher : P → P → Prop)
    (first later : P)
    (gentile : H)
    (publicWriting : reached later gentile ∧ ¬ reached first gentile)
    (earlierPriority : higher first later)
    (ranking : ∀ x y, higher x y → ¬ higher y x) :
    (∃ h, reached later h ∧ ¬ reached first h) ∧ ¬ higher later first := more_surviving_writings_can_extend_testimony_to_another_audience_without_increasing_every_prophets_grade reached higher first later gentile publicWriting earlierPriority ranking

/-- II-II.174.6, ad 3. The reply names Agabus and Philip’s daughters from Acts and an Egyptian solitary in Augustine’s account of Theodosius. Aquinas locates later gifts in the direction of action. A case in which direction is supplied and no new article is needed refutes an identification of all later prophecy with doctrinal addition. -/
theorem agabus_and_philips_daughters_provide_a_distinct_question_from_the_publication_of_new_doctrine
    {T : Type}
    (need direction doctrinalAddition : T → Prop)
    (later : T)
    (practicalNeed : need later)
    (provision : ∀ t, need t → direction t)
    (settled : ¬ doctrinalAddition later) :
    ∃ t, direction t ∧ ¬ doctrinalAddition t := the_end_of_prophecy_about_an_approaching_advent_leaves_room_for_guidance_after_the_advent need direction doctrinalAddition later practicalNeed provision settled

end Aquinas.MosesDavidSamuelAndTheStagesOfRevelationDisputed
