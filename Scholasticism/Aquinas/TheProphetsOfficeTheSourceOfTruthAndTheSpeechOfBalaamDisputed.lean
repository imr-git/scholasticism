import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Lombard.SignsAndPermissionArguments
import Scholasticism.Aquinas.WhatExperienceCanForecastAndHowProphecyIsReceivedDisputed

namespace Aquinas.TheProphetsOfficeTheSourceOfTruthAndTheSpeechOfBalaamDisputed

/-- II-II.172.4, arg. 1. Wisdom 7 describes divine wisdom making holy persons friends and prophets. That description of a case in which both gifts occur is consistent with Paul’s supposition of prophecy without charity. Aquinas distinguishes a gift for service from sanctifying grace in its bearer. -/
theorem wisdoms_description_of_holy_prophets_does_not_make_holiness_necessary_for_every_prophetic_gift
    {P : Type}
    (prophesies charity sanctified : P → Prop)
    (speaker : P)
    (gift : prophesies speaker)
    (withoutCharity : ¬ charity speaker)
    (union : ∀ p, sanctified p → charity p) :
    ¬ (∀ p, prophesies p → sanctified p) := Aquinas.SourcesOfProphecy.a_prophetic_charism_can_serve_the_community_without_sanctifying_its_recipient prophesies charity sanctified speaker gift withoutCharity union

/-- II-II.172.4, arg. 2. The objection unites Amos’s statement about prophets and the language of friendship in John 15. A messenger may learn the words needed by a community without receiving the knowledge through personal charity that Gregory associates with the beloved friends. -/
theorem disclosing_a_message_for_others_and_sharing_knowledge_as_with_a_friend_do_not_have_identical_conditions
    {P : Type}
    (carriesMessage charitablyKnows personallyFriends : P → Prop)
    (herald : P)
    (office : carriesMessage herald)
    (absence : ¬ charitablyKnows herald)
    (friendship : ∀ p, personallyFriends p → charitablyKnows p) :
    ¬ (∀ p, carriesMessage p → personallyFriends p) := fun h => absence (friendship _ (h _ office))

/-- II-II.172.4, arg. 3. Matthew 7 depicts false prophets as wolves under sheep’s clothing. The objector applies this title to everyone lacking sanctifying grace. Aquinas’s reply requires an aim of harming others; he allows a sinful teacher to lack that particular aim. -/
theorem the_wolf_image_in_matthew_cannot_describe_every_unjust_speaker_without_a_premise_about_harmful_intention
    {P : Type}
    (unjust harmfulAim wolf : P → Prop)
    (teacher : P)
    (weakness : unjust teacher ∧ ¬ harmfulAim teacher)
    (image : ∀ p, wolf p → harmfulAim p) :
    ¬ (∀ p, unjust p → wolf p) := fun h => weakness.2 (image _ (h _ weakness.1))

/-- II-II.172.4, arg. 4. The objection quotes Aristotle’s question why divine dreams would not be given to the best. The reply distinguishes the best person without qualification from the one whom God judges it fitting to entrust with this gift. An evaluation relative to an office does not determine overall rank. -/
theorem the_person_best_for_a_particular_gift_need_not_be_the_person_of_highest_character_overall
    {P : Type}
    (suited morallyBest : P → Prop)
    (recipient : P)
    (fit : suited recipient)
    (distinction : ¬ morallyBest recipient) :
    ¬ (∀ p, suited p → morallyBest p) := fun h => distinction (h _ fit)

/-- II-II.172.4, s. c.. Matthew 7 pairs a claim to prophesy in Christ’s name with the declaration that the speakers were never known as his. The text’s use of recognition is theological, as in Second Timothy 2. Lombard’s Saul and the saint without an outward sign give independent witnesses for the two directions. Aquinas adds sanctifying grace as requiring charity. -/
theorem a_speaker_with_the_prophetic_gift_can_lack_charity_and_therefore_the_sanctifying_grace_which_entails_it
    {P : Type}
    (saul saint : P)
    (prophesies unjust charity sanctified : P → Prop)
    (sign : prophesies saul)
    (pursuit : unjust saul)
    (opposition : ∀ p, unjust p → ¬ charity p)
    (virtue : charity saint)
    (noSign : ¬ prophesies saint)
    (union : ∀ p, sanctified p → charity p) :
    (prophesies saul ∧ ¬ sanctified saul) ∧ ¬ (∀ p, charity p → prophesies p) := by
  have cases := Lombard.neither_prophetic_power_nor_the_absence_of_an_outward_sign_settles_whether_charity_is_present saul saint prophesies unjust charity sign pursuit opposition virtue noSign
  exact ⟨⟨cases.1.1,fun h => cases.1.2 (union _ h)⟩,cases.2.2.2⟩

/-- II-II.172.4, ad 1. Aquinas distinguishes gifts which enlighten the speaker and serve the hearers from gifts given to serve the hearers alone. Jerome’s case of a minister allows benefit to be present without merit in the person who speaks. Under the Pauline supposition, that office does not imply personal sanctification. -/
theorem the_benefit_intended_for_the_listeners_can_be_present_without_the_speakers_personal_sanctification
    {P : Type}
    (gift charity sanctified : P → Prop)
    (speaker : P)
    (office : gift speaker)
    (personalLack : ¬ charity speaker)
    (grace : ∀ p, sanctified p → charity p) :
    ¬ (∀ p, gift p → sanctified p) := wisdoms_description_of_holy_prophets_does_not_make_holiness_necessary_for_every_prophetic_gift gift charity sanctified speaker office personalLack grace

/-- II-II.172.4, ad 2. Gregory reads John’s friends as loving what they have heard. Aquinas denies that every public revelation involves that mode of knowledge. The distinction retains the friendship of the persons addressed in John while leaving room for other messengers. -/
theorem gregorys_loving_knowledge_of_the_friends_in_john_is_one_mode_in_which_divine_secrets_are_known
    {P : Type}
    (announces lovesAsKnown friend : P → Prop)
    (herald : P)
    (office : announces herald)
    (lack : ¬ lovesAsKnown herald)
    (gregory : ∀ p, friend p → lovesAsKnown p) :
    ¬ (∀ p, announces p → friend p) := disclosing_a_message_for_others_and_sharing_knowledge_as_with_a_friend_do_not_have_identical_conditions announces lovesAsKnown friend herald office lack gregory

/-- II-II.172.4, ad 3. Aquinas follows the homily attributed to Chrysostom in distinguishing sin in the teacher’s conduct from the aim of leading others to ruin. The wolf image concerns that latter aim, while a gift given for others’ good has a different purpose. -/
theorem a_person_who_has_a_fault_can_still_lack_the_aim_of_destroying_others_required_by_the_image_of_the_wolf
    {P : Type}
    (unjust harmfulAim wolf : P → Prop)
    (teacher : P)
    (fault : unjust teacher ∧ ¬ harmfulAim teacher)
    (image : ∀ p, wolf p → harmfulAim p) :
    ¬ (∀ p, unjust p → wolf p) := the_wolf_image_in_matthew_cannot_describe_every_unjust_speaker_without_a_premise_about_harmful_intention unjust harmfulAim wolf teacher fault image

/-- II-II.172.4, ad 4. The reply says God gives a particular gift where God judges it best to give it. A comparison about the fittingness of this dispensation need not be a ranking of the recipients’ entire moral lives. -/
theorem fitness_for_this_distribution_and_unqualified_personal_excellence_make_different_claims
    {P : Type}
    (suited bestOverall : P → Prop)
    (recipient : P)
    (suitable : suited recipient)
    (difference : ¬ bestOverall recipient) :
    ¬ (∀ p, suited p → bestOverall p) := the_person_best_for_a_particular_gift_need_not_be_the_person_of_highest_character_overall suited bestOverall recipient suitable difference

/-- II-II.172.5, arg. 1. The definition as divine revelation excludes a created spirit as the first source of prophecy in the strict sense. The article still allows the qualified name for a report beyond an ordinary hearer’s knowledge. Aquinas uses the difference in source to distinguish the applications. -/
theorem cassiodoruss_definition_of_prophecy_in_its_primary_sense_does_not_exhaust_every_scriptural_use_of_the_title
    {P : Type}
    (hidden communicatedByCreature divinelyAuthorized : P → Prop)
    (report : P)
    (unusual : hidden report)
    (created : communicatedByCreature report)
    (source : ¬ divinelyAuthorized report) :
    ∃ p, hidden p ∧ communicatedByCreature p ∧ ¬ divinelyAuthorized p := Aquinas.SourcesOfProphecy.relative_superiority_of_knowledge_does_not_establish_divine_revelation hidden communicatedByCreature divinelyAuthorized report unusual created source

/-- II-II.172.5, arg. 2. The objection rules out the intellectual illumination that Aquinas requires in genuine prophecy. His reply distinguishes imparting a sensory representation from giving understanding through divine light. Communication by an image can therefore be granted within his account while strict illumination is denied. -/
theorem the_absence_of_intellectual_illumination_does_not_exclude_communication_by_a_sensible_word_or_image
    {C : Type}
    (receivesImage enlightened communicated : C → Prop)
    (content : C)
    (image : receivesImage content)
    (limited : ¬ enlightened content)
    (communication : ∀ c, receivesImage c → communicated c) :
    ∃ c, communicated c ∧ ¬ enlightened c := ⟨content,communication _ image,limited⟩

/-- II-II.172.5, arg. 3. A gloss on Romans 12 takes prophecy as a confirmation of faith. The objection argues that a sign with opposite possible sources cannot distinguish them unaided. Two bearers displaying the same sign with differing authority defeat any assignment of authority solely by that sign. -/
theorem a_sign_shared_by_opposed_sources_cannot_by_itself_discriminate_between_them
    {P S : Type}
    (sign : P → S)
    (authorized : P → Prop)
    (good bad : P)
    (same : sign good = sign bad)
    (authority : authorized good ∧ ¬ authorized bad) :
    ¬ (∀ a b, sign a = sign b → (authorized a ↔ authorized b)) := fun h => authority.2 ((h _ _ same).1 authority.1)

/-- II-II.172.5, s. c.. The Latin text of the Summa counts 350 prophets of Baal and 400 associated with the groves. The Dominican English and the Nova Vulgata give 450 and 400. The argument needs the qualified title occurring with a nonempty group; the precise number of Baal’s prophets is immaterial to that inference. -/
inductive KingsCount where | corpusLatin | dominicanEnglish | novaVulgata
def personsCalledProphets : KingsCount → Nat × Nat
  | .corpusLatin => (350,400)
  | .dominicanEnglish | .novaVulgata => (450,400)

theorem both_counts_in_first_kings_give_a_nonempty_group_named_prophets_of_baal :
    (∀ w, 0 < (personsCalledProphets w).1 ∧ (personsCalledProphets w).2 = 400) ∧
    (personsCalledProphets .corpusLatin).1 ≠ (personsCalledProphets .novaVulgata).1 := by
  exact ⟨fun w => by cases w <;> decide,by decide⟩

/-- II-II.172.5, ad 1. The reply identifies the scope of Cassiodorus’s definition. The word’s qualified scriptural uses do not turn every report surprising to the hearer into a revelation from divine truth. -/
theorem prophecy_properly_so_called_has_a_divine_source_while_a_qualified_title_can_mark_an_inferior_claim
    {P : Type}
    (hidden createdReport authorized : P → Prop)
    (report : P)
    (surprise : hidden report)
    (creature : createdReport report)
    (source : ¬ authorized report) :
    ∃ p, hidden p ∧ createdReport p ∧ ¬ authorized p := cassiodoruss_definition_of_prophecy_in_its_primary_sense_does_not_exhaust_every_scriptural_use_of_the_title hidden createdReport authorized report surprise creature source

/-- II-II.172.5, ad 2. Aquinas distinguishes imaginative images and sensible words from illumination of the understanding in prophecy proper. This is a distinction between the faculties and modes of receiving a report within his psychology. -/
theorem a_received_representation_can_communicate_a_report_while_leaving_divine_illumination_absent
    {C : Type}
    (image enlightened communicated : C → Prop)
    (content : C)
    (appearance : image content)
    (source : ¬ enlightened content)
    (communication : ∀ c, image c → communicated c) :
    ∃ c, communicated c ∧ ¬ enlightened c := the_absence_of_intellectual_illumination_does_not_exclude_communication_by_a_sensible_word_or_image image enlightened communicated content appearance source communication

/-- II-II.172.5, ad 3. Aquinas invokes Deuteronomy 18 against a prediction that fails. The account of qualified warnings in q.171 determines what was asserted before the truth test is applied. A false assertion is excluded from divine teaching, but a single truth can also be present in a mixed body of teaching. -/
theorem a_false_unconditional_prediction_fails_the_test_of_divine_speech_without_making_every_successful_prediction_divine
    {P G : Type}
    (prophetic taught trueOf : P → Prop)
    (ground : P → G)
    (firstTruth : G)
    (falseWord : P)
    (transmission : ∀ p, prophetic p → taught p)
    (source : ∀ p, taught p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p)
    (falsity : ¬ trueOf falseWord) :
    ¬ prophetic falseWord := Aquinas.NatureOfProphecy.a_false_enunciation_cannot_derive_from_the_first_truth_as_prophetic_teaching prophetic taught trueOf ground firstTruth transmission source veracity falseWord falsity

/-- II-II.172.6, arg. 1. Aquinas and Lombard I.46 c.7 quote the same gloss attributed to Ambrose on First Corinthians 12:3. Lombard distinguishes a true statement about theft from the forbidden deed. Aquinas’s earlier treatment of grace distinguishes divine motion in ordinary understanding from an added illumination. The two deductions block transferring an act’s fault to a truthful statement or making every speaker of truth specially inspired. -/
theorem the_spirits_relation_to_the_truth_of_an_assertion_is_distinct_from_divine_approval_of_the_deed_it_reports_or_special_inspiration_of_its_speaker
    {A S : Type}
    (theft : A)
    (report : S)
    (reports : S → A → Prop)
    (forbiddenAct : A → Prop)
    (trueOf forbiddenAssertion divineMotion specialLight : S → Prop)
    (reference : reports report theft)
    (theftProhibited : forbiddenAct theft)
    (truth : trueOf report)
    (truthful : ∀ s, trueOf s → ¬ forbiddenAssertion s)
    (firstCause : ∀ s, trueOf s → divineMotion s)
    (ordinary : ¬ specialLight report) :
    ¬ (∀ a s, forbiddenAct a → reports s a → forbiddenAssertion s) ∧ (trueOf report ∧ forbiddenAct theft) ∧ divineMotion report ∧ ¬ specialLight report := by
  have distinction := Lombard.the_prohibition_of_theft_cannot_be_transferred_to_the_truthful_assertion_that_it_occurs theft report reports forbiddenAct trueOf forbiddenAssertion reference theftProhibited truth truthful
  have motion := Aquinas.MoralNeedForGrace.divine_motion_and_further_illumination_have_different_scopes trueOf divineMotion specialLight report truth firstCause ordinary
  exact ⟨distinction.1,distinction.2,motion⟩

/-- II-II.172.6, arg. 2. The objector reads the lying spirit in First Kings as a strict opposite of the Spirit of truth. The affirmative counterexample is a misleading body of teaching containing a true assertion. Its mixture prevents the contrariety of sources from passing to every separate sentence. -/
theorem the_exclusion_of_falsehood_from_the_spirit_of_truth_does_not_make_every_sentence_of_a_deceptive_teacher_false
    {P : Type}
    (teaches trueOf : P → Prop)
    (accurate falsehood : P)
    (one : teaches accurate)
    (truth : trueOf accurate)
    (other : teaches falsehood)
    (falseWord : ¬ trueOf falsehood) :
    (∃ p, teaches p ∧ trueOf p) ∧ ¬ (∀ p, teaches p → trueOf p) := Aquinas.SourcesOfProphecy.truth_in_one_statement_does_not_establish_the_truth_of_a_whole_teaching teaches trueOf accurate falsehood one truth other falseWord

/-- II-II.172.6, arg. 3. John 8 assigns lying to the devil as what is his own. Aquinas distinguishes gifts of created nature from the disorder of a will. Lombard’s earlier privation account distinguishes a positive created nature from the loss of a due good and denies that God produces that fault as a nature. -/
theorem what_a_created_speaker_has_from_its_nature_and_the_fault_it_has_from_itself_have_distinct_origins
    {A : Type}
    (nature fault : A)
    (fromGod positive lacksGood : A → Prop)
    (creation : fromGod nature)
    (produces : ∀ a, fromGod a → positive a)
    (privation : lacksGood fault)
    (defect : ∀ a, lacksGood a → ¬ positive a) :
    nature ≠ fault ∧ ¬ fromGod fault := Lombard.a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator nature fault fromGod positive lacksGood creation produces privation defect

/-- II-II.172.6, s. c.. Numbers 22 supplies the person and Numbers 24 the oracle about a star from Jacob. In Aquinas’s reading God can address Balaam on this occasion. The speaker’s customary designation therefore fails to decide whether every statement spoken on every occasion is false. -/
theorem the_oracle_of_the_star_can_be_true_on_the_lips_of_the_same_balaam_whom_the_gloss_calls_a_diviner
    {P U : Type}
    (speaks : P → U → Prop)
    (classedAsDiviner : P → Prop)
    (trueOf : U → Prop)
    (balaam : P)
    (oracle : U)
    (gloss : classedAsDiviner balaam)
    (numbers : speaks balaam oracle ∧ trueOf oracle) :
    ¬ (∀ p u, classedAsDiviner p → speaks p u → ¬ trueOf u) := fun h => h _ _ gloss numbers.1 numbers.2

/-- II-II.172.6, ad 1. The reply names Balaam and mentions the Sibyls. A word granted for the hearers’ good can be put in the mouth of someone usually identified with another source. The counterexample concerns the source of a particular utterance and leaves its speaker’s ordinary conduct a separate matter. -/
theorem the_speaker_identified_as_a_diviner_can_receive_a_different_source_for_the_particular_oracle
    {P U : Type}
    (speaks : P → U → Prop)
    (ordinaryOffice : P → Prop)
    (divinelyGiven trueOf : U → Prop)
    (balaam : P)
    (oracle : U)
    (standing : ordinaryOffice balaam)
    (utterance : speaks balaam oracle)
    (event : divinelyGiven oracle)
    (veracity : ∀ u, divinelyGiven u → trueOf u) :
    divinelyGiven oracle ∧ ¬ (∀ p u, ordinaryOffice p → speaks p u → ¬ trueOf u) := ⟨event,the_oracle_of_the_star_can_be_true_on_the_lips_of_the_same_balaam_whom_the_gloss_calls_a_diviner speaks ordinaryOffice trueOf balaam oracle standing ⟨utterance,veracity _ event⟩⟩

/-- II-II.172.6, ad 2. Aquinas distinguishes two possibilities: the person may receive a true word from a different source, or a misleading source may itself sometimes give a true statement. The latter possibility is enough to defeat a universal denial of truth in that speech. -/
theorem one_source_being_always_true_is_consistent_with_another_speakers_teaching_containing_both_true_and_false_statements
    {P : Type}
    (teaches trueOf : P → Prop)
    (accurate falsehood : P)
    (granted : teaches accurate)
    (truth : trueOf accurate)
    (errorGiven : teaches falsehood)
    (error : ¬ trueOf falsehood) :
    (∃ p, teaches p ∧ trueOf p) ∧ ¬ (∀ p, teaches p → trueOf p) := the_exclusion_of_falsehood_from_the_spirit_of_truth_does_not_make_every_sentence_of_a_deceptive_teacher_false teaches trueOf accurate falsehood granted truth errorGiven error

/-- II-II.172.6, ad 3. The final reply distinguishes what the fallen spirit has from itself in fault from its created capacities, which Aquinas says it receives from God. This is the difference in grounds that prevents John 8 from implying that the speaker can say only falsehoods. -/
theorem a_created_capacity_to_know_truth_can_be_from_god_while_a_defect_in_its_use_is_not_a_positive_nature_made_by_god
    {A : Type}
    (capacity fault : A)
    (fromGod positive lacksGood : A → Prop)
    (created : fromGod capacity)
    (nature : ∀ a, fromGod a → positive a)
    (failed : lacksGood fault)
    (rule : ∀ a, lacksGood a → ¬ positive a) :
    capacity ≠ fault ∧ ¬ fromGod fault := what_a_created_speaker_has_from_its_nature_and_the_fault_it_has_from_itself_have_distinct_origins capacity fault fromGod positive lacksGood created nature failed rule

end Aquinas.TheProphetsOfficeTheSourceOfTruthAndTheSpeechOfBalaamDisputed
