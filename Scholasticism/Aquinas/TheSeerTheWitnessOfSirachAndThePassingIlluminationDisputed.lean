import Scholasticism.Aquinas.NatureOfProphecy
import Scholasticism.Lombard.PerseveranceAndDivineLoveArguments
import Scholasticism.Aquinas.TheCommandmentAgainstCovetingAndTheOrderOfTheFirstPreceptsDisputed

namespace Aquinas.TheSeerTheWitnessOfSirachAndThePassingIlluminationDisputed

/-- II-II.171.1, arg. 1. Aquinas cites Joseph as prophesying after death. The Latin Bible retains the additional clause whereas the printed Greek and NABRE lack it. A finite witness table keeps the shared posthumous example of Elisha separate from the edition-dependent Joseph example. -/
inductive SirachWitness where
  | summaLatin
  | novaVulgata
  | printedGreek

inductive PersonInSirach where
  | elisha
  | joseph

def attributesPosthumousProphecy : SirachWitness → PersonInSirach → Prop
  | .printedGreek, .joseph => False
  | _, _ => True

theorem the_joseph_witness_in_sirach_varies_by_text_while_the_posthumous_sign_of_elisha_remains_available_to_the_objection :
    (∀ w, attributesPosthumousProphecy w .elisha) ∧
    attributesPosthumousProphecy .summaLatin .joseph ∧
    attributesPosthumousProphecy .novaVulgata .joseph ∧
    ¬ attributesPosthumousProphecy .printedGreek .joseph := by
  refine ⟨?_,trivial,trivial,fun h => h⟩
  intro w
  cases w <;> trivial

/-- II-II.171.1, arg. 2. Paul describes the prophet as speaking for others’ edification. The objection distinguishes utterance and knowledge, and needs a further argument to exclude knowledge from what the speaker presupposes. A disclosed content can be reported to hearers without equating disclosure and utterance. -/
theorem the_speaker_can_communicate_to_hearers_a_truth_that_is_prior_to_its_utterance
    {U P : Type}
    (announces : U → P → Prop)
    (disclosed : P → Prop)
    (speech : U)
    (content : P)
    (uttered : announces speech content)
    (origin : ∀ p, announces speech p → disclosed p) :
    ∃ p, announces speech p ∧ disclosed p := ⟨content,uttered,origin _ uttered⟩

/-- II-II.171.1, arg. 3. The objection reads Hosea’s description of a foolish prophet as a counterexample to a cognitive perfection. It must identify the person bearing that title with one whose message genuinely comes from God. Jeremiah and Ezekiel supply the relevant source distinction. -/
theorem calling_a_person_a_prophet_does_not_establish_that_the_speech_attributed_to_him_is_divinely_sourced
    {P : Type}
    (calledProphet followsOwnVision genuine : P → Prop)
    (claimant : P)
    (title : calledProphet claimant)
    (source : followsOwnVision claimant)
    (criterion : ∀ p, genuine p → ¬ followsOwnVision p) :
    ¬ (∀ p, calledProphet p → genuine p) := fun h => criterion _ (h _ title) source

/-- II-II.171.1, arg. 4. The objection treats motion of the affections and cognition of revealed truth as rival descriptions. A preparatory motion of attention and the subsequent reception of a message can have a common subject while differing in their role. -/
theorem an_inspiration_that_moves_attention_and_a_revelation_that_makes_a_truth_known_play_distinct_roles
    {S : Type}
    (prepares completes : S → Prop)
    (motion reception : S)
    (raiseMind : prepares motion ∧ ¬ completes motion)
    (apprehend : completes reception) :
    motion ≠ reception ∧ (∃ s, completes s) := ⟨fun h => raiseMind.2 (h ▸ apprehend),⟨reception,apprehend⟩⟩

/-- II-II.171.1, s. c.. First Samuel 9:9 identifies a person now called a prophet with one formerly called a seer. Aquinas associates seeing in this use with cognition. The proof keeps the historical change of title separate from the inference about the capacity. -/
theorem the_former_name_seer_in_first_samuel_attaches_a_cognitive_description_to_the_person_called_prophet
    {P : Type}
    (prophet formerlySeer cognitive : P → Prop)
    (person : P)
    (presentTitle : prophet person)
    (naming : ∀ p, prophet p → formerlySeer p)
    (interpretation : ∀ p, formerlySeer p → cognitive p) :
    ∃ p, prophet p ∧ cognitive p := ⟨person,presentTitle,interpretation _ (naming _ presentTitle)⟩

/-- II-II.171.1, ad 1. Aquinas assigns the examples from Sirach to the third aspect of prophecy, the confirmatory sign. The relation of evidence to announcement and disclosed truth gives no cognition to the physical sign. The objection concerns precisely this difference. -/
theorem the_body_that_confirms_an_announcement_need_not_itself_be_the_knower_of_its_content
    {S U P : Type}
    (confirms : S → U → Prop)
    (announces : U → P → Prop)
    (disclosed : P → Prop)
    (cognizes : S → Prop)
    (sign : S)
    (utterance : U)
    (truth : P)
    (evidence : confirms sign utterance)
    (content : announces utterance truth)
    (source : ∀ p, announces utterance p → disclosed p)
    (remains : ¬ cognizes sign) :
    (∃ u, confirms sign u ∧ announces u truth ∧ disclosed truth) ∧ ¬ cognizes sign := ⟨Aquinas.NatureOfProphecy.a_confirming_sign_supports_an_announcement_of_something_known confirms announces disclosed sign utterance truth evidence content source,remains⟩

/-- II-II.171.1, ad 2. The reply assigns First Corinthians 14 to the communicative aspect of prophecy. When the utterance communicates a truth already disclosed, the text can describe what a prophet does for others while leaving room for the cognitive priority. -/
theorem pauls_description_of_what_a_prophet_says_concerns_the_announcement_of_the_content_received
    {U P : Type}
    (announces : U → P → Prop)
    (disclosed : P → Prop)
    (word : U)
    (truth : P)
    (message : announces word truth)
    (source : ∀ p, announces word p → disclosed p) :
    ∃ p, announces word p ∧ disclosed p := the_speaker_can_communicate_to_hearers_a_truth_that_is_prior_to_its_utterance announces disclosed word truth message source

/-- II-II.171.1, ad 3. Jeremiah 23 and Ezekiel 13 describe speakers following their own visions. Aquinas reads the foolish prophets mentioned by Hosea as claimants of this kind. His inference needs a distinction between the title and a divine source, irrespective of the speaker’s psychological condition. -/
theorem the_false_prophets_in_jeremiah_and_ezekiel_supply_the_distinction_needed_to_read_hosea
    {P : Type}
    (calledProphet ownVision genuine : P → Prop)
    (claimant : P)
    (title : calledProphet claimant)
    (source : ownVision claimant)
    (criterion : ∀ p, genuine p → ¬ ownVision p) :
    ¬ (∀ p, calledProphet p → genuine p) := calling_a_person_a_prophet_does_not_establish_that_the_speech_attributed_to_him_is_divinely_sourced calledProphet ownVision genuine claimant title source criterion

/-- II-II.171.1, ad 4. Aquinas follows the sequence in Ezekiel 2. The Spirit first raises Ezekiel and then Ezekiel hears. Job supplies the contrast between the source of understanding and the removal of obscurity. An event preparing the reception can be distinct from the reception that completes it. -/
theorem ezekiels_being_raised_and_his_hearing_distinguish_the_motion_of_inspiration_from_the_reception_it_enables
    {S : Type}
    (prepares completes : S → Prop)
    (raising hearing : S)
    (spirit : prepares raising ∧ ¬ completes raising)
    (words : completes hearing) :
    raising ≠ hearing ∧ (∃ s, completes s) := an_inspiration_that_moves_attention_and_a_revelation_that_makes_a_truth_known_play_distinct_roles prepares completes raising hearing spirit words

/-- II-II.171.2, arg. 1. The objector eliminates power and appetite’s passion from Aristotle’s threefold division. Aquinas restricts that division to principles of moral action. The argument by elimination therefore requires an additional domain premise. -/
theorem aristotles_trichotomy_yields_a_habit_only_if_the_prophetic_episode_is_in_its_domain
    {A : Type}
    (moralPrinciple power passion habit : A → Prop)
    (episode : A)
    (division : ∀ a, moralPrinciple a → power a ∨ passion a ∨ habit a)
    (excluded : ¬ power episode ∧ ¬ passion episode) :
    moralPrinciple episode → habit episode := fun h => (division _ h).elim (fun hp => False.elim (excluded.1 hp)) (fun hp => hp.elim (fun x => False.elim (excluded.2 x)) id)

/-- II-II.171.2, arg. 2. The objection appeals to the sleeping prophet, whose actual cognition is interrupted. A continuing commission explains a title that is present even when the corresponding operation is unavailable. One cannot infer from the enduring title that current illumination is permanent. -/
theorem the_title_of_a_sleeping_prophet_does_not_settle_the_continued_availability_of_the_light
    {T : Type}
    (calledProphet illuminated : T → Prop)
    (waking sleeping : T)
    (before : calledProphet waking ∧ illuminated waking)
    (later : calledProphet sleeping ∧ ¬ illuminated sleeping) :
    (∃ t, calledProphet t ∧ illuminated t) ∧ ¬ (∀ t, calledProphet t → illuminated t) := ⟨⟨waking,before⟩,fun h => later.2 (h _ later.1)⟩

/-- II-II.171.2, arg. 3. The objector transfers what was proved about habitual grace to the freely given gift of prophecy. The earlier case of intermittent illumination excludes a standing capacity under the particular necessary condition that it be available throughout. -/
theorem placing_prophecy_and_habitual_grace_under_gift_does_not_make_every_gracious_gift_permanent
    {T : Type}
    (illuminated : T → Prop)
    (abiding : Prop)
    (presence absence : T)
    (first : illuminated presence)
    (later : ¬ illuminated absence)
    (persistence : abiding → ∀ t, illuminated t) :
    (∃ t, illuminated t) ∧ ¬ abiding := Aquinas.NatureOfProphecy.intermittent_illumination_fails_the_condition_for_a_standing_habit illuminated abiding presence absence first later persistence

/-- II-II.171.2, s. c.. The commentary on Second Kings recounts Elisha waiting when Jehoshaphat asks him to speak. A requested occasion on which he lacks the prophetic light defeats the relevant criterion of a habit usable at will. The argument concerns episodes of availability, without making music sufficient for revelation. -/
theorem elishas_waiting_for_illumination_denies_availability_of_prophecy_at_every_requested_moment
    {T : Type}
    (requested available : T → Prop)
    (atWill : Prop)
    (inquiry : T)
    (king : requested inquiry)
    (delay : ¬ available inquiry)
    (criterion : atWill → ∀ t, requested t → available t) :
    ¬ atWill ∧ ¬ (∀ t, requested t → available t) := ⟨fun h => delay (criterion h _ king),fun h => delay (h _ king)⟩

/-- II-II.171.2, ad 1. The reply distinguishes receiving an intellectual determination from suffering a passion of the appetite. Prophetic illumination gives a case of receptivity for which Aristotle’s moral trichotomy, in its narrow scope, need not provide the complete analysis. -/
theorem the_intellect_receives_a_light_in_a_broader_sense_of_passion_than_appetitive_emotion
    {A : Type}
    (receives appetitive : A → Prop)
    (illumination : A)
    (patient : receives illumination)
    (cognition : ¬ appetitive illumination) :
    ¬ (∀ a, receives a → appetitive a) := fun h => cognition (h _ patient)

/-- II-II.171.2, ad 2. Aquinas compares renewed devotion and cites Jeremiah’s appointment to the nations. The continuing title can attach to the divine commission, while past illumination can leave a readiness for renewal. Neither requires current reception of the light. -/
theorem an_aptitude_for_a_new_illumination_and_a_prophets_commission_can_remain_after_an_episode
    {T : Type}
    (appointed apt illuminated titled : T → Prop)
    (later : T)
    (vocation : appointed later)
    (aptitude : apt later)
    (interruption : ¬ illuminated later)
    (usage : ∀ t, appointed t → titled t) :
    (titled later ∧ apt later ∧ ¬ illuminated later) ∧ ¬ (∀ t, titled t → illuminated t) := ⟨⟨usage _ vocation,aptitude,interruption⟩,fun h => interruption (h _ (usage _ vocation))⟩

/-- II-II.171.2, ad 3. Aquinas distinguishes grace elevating the substance of an act from grace elevating its manner. Lombard’s texts from Bede and Gregory distinguish charity in a saint while an outward sign is withdrawn, and his account of Saul permits a sign without a just life. These witnesses prevent an identification of prophecy and habitual charity. Their logical distinction does not itself prove Aquinas’s account of their different modes. -/
theorem bede_and_gregorys_case_of_an_intermittent_sign_distinguishes_prophetic_power_from_living_in_charity
    {P : Type}
    (saul saint : P)
    (prophesies unjust livesInCharity : P → Prop)
    (saulSign : prophesies saul)
    (pursuit : unjust saul)
    (opposition : ∀ p, unjust p → ¬ livesInCharity p)
    (charity : livesInCharity saint)
    (interval : ¬ prophesies saint) :
    ¬ (∀ p, prophesies p → livesInCharity p) ∧ ¬ (∀ p, livesInCharity p → prophesies p) := (Lombard.neither_prophetic_power_nor_the_absence_of_an_outward_sign_settles_whether_charity_is_present saul saint prophesies unjust livesInCharity saulSign pursuit opposition charity interval).2.2

/-- II-II.171.3, arg. 1. The objection interprets Cassiodorus’s term event as a future contingency. The present thoughts of a hearer in First Corinthians provide a possible disclosed object that lacks the proposed time determination. -/
theorem the_name_of_an_event_in_cassiodoruss_definition_does_not_delimit_all_that_may_be_disclosed
    {P : Type}
    (present accessible revealed future : P → Prop)
    (thought : P)
    (now : present thought)
    (times : ∀ p, present p → ¬ future p)
    (source : accessible thought)
    (reach : ∀ p, accessible p → revealed p) :
    ¬ (∀ p, revealed p → future p) := Aquinas.NatureOfProphecy.a_hidden_present_truth_can_fall_under_prophetic_disclosure present accessible revealed future thought now times source reach

/-- II-II.171.3, arg. 2. The objector treats prophecy, faith, knowledge, wisdom and discerning spirits as having exclusive subject matters. Aquinas distinguishes a truth understood by its recipient from one believed on the testimony of another. A common proposition can stand in both relations to different hearers. -/
theorem pauls_distinction_of_gifts_need_not_exclude_different_modes_of_receiving_the_same_subject_matter
    {P C : Type}
    (understands assents : P → C → Prop)
    (seer believer : P)
    (truth : C)
    (vision : understands seer truth)
    (faith : assents believer truth ∧ ¬ understands believer truth) :
    (∃ p q c, understands p c ∧ assents q c) ∧ believer ≠ seer := ⟨⟨seer,believer,truth,vision,faith.1⟩,fun h => faith.2 (h ▸ vision)⟩

/-- II-II.171.3, arg. 3. The objection moves from differences in past, present and future content to distinct kinds of prophetic knowing. The argument needs a distinction in the formal ground. Two items of different material kinds can be disclosed through one light. -/
theorem different_objects_of_disclosure_do_not_necessarily_have_different_sources_of_illumination
    {C K L : Type}
    (kind : C → K)
    (light : C → L)
    (past future : C)
    (source : L)
    (diversity : kind past ≠ kind future)
    (common : light past = source ∧ light future = source) :
    kind past ≠ kind future ∧ light past = light future := ⟨diversity,common.1.trans common.2.symm⟩

/-- II-II.171.3, s. c.. Gregory assigns the birth announced in Isaiah to the future, Genesis 1 to the past, and the hearer’s hidden thoughts in First Corinthians 14 to the present. The present example suffices to disprove the restriction to future subjects, while the three instances exhibit his classification. -/
theorem gregorys_three_scriptural_times_include_a_present_disclosure_of_the_hearers_hidden_thoughts
    {C : Type}
    (past present future disclosed : C → Prop)
    (creation heart birth : C)
    (genesis : past creation ∧ disclosed creation)
    (paul : present heart ∧ disclosed heart)
    (isaiah : future birth ∧ disclosed birth)
    (contrast : ∀ c, present c → ¬ future c) :
    (∃ c, past c ∧ disclosed c) ∧ (∃ c, future c ∧ disclosed c) ∧ ¬ (∀ c, disclosed c → future c) := ⟨⟨creation,genesis⟩,⟨birth,isaiah⟩,fun h => contrast _ paul.1 (h _ paul.2)⟩

/-- II-II.171.3, ad 1. Aquinas lets the name apply most properly to contingencies beyond human foresight. His restriction concerns that strongest or most characteristic use. The present case in Gregory excludes any universal restriction on the domain of revelation. -/
theorem the_most_characteristic_use_of_the_name_prophecy_leaves_other_disclosed_truths_in_view
    {P : Type}
    (present accessible revealed future : P → Prop)
    (thought : P)
    (now : present thought)
    (times : ∀ p, present p → ¬ future p)
    (source : accessible thought)
    (reach : ∀ p, accessible p → revealed p) :
    ¬ (∀ p, revealed p → future p) := the_name_of_an_event_in_cassiodoruss_definition_does_not_delimit_all_that_may_be_disclosed present accessible revealed future thought now times source reach

/-- II-II.171.3, ad 2. Aquinas distinguishes the access of a prophet receiving a truth from the certainty with which another assents on testimony. His reply also grants elevated illumination concerning subjects naturally accessible to wisdom or knowledge. The first distinction permits two gifts to bear on one proposition. -/
theorem a_believer_can_assent_to_what_another_knows_by_disclosure_without_sharing_the_others_act_of_knowledge
    {P C : Type}
    (understands assents : P → C → Prop)
    (seer believer : P)
    (truth : C)
    (revelation : understands seer truth)
    (testimony : assents believer truth ∧ ¬ understands believer truth) :
    (∃ p q c, understands p c ∧ assents q c) ∧ believer ≠ seer := pauls_distinction_of_gifts_need_not_exclude_different_modes_of_receiving_the_same_subject_matter understands assents seer believer truth revelation testimony

/-- II-II.171.3, ad 3. The reply gives divine light as the formal ground of unity. If the kind of knowing is determined by its light, material diversity leaves the kind unchanged. This is the missing formal criterion in the objection. -/
theorem a_single_formal_light_can_ground_the_same_kind_of_prophetic_cognition_of_diverse_material_objects
    {C K L S : Type}
    (material : C → K)
    (light : C → L)
    (speciesOf : L → S)
    (past future : C)
    (source : L)
    (different : material past ≠ material future)
    (shared : light past = source ∧ light future = source) :
    material past ≠ material future ∧ speciesOf (light past) = speciesOf (light future) := by
  have ground := different_objects_of_disclosure_do_not_necessarily_have_different_sources_of_illumination material light past future source different shared
  exact ⟨ground.1,congrArg speciesOf ground.2⟩

end Aquinas.TheSeerTheWitnessOfSirachAndThePassingIlluminationDisputed
