import Scholasticism.Aquinas.DegreesOfProphecy
import Scholasticism.Aquinas.PredestinationAssentAndTheAngelicMessenger

namespace Aquinas.BodilyVisionInquiryAndAssentAtTheAnnunciation

/-- III.30.3, arg. 1. The objection ranks the angel perceived intellectually in substance above an assumed visible figure. To rule out the bodily mode as the fitting presentation requires making the ranking exclusive for a vision at which intellectual illumination also occurs. -/
theorem ranking_intellectual_above_bodily_vision_in_isolation_would_settle_the_case_only_if_the_message_used_one_mode_alone
    {M : Type}
    (best selected : M → Prop)
    (bodily : M)
    (inferiorAlone : ¬ best bodily)
    (onlyHighest : ∀ m, selected m → best m) :
    ¬ selected bodily := fun h => inferiorAlone (onlyHighest _ h)

/-- III.30.3, ad 1. Aquinas invokes Augustine’s account of prophecy with both a presentation and its understanding. Mary perceived an outward appearance and was intellectually illuminated. The reply distinguishes that combination from an intellectual vision of the angel’s essence, which he excludes for the wayfarer. -/
theorem combining_an_outward_appearance_with_inward_illumination_blocks_the_exclusive_choice_between_them
    {E : Type}
    (outward inward seesEssence : E → Prop)
    (encounter : E)
    (vision : outward encounter ∧ inward encounter)
    (wayfarer : ¬ seesEssence encounter) :
    (outward encounter ∧ inward encounter ∧ ¬ seesEssence encounter) ∧ ¬ (∀ e, outward e → ¬ inward e) := ⟨⟨vision.1,vision.2,wayfarer⟩,fun disjoint => disjoint _ vision.1 vision.2⟩

/-- III.30.3, arg. 2. Imagination is said to be higher than the exterior sense. The inference from Joseph’s dream to a superior form of announcement thus requires the excellence of each act to be determined solely by the rank of its faculty. -/
theorem josephs_dream_would_set_a_higher_standard_for_mary_only_if_ranks_of_faculties_fixed_ranks_of_appearances
    {M : Type}
    (higherFaculty betterEncounter : M → M → Prop)
    (dream sight : M)
    (faculties : higherFaculty dream sight)
    (transfer : ∀ a b, higherFaculty a b → betterEncounter a b) :
    betterEncounter dream sight := transfer _ _ faculties

/-- III.30.3, ad 2. Aquinas assigns special certainty to what is perceived by sense as a starting point of human knowledge. Holding what is conveyed fixed, a clearer presentation can better serve this end, by II–II.174.2. This reconstruction compares the modes for a given message; Joseph’s and Mary’s actual commissions differ in content. -/
theorem greater_sensory_certainty_can_favor_a_visible_appearance_even_when_imagination_is_called_the_higher_faculty
    {M P : Type}
    (manifests : M → P → Prop)
    (clearer better higherFaculty : M → M → Prop)
    (seen dream : M)
    (content : P)
    (first : manifests seen content)
    (second : manifests dream content)
    (source : clearer seen dream)
    (standard : ∀ a b p, manifests a p → manifests b p → clearer a b → better a b)
    (faculty : higherFaculty dream seen) :
    higherFaculty dream seen ∧ better seen dream := ⟨faculty,Aquinas.DegreesOfProphecy.when_the_truth_is_the_same_a_clearer_manifestation_better_attains_the_end manifests clearer better seen dream content first second source standard⟩

/-- III.30.3, arg. 3. The objection argues that an encounter which startles the recipient should have been withheld. To infer unsuitability one must count every such disturbance as harm decisive against the encounter. -/
theorem an_argument_from_initial_disturbance_excludes_an_appearance_only_if_every_such_disturbance_is_decisive_harm
    {E : Type}
    (startles unfitting : E → Prop)
    (scene : E)
    (report : startles scene)
    (decisive : ∀ e, startles e → unfitting e) :
    unfitting scene := decisive _ report

/-- III.30.3, ad 3. The reply adduces Abraham’s sleep in Genesis 15. His fear occurs also in an imaginative experience. Aquinas then cites the angel’s reassurance to Mary and Zechariah, distinguishing the first disturbance from its sequel. -/
theorem abrahams_fear_in_sleep_is_a_counterexample_to_locating_all_such_disturbance_in_bodily_appearances
    {E : Type}
    (startled bodily reassured : E → Prop)
    (abraham mary : E)
    (sleep : startled abraham ∧ ¬ bodily abraham)
    (luke : startled mary ∧ reassured mary) :
    (startled mary ∧ reassured mary) ∧ ¬ (∀ e, startled e → bodily e) := ⟨luke,fun rule => sleep.2 (rule _ sleep.1)⟩

/-- III.30.3, s. c.. The sermon transmitted under Augustine represents Mary as describing Gabriel’s face, dress and manner of approach. The inference reads these features as an outward appearance. It bears upon the mode depicted in the sermon. -/
theorem the_sermons_description_of_a_face_and_garment_supplies_evidence_for_a_visible_appearance
    {E : Type}
    (radiantFace visibleGarment outward : E → Prop)
    (vision : E)
    (description : radiantFace vision ∧ visibleGarment vision)
    (construal : ∀ e, radiantFace e → visibleGarment e → outward e) :
    outward vision := construal _ description.1 description.2

/-- III.30.4, arg. 1. Mary’s dignity as mother depends on the child. The objection concludes the child must be announced first. The conclusion needs a transfer from causal order to order of presentation. -/
theorem the_order_of_dependence_and_the_order_of_teaching_coincide_only_under_a_further_rule
    {P : Type}
    (causeOf taughtBefore : P → P → Prop)
    (child dignity : P)
    (basis : causeOf child dignity)
    (transfer : ∀ a b, causeOf a b → taughtBefore a b) :
    taughtBefore child dignity := transfer _ _ basis

/-- III.30.4, ad 1. Aquinas gives the humble listener’s wonder as the pedagogic reason for greeting her first. Applying the principal answer’s ordering of attention, instruction and assurance yields the earlier place of the greeting without reversing the causal dependence of her dignity. -/
theorem attention_aroused_by_the_greeting_can_precede_the_assurance_even_though_the_dignity_praised_depends_on_the_child
    {E : Type}
    (greeting instruction assurance : E)
    (before : E → E → Prop)
    (arousesWonder : E → Prop)
    (salutation : arousesWonder greeting)
    (teaching : before greeting instruction)
    (assent : before instruction assurance)
    (order : ∀ a b c, before a b → before b c → before a c) :
    arousesWonder greeting ∧ before greeting assurance := ⟨salutation,Aquinas.Tertia.the_order_of_the_announcement_prepares_the_final_assent E greeting instruction assurance before teaching assent order⟩

/-- III.30.4, arg. 2. The objection requires proof in advance whenever there is doubt and hears Mary’s question as doubt of the promised fact. Thus the conclusion depends on how the question is read. -/
theorem the_demand_to_give_proof_before_the_message_turns_on_treating_marys_question_as_disbelief
    {Q : Type}
    (asksHow disbelieves needsProofFirst : Q → Prop)
    (question : Q)
    (luke : asksHow question)
    (reading : ∀ q, asksHow q → disbelieves q)
    (method : ∀ q, disbelieves q → needsProofFirst q) :
    needsProofFirst question := method _ (reading _ luke)

/-- III.30.4, ad 2. Ambrose distinguishes Mary’s question about how the promise will be realized from Zechariah’s request for evidence by which he may know. The work Aquinas cites as Augustine is Ambrosiaster’s Questions, q.51. Aquinas reconciles its language of doubt by reading it as wonder at the manner. -/
theorem inquiry_into_the_manner_of_a_promised_event_can_coexist_with_assent_to_its_occurrence
    {Q : Type}
    (asksHow accepts disbelieves : Q → Prop)
    (mary : Q)
    (luke : asksHow mary)
    (ambrose : accepts mary)
    (contrary : ∀ q, accepts q → ¬ disbelieves q) :
    (asksHow mary ∧ accepts mary) ∧ ¬ (∀ q, asksHow q → disbelieves q) := ⟨⟨luke,ambrose⟩,fun all => contrary _ ambrose (all _ luke)⟩

/-- III.30.4, arg. 3. The objection distinguishes the conception of Elizabeth in old age from the virginal conception. A logical countermodel to the bare inference leaves the first affirmed and the second undecided. No claim about what actually happened is made by that countermodel. -/
theorem an_example_of_a_lesser_extraordinary_birth_does_not_deductively_establish_every_greater_case
    {E : Type}
    (smaller greater : E → Prop)
    (alternative : E)
    (logicalCase : smaller alternative ∧ ¬ greater alternative) :
    ¬ (∀ e, smaller e → greater e) := fun all => logicalCase.2 (all _ logicalCase.1)

/-- III.30.4, ad 3. Aquinas distinguishes the figurative example from the effective reason in the promise. Elizabeth’s conception is evidence within the narrative for the sign given; the possibility of the greater act comes from the divine power invoked. The power argument establishes possibility, without making the earlier sign a sufficient demonstration of the actual event. -/
theorem elizabeths_conception_can_serve_as_a_figure_while_the_argument_for_possibility_uses_divine_power
    {E : Type}
    (occurred servesAsFigure withinPower possible : E → Prop)
    (elizabeth mary : E)
    (history : occurred elizabeth)
    (typology : ∀ e, occurred e → servesAsFigure e)
    (divine : withinPower mary)
    (power : ∀ e, withinPower e → possible e) :
    servesAsFigure elizabeth ∧ possible mary := ⟨typology _ history,power _ divine⟩

/-- III.30.4, s. c.. Romans 13 provides the general interpretive rule concerning order in what comes from God. Luke supplies the application through Gabriel’s mission. Aquinas uses the conjunction to characterize the event as ordered. -/
theorem the_authority_from_romans_applies_to_the_annunciation_through_lukes_report_of_divine_sending
    {E : Type}
    (divineMission ordered : E → Prop)
    (embassy : E)
    (luke : divineMission embassy)
    (romans : ∀ e, divineMission e → ordered e) :
    ordered embassy := romans _ luke

end Aquinas.BodilyVisionInquiryAndAssentAtTheAnnunciation
