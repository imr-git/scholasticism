import Scholasticism.Aquinas.FromTheHiddenWordToVoluntaryAddress

namespace Aquinas.Prima

/-- ST I. 107.2, arg. 1 Three readings in the Pauline gloss. -/
theorem the_glosss_example_of_a_superior_announcing_the_divine_will_does_not_identify_every_angelic_utterance_as_such_an_announcement
    (Message : Type)
    (divineReport request : Message)
    (speech illuminates : Message → Prop)
    (report : speech divineReport ∧ illuminates divineReport)
    (appeal : speech request ∧ ¬ illuminates request)
    : divineReport ≠ request ∧ (∃ m, speech m ∧ illuminates m) ∧ ¬ (∀ m, speech m → illuminates m) := by
  exact ⟨fun e => appeal.2 (e ▸ report.2),⟨divineReport,report⟩,fun all => appeal.2 (all _ appeal.1)⟩

/-- ST I. 107.2, arg. 2 The common term manifestation. -/
theorem a_feature_shared_by_illumination_and_speech_does_not_suffice_to_identify_their_extensions
    (Act : Type)
    (teaching asking : Act)
    (manifests firstTruth enlightens : Act → Prop)
    (common : manifests teaching ∧ manifests asking)
    (grounds : firstTruth teaching ∧ ¬ firstTruth asking)
    (rule : ∀ x, enlightens x → firstTruth x)
    : (manifests asking ∧ ¬ enlightens asking) ∧ ¬ (∀ x, manifests x → enlightens x) := by
  have n := fun h => grounds.2 (rule _ h)
  exact ⟨⟨common.2,n⟩,fun all => n (all _ common.2)⟩

/-- ST I. 107.2, arg. 3 Gregory on the descent at Babel. -/
theorem gregorys_account_of_god_showing_the_angels_what_they_should_do_establishes_no_universal_rule_about_created_speakers
    (Agent Utterance : Type)
    (god angel : Agent)
    (command appeal : Utterance)
    (speaks instructs : Agent → Utterance → Prop)
    (orders : speaks god command)
    (divine : ∀ w, speaks god w → instructs god w)
    (request : speaks angel appeal ∧ ¬ instructs angel appeal)
    : instructs god command ∧ god ≠ angel ∧ ¬ (∀ a w, speaks a w → instructs a w) := by
  exact ⟨divine _ orders,fun e => request.2 ((e ▸ divine) _ request.1),fun all => request.2 (all _ _ request.1)⟩

/-- ST I. 107.2, s. c. Who is this king?. -/
theorem a_lower_angel_asking_the_identity_of_the_king_of_glory_speaks_upward_without_teaching_the_answer
    (Angel Truth : Type)
    (pupil teacher : Angel)
    (identity : Truth)
    (asks speaks instructs : Angel → Angel → Truth → Prop)
    (knows : Angel → Truth → Prop)
    (question : asks pupil teacher identity)
    (expression : ∀ a b t, asks a b t → speaks a b t)
    (seeker : ¬ knows pupil identity)
    (teaching : ∀ a b t, instructs a b t → knows a t)
    : speaks pupil teacher identity ∧ ¬ instructs pupil teacher identity ∧ ¬ (∀ a b t, speaks a b t → instructs a b t) := by
  have h := expression _ _ _ question
  have n := fun k => seeker (teaching pupil teacher identity k)
  exact ⟨h,n,fun all => n (all _ _ _ h)⟩

/-- ST I. 107.2, co. Two sources of what is said. -/
theorem a_lower_speaker_is_first_concerning_its_own_intention_without_becoming_superior_in_the_order_of_intelligible_truth
    (Angel Content : Type)
    (lower higher : Angel)
    (intention : Content)
    (discloses speaks enlightens : Angel → Angel → Content → Prop)
    (below : Angel → Angel → Prop)
    (rank : below lower higher)
    (privatePurpose : discloses lower higher intention)
    (expression : ∀ a b c, discloses a b c → speaks a b c)
    (law : ∀ a b c, below a b → ¬ enlightens a b c)
    : (speaks lower higher intention ∧ ¬ enlightens lower higher intention) ∧ ¬ (∀ a b c, speaks a b c → enlightens a b c) := by
  have p := a_lower_angel_can_disclose_its_will_to_a_superior Angel Content lower higher intention discloses speaks enlightens below rank privatePurpose expression law
  exact ⟨p,fun all => p.2 (all _ _ _ p.1)⟩

/-- ST I. 107.2, co. Two examples of a communicated thought. -/
theorem the_truth_that_man_is_an_animal_and_the_disclosure_that_i_wish_to_learn_have_different_explanatory_grounds
    (Content : Type)
    (truth request : Content)
    (groundedInThing groundedInChoice trueReport : Content → Prop)
    (objective : groundedInThing truth ∧ trueReport truth)
    (voluntary : groundedInChoice request ∧ trueReport request)
    (qualification : ¬ groundedInThing request)
    : (trueReport truth ∧ trueReport request) ∧ truth ≠ request ∧ ¬ (∀ t, trueReport t → groundedInThing t) := by
  exact ⟨⟨objective.2,voluntary.2⟩,fun e => qualification (e ▸ objective.1),fun all => qualification (all _ voluntary.2)⟩

/-- ST I. 107.2, co. Michael’s purpose concerning Martin. -/
theorem cajetans_example_of_michael_and_martin_keeps_the_proposition_fixed_while_changing_the_ground_on_which_it_is_announced
    (Report Content : Type)
    (divine personal : Report)
    (meaning : Report → Content)
    (firstRule revealsWish informative strengthens : Report → Prop)
    (same : meaning divine = meaning personal)
    (mode : firstRule divine ∧ ¬ firstRule personal)
    (subject : revealsWish personal)
    (news : ∀ r, revealsWish r → informative r)
    (limit : ¬ strengthens personal)
    : (meaning divine = meaning personal ∧ divine ≠ personal) ∧ (informative personal ∧ ¬ strengthens personal) ∧ ¬ (∀ a b, meaning a = meaning b → (firstRule a ↔ firstRule b)) := by
  exact ⟨⟨same,fun e => mode.2 (e ▸ mode.1)⟩,⟨news _ subject,limit⟩,fun all => mode.2 ((all _ _ same).mp mode.1)⟩

/-- ST I. 107.2, ad 1 The combined reply to the first two objections. -/
theorem the_same_private_request_answers_both_the_argument_from_the_gloss_and_the_argument_from_a_common_definition
    (Angel : Type)
    (pupil teacher : Angel)
    (higher speaks enlightens : Angel → Angel → Prop)
    (rank : higher teacher pupil ∧ ¬ higher pupil teacher)
    (lesson : enlightens teacher pupil)
    (communication : ∀ a b, enlightens a b → speaks a b)
    (question : speaks pupil teacher ∧ ¬ enlightens pupil teacher)
    : speaks teacher pupil ∧ ¬ (∀ a b, speaks a b → higher a b) ∧ ¬ (∀ a b, speaks a b → enlightens a b) := by
  exact ⟨communication _ _ lesson,fun all => rank.2 (all _ _ question.1),fun all => question.2 (all _ _ question.1)⟩

/-- ST I. 107.2, ad 3 The divine will as a rule of truth. -/
theorem the_authority_of_the_divine_will_to_settle_a_question_of_truth_does_not_pass_to_an_angel_by_the_fact_that_both_can_speak
    (Agent : Type)
    (god angel : Agent)
    (speaking rulesTruth : Agent → Prop)
    (divine : speaking god ∧ rulesTruth god)
    (created : speaking angel ∧ ¬ rulesTruth angel)
    : (speaking god ∧ speaking angel) ∧ god ≠ angel ∧ ¬ (∀ a, speaking a → rulesTruth a) := by
  exact ⟨⟨divine.1,created.1⟩,fun e => created.2 (e ▸ divine.2),fun all => created.2 (all _ created.1)⟩

end Aquinas.Prima
