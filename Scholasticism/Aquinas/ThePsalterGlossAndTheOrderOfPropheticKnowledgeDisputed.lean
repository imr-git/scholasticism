import Scholasticism.Aquinas.DegreesOfProphecy
import Scholasticism.Aquinas.TheMirrorTheDreamerTheInterpreterAndTheSayingOfCaiaphasDisputed

namespace Aquinas.ThePsalterGlossAndTheOrderOfPropheticKnowledgeDisputed

inductive PropheticMode where
  | ecstasy | vision | dream | cloud | voice | parable | fullness
  deriving DecidableEq

inductive Faculty where
  | senses | imagination | intellect
  deriving DecidableEq

def facultyOf : PropheticMode → Faculty
  | .ecstasy | .vision | .dream => .imagination
  | .cloud | .voice | .parable => .senses
  | .fullness => .intellect

/-- II-II.174.1, arg. 1. The Isaiah gloss calls every prophet a reader in the book of foreknowledge. The Matthew gloss counts foreknowledge as a part. With the broader predicate defined by knowledge of the event or of the order of causes, a disclosure concerning the latter alone belongs to the whole without belonging to the first part. -/
theorem knowing_every_future_broadly_can_include_a_warning_without_making_it_foreknowledge_in_the_strict_sense
    {M : Type}
    (broad asEvent inCauses : M → Prop)
    (threat : M)
    (division : ∀ x, broad x ↔ asEvent x ∨ inCauses x)
    (warning : inCauses threat)
    (condition : ¬ asEvent threat) :
    broad threat ∧ ¬ (∀ x, broad x → asEvent x) := ⟨(division _).2 (Or.inr warning),fun h => condition (h _ ((division _).2 (Or.inr warning)))⟩

/-- II-II.174.1, arg. 2. Jeremiah 18 sets a promise to build alongside a threat to uproot. In a two-state reading the threatened loss follows persistence and the promised benefit follows fidelity. The alternative course defeats each unconditional prediction. The construction makes no claim about how often a benefit is withdrawn. -/
theorem jeremiahs_two_conditional_declarations_can_change_the_announced_outcome_in_opposite_directions
:
    ∃ loss benefit : Bool → Bool,
      (∀ persists, persists = true → loss persists = true) ∧
      (∀ faithful, faithful = true → benefit faithful = true) ∧
      ¬ (∀ persists, loss persists = true) ∧ ¬ (∀ faithful, benefit faithful = true) := by
  obtain ⟨outcome, conditional, counter⟩ := Aquinas.DegreesOfProphecy.a_true_conditional_warning_need_not_be_an_unconditional_forecast
  exact ⟨outcome,outcome,conditional,conditional,counter,counter⟩

/-- II-II.174.1, arg. 3. Isidore adduces seven kinds of prophetic reception and three faculties. Aquinas assigns dream, waking vision, and ecstasy to the imagination, cloud, audible voice, and spoken parable to the senses, and fullness of the Spirit to intellectual illumination. All three faculties occur. Distinct modes can belong to one faculty. -/
theorem isidores_seven_modes_cover_three_faculties_without_distinguishing_every_mode_by_faculty
:
    (∀ f : Faculty, ∃ m : PropheticMode, facultyOf m = f) ∧
      ∃ a b : PropheticMode, a ≠ b ∧ facultyOf a = facultyOf b := by
  constructor
  · intro f
    cases f with
    | senses => exact ⟨.cloud,rfl⟩
    | imagination => exact ⟨.dream,rfl⟩
    | intellect => exact ⟨.fullness,rfl⟩
  · exact ⟨.dream,.ecstasy,by decide,rfl⟩

/-- II-II.174.1, s. c.. The counter cites the authority of the Matthew gloss, said to be Jerome’s. Its division distinguishes an event effected by God without human decision from an event involving human choice. If some disclosable good is effected without our choice and all instances of the second class involve choice, the first instance falls outside the second class. The attribution is textual evidence, not a premise settling authorship. -/
theorem attributing_the_matthew_gloss_to_jerome_does_not_equate_distinct_predicates_in_its_division
    {E : Type}
    (predestined mixed humanChoice : E → Prop)
    (birth : E)
    (incarnation : predestined birth ∧ ¬ humanChoice birth)
    (meaning : ∀ e, mixed e → humanChoice e) :
    ∃ e, predestined e ∧ ¬ mixed e := ⟨birth,incarnation.1,fun h => incarnation.2 (meaning _ h)⟩

/-- II-II.174.1, ad 1. The reply distinguishes foreknowledge of the future as it is in itself and the wider sense also covering the order of causes. The distinction supplies the two readings needed for the first objection. -/
theorem foreknowledge_in_the_broad_sense_does_not_collapse_the_distinction_of_event_and_causal_order
    {M : Type}
    (broad inItself causal : M → Prop)
    (threat : M)
    (account : ∀ x, broad x ↔ inItself x ∨ causal x)
    (knowledgeOfCauses : causal threat)
    (qualification : ¬ inItself threat) :
    broad threat ∧ ¬ (∀ x, broad x → inItself x) := knowing_every_future_broadly_can_include_a_warning_without_making_it_foreknowledge_in_the_strict_sense broad inItself causal threat account knowledgeOfCauses qualification

/-- II-II.174.1, ad 2. Aquinas groups threat and promise by the same rule of truth, reserving his explanation of the name for a further claim about divine mercy. Reuse of the same two-state outcome for both shows that a fourth kind is not required by the logical form of the promise. -/
theorem a_single_rule_of_conditional_truth_suffices_for_jeremiahs_threat_and_promise
:
    ∃ loss benefit : Bool → Bool,
      (∀ p, p = true → loss p = true) ∧ (∀ f, f = true → benefit f = true) ∧
      ¬ (∀ p, loss p = true) ∧ ¬ (∀ f, benefit f = true) :=
  jeremiahs_two_conditional_declarations_can_change_the_announced_outcome_in_opposite_directions

/-- II-II.174.1, ad 3. The reply locates Isidore’s divisions on the side of the receiving powers and the mode of influx. A waking vision and a dream, or a visible sign and an audible voice, can differ at the finer level while agreeing at the broader level. The proof needs no identification of the receptive faculty with the future object disclosed. -/
theorem a_difference_of_receptive_mode_can_leave_the_faculty_unchanged
:
    ∃ a b : PropheticMode, a ≠ b ∧ facultyOf a = facultyOf b :=
  isidores_seven_modes_cover_three_faculties_without_distinguishing_every_mode_by_faculty.2

/-- II-II.174.2, arg. 1. Augustine compares knowers in a revelation already given through images. The dreamer who sees without interpreting and the interpreter who understands without having the dream each lacks one of the two qualifications possessed by a third. This comparison by inclusion fixes the mode of revelation. -/
theorem receiving_and_interpreting_a_given_image_together_exceeds_possessing_either_qualification_alone
    {P : Type}
    (sees interprets : P → Prop)
    (both dreamer interpreter : P)
    (complete : sees both ∧ interprets both)
    (onlyImage : sees dreamer ∧ ¬ interprets dreamer)
    (onlySense : interprets interpreter ∧ ¬ sees interpreter) :
    both ≠ dreamer ∧ both ≠ interpreter ∧ dreamer ≠ interpreter := ⟨fun h => onlyImage.2 (h ▸ complete.2),fun h => onlySense.2 (h ▸ complete.1),fun h => onlySense.2 (h ▸ onlyImage.1)⟩

/-- II-II.174.2, arg. 2. The objection measures power by how far it reaches. Aquinas’s physician can have a wider range of treatable patients and also heal a particular patient using fewer remedies. Distinct patients and distinct treatments make both comparisons possible at once. Nothing follows here about the effectiveness of an actual medical intervention. -/
theorem reaching_more_patients_and_using_more_remedies_are_different_comparisons
    {P R : Type}
    (treats : P → Prop)
    (uses : R → Prop)
    (firstPatient otherPatient : P)
    (firstMeans extraMeans : R)
    (rangeOfEnds : firstPatient ≠ otherPatient ∧ treats firstPatient ∧ treats otherPatient)
    (meansForCase : uses firstMeans ∧ ¬ uses extraMeans) :
    (∃ p q, p ≠ q ∧ treats p ∧ treats q) ∧ (∃ r s, uses r ∧ ¬ uses s) := ⟨⟨firstPatient,otherPatient,rangeOfEnds⟩,⟨firstMeans,extraMeans,meansForCase⟩⟩

/-- II-II.174.2, arg. 3. Jerome distinguishes the prophets and the Hagiographa in his prologue to Kings. Aquinas differentiates speaking in the Lord’s person by office from writing under divine illumination. His hagiographer illustrates the broader extension of the latter predicate. A canonical division alone supplies no ordering by clarity. -/
theorem official_announcement_in_the_divine_person_and_intellectual_illumination_can_have_different_extensions
    {P : Type}
    (inspired announcesByOffice : P → Prop)
    (writer prophet : P)
    (hagiographer : inspired writer ∧ ¬ announcesByOffice writer)
    (official : inspired prophet ∧ announcesByOffice prophet) :
    (∃ p, inspired p ∧ announcesByOffice p) ∧ ¬ (∀ p, inspired p → announcesByOffice p) := ⟨⟨prophet,official⟩,fun h => hagiographer.2 (h _ hagiographer.1)⟩

/-- II-II.174.2, arg. 4. Dionysius says the divine ray comes veiled. In Aquinas’s present-life account ordinary images abstracted from experience can accompany an intellectual disclosure. This differs from a specially produced imaginary vision. An instance of the former without the latter blocks the stronger inference. -/
theorem a_phantasm_from_ordinary_sense_does_not_entail_a_new_vision_given_for_this_revelation
    {E : Type}
    (understands usesImage hasNewVision : E → Prop)
    (instanceOfLight : E)
    (act : understands instanceOfLight)
    (embodied : ∀ e, understands e → usesImage e)
    (ordinary : ¬ hasNewVision instanceOfLight) :
    usesImage instanceOfLight ∧ ¬ (∀ e, understands e → hasNewVision e) := ⟨embodied _ act,fun h => ordinary (h _ act)⟩

/-- II-II.174.2, s. c.. Peter Lombard’s prologue to the Psalter §7.3 ranks the inspiration of David above the listed exterior aids. Aquinas supplies the reasoning from clarity of manifestation to the end of disclosure under an express condition of identical truth. Different subjects would require a fresh comparison. -/
theorem the_psalter_gloss_ranks_a_disclosure_without_fresh_exterior_aid_when_the_same_truth_is_manifested
    {M P : Type}
    (manifests : M → P → Prop)
    (clearer better : M → M → Prop)
    (david figure : M)
    (truth : P)
    (psalter : manifests david truth)
    (representation : manifests figure truth)
    (clarity : clearer david figure)
    (endOfProphecy : ∀ a b c, manifests a c → manifests b c → clearer a b → better a b) :
    better david figure := Aquinas.DegreesOfProphecy.when_the_truth_is_the_same_a_clearer_manifestation_better_attains_the_end manifests clearer better david figure truth psalter representation clarity endOfProphecy

/-- II-II.174.2, ad 1. The reply limits Augustine’s comparison to the delivery of supernatural truth through a corporeal likeness. For that task a person exercising both functions differs from each partial recipient. The result does not assign a disadvantage to a knower who receives a truth directly. -/
theorem augustines_comparison_between_a_dreamer_and_an_interpreter_presupposes_a_message_given_in_images
    {P : Type}
    (sees understands : P → Prop)
    (full first last : P)
    (both : sees full ∧ understands full)
    (imageAlone : sees first ∧ ¬ understands first)
    (interpretationOnly : understands last ∧ ¬ sees last) :
    full ≠ first ∧ full ≠ last ∧ first ≠ last := receiving_and_interpreting_a_given_image_together_exceeds_possessing_either_qualification_alone sees understands full first last both imageAlone interpretationOnly

/-- II-II.174.2, ad 2. The reply values the healing of additional patients as further ends and the treatment of one patient by fewer means as a different excellence. Its comparison of revelations requires that the additional image function as a means and the intellectual truth sought be fixed. -/
theorem the_number_of_people_who_reach_an_end_and_the_number_of_means_needed_for_one_person_must_be_counted_separately
    {P R : Type}
    (reaches : P → Prop)
    (needs : R → Prop)
    (p q : P)
    (r s : R)
    (moreEnds : p ≠ q ∧ reaches p ∧ reaches q)
    (fewerMeans : needs r ∧ ¬ needs s) :
    (∃ x y, x ≠ y ∧ reaches x ∧ reaches y) ∧ (∃ a b, needs a ∧ ¬ needs b) := reaching_more_patients_and_using_more_remedies_are_different_comparisons reaches needs p q r s moreEnds fewerMeans

/-- II-II.174.2, ad 3. Aquinas explains the narrower name by the seer’s manner and the office of addressing the people. He also distinguishes knowledge of a supernatural truth from divinely aided judgment about something naturally knowable. The present conclusion treats the point about office and a writer speaking in his own person. -/
theorem the_name_of_prophet_by_office_has_a_narrower_scope_than_divinely_aided_writing
    {P : Type}
    (aided speaksByOffice : P → Prop)
    (writer prophet : P)
    (canonical : aided writer ∧ ¬ speaksByOffice writer)
    (ministry : aided prophet ∧ speaksByOffice prophet) :
    (∃ p, aided p ∧ speaksByOffice p) ∧ ¬ (∀ p, aided p → speaksByOffice p) := official_announcement_in_the_divine_person_and_intellectual_illumination_can_have_different_extensions aided speaksByOffice writer prophet canonical ministry

/-- II-II.174.2, ad 4. The reply explicitly retains Aquinas’s psychological premise about phantasms in present life. What can be absent is a specially procured imaginative vision. The finer predicates explain the qualification of the Psalter gloss’s wording. -/
theorem using_familiar_images_in_present_life_is_compatible_with_intellectual_disclosure_without_a_new_vision
    {E : Type}
    (understands usesImage newVision : E → Prop)
    (actOfKnowing : E)
    (knowledge : understands actOfKnowing)
    (embodied : ∀ e, understands e → usesImage e)
    (ordinary : ¬ newVision actOfKnowing) :
    usesImage actOfKnowing ∧ ¬ (∀ e, understands e → newVision e) := a_phantasm_from_ordinary_sense_does_not_entail_a_new_vision_given_for_this_revelation understands usesImage newVision actOfKnowing knowledge embodied ordinary

/-- II-II.174.3, arg. 1. The objection excludes degrees based on an instrument if the end belongs to the intellect. Aquinas argues that an observer estimates differences in interior light by signs. If the same degree of light always presents the same observed grade on the comparison being made, observed inequality entails unequal light. The conditional leaves open other differences among signs. -/
theorem signs_at_different_grades_can_supply_evidence_about_the_light_by_which_a_truth_is_judged
    {E G H : Type}
    (signGrade : E → G)
    (lightGrade : E → H)
    (x y : E)
    (estimate : ∀ a b, lightGrade a = lightGrade b → signGrade a = signGrade b)
    (evidence : signGrade x ≠ signGrade y) :
    lightGrade x ≠ lightGrade y := fun same => evidence (estimate _ _ same)

/-- II-II.174.3, arg. 2. The objector assigns one grade to each prophet. Two disclosures with one recipient and unequal grades cannot both derive their grades from any function of recipients alone. Distinguishing the event from the subject of disclosure removes the alleged inconsistency. -/
theorem two_appearances_to_one_person_can_differ_in_grade_if_the_episode_is_the_unit_of_comparison
    {E P G : Type}
    (recipient : E → P)
    (grade : E → G)
    (one another : E)
    (oneRecipient : recipient one = recipient another)
    (difference : grade one ≠ grade another) :
    ¬ (∃ personGrade : P → G, ∀ e, grade e = personGrade (recipient e)) := fun ⟨f,h⟩ => difference ((h _).trans ((congrArg f oneRecipient).trans (h _).symm))

/-- II-II.174.3, arg. 3. The Psalter prologue §7.2 lists deeds, words, visions, and dreams together. Aquinas distinguishes receiving by a dream or vision from accommodating an announcement to a hearer by word or deed. Different announcements can convey one reception. This makes the distinction of roles explicit. -/
theorem a_difference_of_announcement_need_not_be_a_difference_in_what_was_received
    {A R : Type}
    (receivedContent : A → R)
    (byWord : A → Prop)
    (utterance deed : A)
    (oneDisclosure : receivedContent utterance = receivedContent deed)
    (differentMeans : byWord utterance ∧ ¬ byWord deed) :
    utterance ≠ deed ∧ ¬ (∀ a b, receivedContent a = receivedContent b → (byWord a ↔ byWord b)) := ⟨fun h => differentMeans.2 (h ▸ differentMeans.1),fun h => differentMeans.2 ((h _ _ oneDisclosure).1 differentMeans.1)⟩

/-- II-II.174.3, s. c.. The counter distinguishes a demonstration through the cause from establishing that the fact holds. Two knowers can assent to the same conclusion while only one knows the explanatory middle. The example explains how a medium can differentiate cognitive achievement with a fixed conclusion. -/
theorem knowing_that_a_thing_is_so_need_not_yet_be_knowing_its_explanatory_cause
    {P C : Type}
    (knowsFact knowsCause : P → C → Prop)
    (demonstrator observer : P)
    (conclusion : C)
    (why : knowsFact demonstrator conclusion ∧ knowsCause demonstrator conclusion)
    (that : knowsFact observer conclusion ∧ ¬ knowsCause observer conclusion) :
    (∃ p, knowsFact p conclusion ∧ knowsCause p conclusion) ∧ ¬ (∀ p, knowsFact p conclusion → knowsCause p conclusion) := ⟨⟨demonstrator,why⟩,fun h => that.2 (h _ that.1)⟩

/-- II-II.174.3, ad 1. Aquinas says distinctions in invisible light are known to us from imaginary or sensible signs. The proof retains the premise that the observed difference is informative. Equality at the underlying grade would otherwise place no restriction on visible differences. -/
theorem the_inference_from_a_difference_of_signs_to_interior_light_requires_the_signs_to_track_that_light
    {E G H : Type}
    (mark : E → G)
    (light : E → H)
    (x y : E)
    (tracks : ∀ a b, light a = light b → mark a = mark b)
    (unequal : mark x ≠ mark y) :
    light x ≠ light y := signs_at_different_grades_can_supply_evidence_about_the_light_by_which_a_truth_is_judged mark light x y tracks unequal

/-- II-II.174.3, ad 2. Aquinas appeals to a passing reception at distinct times. If one individual receives two differently graded revelations, a single value assigned permanently to that individual fails to represent both. This consequence treats the variation in grade, distinct from a complete withdrawal of the light. -/
theorem successive_grades_in_one_prophet_do_not_define_a_single_personal_grade
    {E P G : Type}
    (person : E → P)
    (rankOf : E → G)
    (earlier later : E)
    (same : person earlier = person later)
    (grades : rankOf earlier ≠ rankOf later) :
    ¬ (∃ f : P → G, ∀ e, rankOf e = f (person e)) := two_appearances_to_one_person_can_differ_in_grade_if_the_episode_is_the_unit_of_comparison person rankOf earlier later same grades

/-- II-II.174.3, ad 3. Aquinas assigns words and deeds in this comparison to the act of telling an audience. One disclosure can be presented by word in one instance and by action in another. The distinction concerns the delivery after reception. -/
theorem adapting_an_announcement_to_its_audience_can_preserve_the_revealed_content
    {A C : Type}
    (content : A → C)
    (linguistic : A → Prop)
    (speech deed : A)
    (one : content speech = content deed)
    (means : linguistic speech ∧ ¬ linguistic deed) :
    speech ≠ deed ∧ ¬ (∀ a b, content a = content b → (linguistic a ↔ linguistic b)) := a_difference_of_announcement_need_not_be_a_difference_in_what_was_received content linguistic speech deed one means

end Aquinas.ThePsalterGlossAndTheOrderOfPropheticKnowledgeDisputed
