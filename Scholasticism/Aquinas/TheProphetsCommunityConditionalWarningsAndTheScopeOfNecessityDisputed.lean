import Scholasticism.Aquinas.ThePresenceOfContingentEvents
import Scholasticism.Aquinas.TheSeerTheWitnessOfSirachAndThePassingIlluminationDisputed

namespace Aquinas.TheProphetsCommunityConditionalWarningsAndTheScopeOfNecessityDisputed

/-- II-II.171.4, arg. 1. Amos 3 speaks of God’s servants the prophets. Two necessary disclosures delivered to two different recipients suffice for the community to receive both without any one recipient receiving them all. This finite distribution tests the change in quantifier order in the objection. -/
inductive Recipient where | first | second
inductive SubjectMatter where | presentMatter | futureMatter

def teaches : Recipient → SubjectMatter → Prop
  | .first, .presentMatter => True
  | .second, .futureMatter => True
  | _, _ => False

theorem amos_can_be_read_as_addressing_the_community_of_prophets_without_assigning_every_message_to_every_prophet :
    (∀ matter, ∃ person, teaches person matter) ∧ ¬ (∃ person, ∀ matter, teaches person matter) := by
  constructor
  · intro matter
    cases matter with
    | presentMatter => exact ⟨.first,trivial⟩
    | futureMatter => exact ⟨.second,trivial⟩
  · rintro ⟨person,h⟩
    cases person with
    | first => exact h .futureMatter
    | second => exact h .presentMatter

/-- II-II.171.4, arg. 2. The objector combines the perfection of God’s works in Deuteronomy with Aristotle’s account of what lacks nothing. A revelation can contain everything required for its particular end and leave another revealable matter untaught. The two standards of completeness have different domains. -/
theorem perfection_relative_to_the_end_of_a_disclosure_does_not_mean_completeness_with_respect_to_every_revealable_truth
    {C : Type}
    (needed taught revealable : C → Prop)
    (other : C)
    (purpose : ∀ c, needed c → taught c)
    (unspoken : revealable other ∧ ¬ taught other) :
    (∀ c, needed c → taught c) ∧ ¬ needed other ∧ ¬ (∀ c, revealable c → taught c) := ⟨purpose,fun h => unspoken.2 (purpose _ h),fun h => unspoken.2 (h _ unspoken.1)⟩

/-- II-II.171.4, arg. 3. The grammar analogy assumes that a person has fully learned a science through its principles. A prophet who receives particular truths without seeing their first principle can receive one disclosure while lacking another. The strength of the teacher does not remove this difference in access. -/
theorem the_grammarians_command_of_a_discipline_presupposes_access_to_its_principles
    {C : Type}
    (knownBySource disclosed received : C → Prop)
    (one other : C)
    (first : disclosed one)
    (withheld : ¬ disclosed other)
    (source : knownBySource other)
    (reception : ∀ c, received c ↔ disclosed c) :
    received one ∧ ¬ (∀ c, knownBySource c → received c) := Aquinas.NatureOfProphecy.receiving_one_disclosure_does_not_give_all_the_contents_of_its_source knownBySource disclosed received one other first withheld source reception

/-- II-II.171.4, s. c.. Gregory describes the spirit touching a prophet about present matters while withholding future matters, and conversely. The distinction is about the receiver’s share in prophetic knowledge, not any limit on what the source can reveal. -/
theorem gregorys_contrast_between_present_and_future_disclosures_supplies_revealable_subjects_one_recipient_can_lack
    {C : Type}
    (knownBySource disclosed received : C → Prop)
    (present future : C)
    (now : disclosed present)
    (unprovided : ¬ disclosed future)
    (possible : knownBySource future)
    (reception : ∀ c, received c ↔ disclosed c) :
    received present ∧ ¬ (∀ c, knownBySource c → received c) := the_grammarians_command_of_a_discipline_presupposes_access_to_its_principles knownBySource disclosed received present future now unprovided possible reception

/-- II-II.171.4, ad 1. Aquinas reads Amos collectively: some necessary things are given to one and others to another. From the case established in the objection it follows that every member of this teaching community lacks at least the property of knowing every matter, while the community receives them all. -/
theorem necessary_instruction_can_reach_the_people_through_their_prophets_collectively_with_no_omniscient_individual
    : (∀ matter, ∃ person, teaches person matter) ∧
      ∀ person, ¬ (∀ matter, teaches person matter) := by
  obtain ⟨covered,distributed⟩ := amos_can_be_read_as_addressing_the_community_of_prophets_without_assigning_every_message_to_every_prophet
  exact ⟨covered,fun person h => distributed ⟨person,h⟩⟩

/-- II-II.171.4, ad 2. First Corinthians 13 distinguishes partial prophecy from future completion. Aquinas allows no lack in what a particular revelation is ordered to accomplish while admitting something wanting by the standard of final revelation. The limited end explains this consistency. -/
theorem pauls_partial_prophecy_can_be_complete_for_its_office_while_remaining_incomplete_beside_the_final_vision
    {C : Type}
    (requiredForOffice taught revealable : C → Prop)
    (other : C)
    (office : ∀ c, requiredForOffice c → taught c)
    (unspoken : revealable other ∧ ¬ taught other) :
    (∀ c, requiredForOffice c → taught c) ∧ ¬ requiredForOffice other ∧ ¬ (∀ c, revealable c → taught c) := perfection_relative_to_the_end_of_a_disclosure_does_not_mean_completeness_with_respect_to_every_revealable_truth requiredForOffice taught revealable other office unspoken

/-- II-II.171.4, ad 3. Aquinas grants the claim concerning someone perfectly possessing an explanatory science and its principles. Prophetic reception in this life does not give vision of the first truth in itself. One known item need not supply access to the source in its entirety. -/
theorem a_prophets_receiving_a_particular_disclosure_leaves_unestablished_the_complete_command_of_principles_used_in_the_science_analogy
    {C : Type}
    (knownBySource disclosed received : C → Prop)
    (particular other : C)
    (one : disclosed particular)
    (limited : ¬ disclosed other)
    (source : knownBySource other)
    (learning : ∀ c, received c ↔ disclosed c) :
    received particular ∧ ¬ (∀ c, knownBySource c → received c) := the_grammarians_command_of_a_discipline_presupposes_access_to_its_principles knownBySource disclosed received particular other one limited source learning

/-- II-II.171.5, arg. 1. Augustine says that his mother distinguished divine revelation from her dreams by a quality difficult to express. The objection generalizes to every prophetic impulse. In the body Aquinas separates explicit revelation with recognized origin from an impulse whose origin is unrecognized. -/
theorem monicas_ability_to_distinguish_a_revelation_from_a_dream_in_an_instance_does_not_settle_every_prompting
    {E : Type}
    (explicit knowsOrigin impulse : E → Prop)
    (message movement : E)
    (revelation : explicit message)
    (certain : ∀ e, explicit e → knowsOrigin e)
    (prompting : impulse movement)
    (unrecognized : ¬ knowsOrigin movement) :
    knowsOrigin message ∧ ¬ (∀ e, impulse e → knowsOrigin e) := Aquinas.NatureOfProphecy.certainty_about_explicit_revelation_need_not_extend_to_every_impulse explicit knowsOrigin impulse message movement revelation certain prompting unrecognized

/-- II-II.171.5, arg. 2. Jeremiah commands each speaker to report what he has received faithfully. The principle that God does not command the impossible implies practicability in the cases which the command governs. It does not assign every obscure impulse to that class. -/
theorem jeremiahs_charge_to_report_a_dream_as_a_dream_has_a_determinate_object_without_covering_every_unrecognized_impulse
    {E : Type}
    (expresslyGiven reportable : E → Prop)
    (prompt : E)
    (command : ∀ e, expresslyGiven e → reportable e)
    (unclear : ¬ reportable prompt) :
    ¬ expresslyGiven prompt ∧ ¬ (∀ e, expresslyGiven e) := by
  have outside : ¬ expresslyGiven prompt := fun h => unclear (command _ h)
  exact ⟨outside,fun h => outside (h _)⟩

/-- II-II.171.5, arg. 3. The objection compares the assurance of divine and natural knowledge. The body grants the stronger certainty where revelation is explicit. A thought that occurs under a less determinate prompting does not inherit that assurance simply by occurring to a prophet. -/
theorem greater_certainty_about_an_explicit_divine_disclosure_does_not_identify_every_thought_as_one
    {E : Type}
    (explicit knowsOrigin impulse : E → Prop)
    (message movement : E)
    (received : explicit message)
    (clear : ∀ e, explicit e → knowsOrigin e)
    (prompted : impulse movement)
    (obscure : ¬ knowsOrigin movement) :
    knowsOrigin message ∧ ¬ (∀ e, impulse e → knowsOrigin e) := monicas_ability_to_distinguish_a_revelation_from_a_dream_in_an_instance_does_not_settle_every_prompting explicit knowsOrigin impulse message movement received clear prompted obscure

/-- II-II.171.5, s. c.. The contrary describes the expectation induced by long experience of prophesying. Aquinas cites Gregory’s further observation that divine correction allows such speakers to reprove their own previous statements. These distinct times permit correction without treating the original mistake as an explicit revelation. -/
theorem gregorys_consulted_prophet_can_first_ascribe_his_own_judgment_to_inspiration_and_then_correct_it
    {T : Type}
    (takesAsInspired corrects : T → Prop)
    (early later : T)
    (firstAssessment : takesAsInspired early ∧ ¬ corrects early)
    (revises : corrects later) :
    early ≠ later ∧ (∃ t, takesAsInspired t ∧ ¬ corrects t) := ⟨fun h => firstAssessment.2 (h ▸ revises),⟨early,firstAssessment⟩⟩

/-- II-II.171.5, ad arg.. Aquinas gives one reply to all three objections and restricts their force to express prophetic revelation. Read with the body, that scope supports certainty for the express message and defeats an unrestricted assertion about every impulse. -/
theorem the_collected_reply_restricts_the_opening_arguments_to_what_is_expressly_revealed
    {E : Type}
    (explicit knowsOrigin impulse : E → Prop)
    (message movement : E)
    (given : explicit message)
    (certain : ∀ e, explicit e → knowsOrigin e)
    (prompted : impulse movement)
    (uncertain : ¬ knowsOrigin movement) :
    knowsOrigin message ∧ ¬ (∀ e, impulse e → knowsOrigin e) := monicas_ability_to_distinguish_a_revelation_from_a_dream_in_an_instance_does_not_settle_every_prompting explicit knowsOrigin impulse message movement given certain prompted uncertain

/-- II-II.171.6, arg. 1. The objection argues from a contingent future’s ability to fail to the possibility that God’s teaching is false. Aquinas’s earlier article on divine knowledge distinguishes past knowledge of what happens in the actual case from the absence of that event in another causal alternative. -/
theorem an_unrealized_causal_alternative_can_differ_from_the_one_on_which_the_prophetic_claim_is_true
    {W : Type}
    (actual : W)
    (taught occurs : W → Prop)
    (factivity : ∀ w, taught w → occurs w)
    (disclosed : taught actual)
    (contingency : ∃ w, ¬ occurs w) :
    occurs actual ∧ (∃ w, ¬ occurs w ∧ ¬ taught w) ∧ ¬ (∀ w, occurs w) := Aquinas.Prima.the_necessity_of_factivity_does_not_make_an_act_necessary_in_all_its_own_causal_alternatives W actual taught occurs factivity disclosed contingency

/-- II-II.171.6, arg. 2. The objection adduces Hezekiah’s added years and the deliverance of Nineveh upon repentance. Aquinas reads Isaiah as announcing the disposition of the king’s body and Jonah as announcing what the city’s conduct deserves. The finite model distinguishes the two grounds and proves that truth about either ground does not imply the outcome named in the warning actually supervened. -/
inductive WarningCase where | hezekiah | nineveh
inductive GroundOfWarning where | bodilyCondition | moralDesert
  deriving DecidableEq

def reportedGround : WarningCase → GroundOfWarning
  | .hezekiah => .bodilyCondition
  | .nineveh => .moralDesert

inductive ChangedCourse where | ordinary | yearsGranted | cityRepents

def actualCourse : WarningCase → ChangedCourse
  | .hezekiah => .yearsGranted
  | .nineveh => .cityRepents

def warrantedThreat : WarningCase → ChangedCourse → Prop
  | .hezekiah, .yearsGranted => False
  | .nineveh, .cityRepents => False
  | _, _ => True

def outcomeIfCourseContinues (c : WarningCase) : Prop := warrantedThreat c .ordinary
def threatenedOutcomeInNarrative (c : WarningCase) : Prop := warrantedThreat c (actualCourse c)

theorem the_warnings_to_hezekiah_and_nineveh_differ_in_the_kind_of_ground_named_in_aquinas_reply :
    reportedGround .hezekiah ≠ reportedGround .nineveh ∧
    (∀ c, outcomeIfCourseContinues c ∧ ¬ threatenedOutcomeInNarrative c) ∧
    ¬ (∀ c, outcomeIfCourseContinues c → threatenedOutcomeInNarrative c) := by
  have cases : ∀ c, outcomeIfCourseContinues c ∧ ¬ threatenedOutcomeInNarrative c := by
    intro c
    cases c <;> exact ⟨trivial,fun h => h⟩
  exact ⟨by decide,cases,fun h => (cases .hezekiah).2 (h .hezekiah (cases .hezekiah).1)⟩

/-- II-II.171.6, arg. 3. The objection treats a past prophecy as absolutely necessary and then argues by modal closure. I.14.13 had already stated the formally valid inference when the antecedent and the infallible conditional keep the same domain. Aquinas’s answer challenges its extension to all created causal alternatives. -/
theorem the_syllogism_from_a_necessary_antecedent_is_valid_if_its_two_premises_range_over_the_same_cases
    {W : Type}
    (eligible declared occurs : W → Prop)
    (fixed : ∀ w, eligible w → declared w)
    (trueWithin : ∀ w, eligible w → declared w → occurs w) :
    ∀ w, eligible w → occurs w := Aquinas.Prima.modal_closure_is_valid_when_the_known_antecedent_and_the_consequent_keep_one_scope W eligible declared occurs fixed trueWithin

/-- II-II.171.6, s. c.. The contrary uses Cassiodorus on immutable truth. Aquinas supplies an account of the truth shared by teacher and pupil, with divine truth as source. Under faithful transmission a false statement cannot be classified as part of that teaching. -/
theorem cassiodoruss_claim_of_unshaken_truth_excludes_falsehood_in_a_genuinely_taught_prophetic_statement
    {P G : Type}
    (prophetic taught trueOf : P → Prop)
    (ground : P → G)
    (firstTruth : G)
    (transmission : ∀ p, prophetic p → taught p)
    (source : ∀ p, taught p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p) :
    ∀ p, ¬ trueOf p → ¬ prophetic p := Aquinas.NatureOfProphecy.a_false_enunciation_cannot_derive_from_the_first_truth_as_prophetic_teaching prophetic taught trueOf ground firstTruth transmission source veracity

/-- II-II.171.6, ad 1. Aquinas explicitly refers to the Prima Pars. In the description that preserves the divine present the known event occurs. A history that is an alternative with respect to created causes can lack it. The necessary conditional is admitted on its specified domain. -/
theorem infallible_foreknowledge_and_the_contingency_of_the_event_in_its_created_causes_can_have_different_domains
    {W : Type}
    (actual other : W)
    (preservesPresent causalAlternative occurs : W → Prop)
    (present : preservesPresent actual)
    (certainty : ∀ w, preservesPresent w → occurs w)
    (alternative : causalAlternative other ∧ ¬ occurs other) :
    occurs actual ∧ (∀ w, preservesPresent w → occurs w) ∧ ¬ (∀ w, causalAlternative w → occurs w) := Aquinas.Prima.necessity_under_the_present_divine_view_and_necessity_over_proximate_alternatives_have_distinct_domains W actual other preservesPresent causalAlternative occurs present certainty alternative

/-- II-II.171.6, ad 2. Aquinas distinguishes the future as seen in itself from the disposition of lower causes. In the cases of Hezekiah and Nineveh both warnings express a present ground while their threatened outcomes are averted. The formal claim is limited to Aquinas’s construal of these two narratives. -/
theorem a_warning_reporting_the_order_of_causes_can_be_true_when_the_report_is_not_an_unqualified_prediction_of_the_final_outcome
    : (outcomeIfCourseContinues .hezekiah ∧ ¬ threatenedOutcomeInNarrative .hezekiah) ∧
      (outcomeIfCourseContinues .nineveh ∧ ¬ threatenedOutcomeInNarrative .nineveh) ∧
      reportedGround .hezekiah ≠ reportedGround .nineveh := by
  have cases := the_warnings_to_hezekiah_and_nineveh_differ_in_the_kind_of_ground_named_in_aquinas_reply
  exact ⟨cases.2.1 .hezekiah,cases.2.1 .nineveh,cases.1⟩

/-- II-II.171.6, ad 3. Aquinas accepts the conditional that what is prophesied comes to pass in the same sense as what is foreknown does. He qualifies the necessity of the consequent by its standing in the divine present. The earlier distinction of domains carries over to this answer about prophecy. -/
theorem necessity_of_a_prophetic_statement_under_the_divine_present_does_not_transfer_to_every_proximate_causal_alternative
    {W : Type}
    (actual other : W)
    (preservesPresent causalAlternative occurs : W → Prop)
    (present : preservesPresent actual)
    (certainty : ∀ w, preservesPresent w → occurs w)
    (alternative : causalAlternative other ∧ ¬ occurs other) :
    occurs actual ∧ (∀ w, preservesPresent w → occurs w) ∧ ¬ (∀ w, causalAlternative w → occurs w) := infallible_foreknowledge_and_the_contingency_of_the_event_in_its_created_causes_can_have_different_domains actual other preservesPresent causalAlternative occurs present certainty alternative

end Aquinas.TheProphetsCommunityConditionalWarningsAndTheScopeOfNecessityDisputed
