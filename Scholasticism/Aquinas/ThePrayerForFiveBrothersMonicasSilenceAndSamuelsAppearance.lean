import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments
import Scholasticism.Aquinas.AbrahamSeenFromAfarAndAugustineOnRapidReports

namespace Aquinas.Prima

/-- ST I. 89.8, arg. 1 What the man’s petition entails. -/
theorem concern_for_five_living_brothers_does_not_require_knowledge_of_each_present_event_in_their_lives
    (Fact : Type)
    (brothersLive current : Fact)
    (knows concerns : Fact → Prop)
    (seeksWarning : Prop)
    (family : knows brothersLive)
    (circumstances : concerns current)
    (ignorance : ¬ knows current)
    (request : seeksWarning)
    : (seeksWarning ∧ knows brothersLive) ∧ ¬ (∀ f, concerns f → knows f) := by
  have bounded := Lombard.knowing_ones_brothers_are_alive_does_not_include_knowing_all_their_present_affairs brothersLive current knows concerns family circumstances ignorance
  exact ⟨⟨request,bounded.1⟩,bounded.2⟩

/-- ST I. 89.8, arg. 2 An appearance in sleep or waking. -/
theorem an_appearance_delivering_a_true_warning_does_not_by_itself_identify_the_person_who_supplied_the_warning
    (Appearance : Type)
    (warning dream : Appearance)
    (represents communicates subjectKnows : Appearance → Prop)
    (warningCase : represents warning ∧ communicates warning)
    (dreamCase : represents dream ∧ communicates dream ∧ ¬ subjectKnows dream)
    : (∃ a, represents a ∧ communicates a) ∧ ¬ (∀ a, represents a → communicates a → subjectKnows a) := by
  exact ⟨⟨warning,warningCase⟩,fun law => dreamCase.2.2 (law _ dreamCase.1 dreamCase.2.1)⟩

/-- ST I. 89.8, arg. 3 The proposed consequence of I.89.7. -/
theorem the_abolition_of_a_local_barrier_does_not_supply_an_earthly_event_with_the_relevant_intelligible_relation
    (Event : Type)
    (event : Event)
    (locallyBlocked determined naturallyKnown : Event → Prop)
    (noDistance : ¬ locallyBlocked event)
    (missing : ¬ determined event)
    (necessary : ∀ e, naturallyKnown e → determined e)
    : (¬ locallyBlocked event ∧ ¬ naturallyKnown event) ∧ ¬ (∀ e, ¬ locallyBlocked e → naturallyKnown e) := by
  have no := fun h => missing (necessary _ h)
  exact ⟨⟨noDistance,no⟩,fun law => no (law _ noDistance)⟩

/-- ST I. 89.8, s. c. The children’s honor and dishonor. -/
theorem jobs_two_outcomes_for_his_children_can_both_escape_the_knowledge_of_the_dead_parent
    (Outcome : Type)
    (honor dishonor : Outcome)
    (happens known : Outcome → Prop)
    (alternatives : happens honor ∨ happens dishonor)
    (ignorance : ¬ known honor ∧ ¬ known dishonor)
    : (∃ e, happens e ∧ ¬ known e) ∧ ¬ (∀ e, happens e → known e) := by
  have witness : ∃ e, happens e ∧ ¬ known e := alternatives.elim (fun h => ⟨_,h,ignorance.1⟩) (fun h => ⟨_,h,ignorance.2⟩)
  exact ⟨witness,fun law => witness.elim (fun e h => h.2 (law _ h.1))⟩

/-- ST I. 89.8, co. The natural range of attention. -/
theorem an_earthly_event_outside_the_departed_souls_ordinary_associations_can_still_be_specially_disclosed
    (Event : Type)
    (event : Event)
    (natural determined revealed knownSomehow : Event → Prop)
    (scope : ∀ e, natural e → determined e)
    (separation : ¬ determined event)
    (exception : revealed event)
    (teaching : ∀ e, revealed e → knownSomehow e)
    : (¬ natural event ∧ knownSomehow event) ∧ ¬ (∀ e, knownSomehow e → natural e) := by
  have r := natural_knowledge_of_earthly_events_requires_a_determining_relation Event event natural determined revealed scope separation exception
  have h := teaching _ r.2
  exact ⟨⟨r.1,h⟩,fun all => r.1 (all _ h)⟩

/-- ST I. 89.8, co. The two readings beside Isaiah 63:16. -/
theorem the_interlinear_and_marginal_readings_of_abrahams_nonrecognition_in_isaiah_have_different_truth_conditions
    (Descendant : Type)
    (child : Descendant)
    (knowsConduct acknowledges imitates : Descendant → Prop)
    (informed : knowsConduct child)
    (dissimilar : ¬ imitates child)
    (recognition : ∀ c, acknowledges c → imitates c)
    : (knowsConduct child ∧ ¬ acknowledges child) ∧ ¬ (∀ c, ¬ acknowledges c → ¬ knowsConduct c) := by
  have refusal := fun h => dissimilar (recognition _ h)
  exact ⟨⟨informed,refusal⟩,fun law => law _ refusal informed⟩

/-- ST I. 89.8, co. Augustine’s mother and King Josiah. -/
theorem monicas_failure_to_visit_excludes_the_conjunction_of_unrestricted_knowledge_and_unrestricted_liberty_to_console
    (aware freeToVisit loving visits seesCalamity diesBefore : Prop)
    (affection : loving)
    (action : aware → freeToVisit → loving → visits)
    (absence : ¬ visits)
    (promise : diesBefore → ¬ seesCalamity)
    (josiah : diesBefore)
    : ¬ (aware ∧ freeToVisit) ∧ ¬ seesCalamity ∧ (aware → ¬ freeToVisit) := by
  have bound := fun ha hf => absence (action ha hf affection)
  exact ⟨fun h => bound h.1 h.2,promise josiah,bound⟩

/-- ST I. 89.8, co. Gregory’s qualification and the Master’s narrower rule. -/
theorem gregorys_exception_for_the_blessed_requires_a_wider_disclosure_than_knowledge_of_petitions_relevant_to_help
    (Event : Type)
    (petition other : Event)
    (forJoy forAid : Event → Prop)
    (request : forAid petition)
    (outside : ¬ forJoy other ∧ ¬ forAid other)
    : petition ≠ other ∧ (∃ narrow broad : Event → Prop, narrow petition ∧ broad petition ∧ ¬ narrow other ∧ broad other) := by
  have ranges := Lombard.the_saints_knowledge_of_petitions_relevant_to_their_help_requires_no_decision_about_an_unrelated_event petition other forJoy forAid request outside
  obtain ⟨n,w,_,both⟩ := ranges.1
  exact ⟨ranges.2,⟨n,w,both⟩⟩

/-- ST I. 89.8, co. Why the wider view does not predict visits in every case. -/
theorem the_blessed_can_know_an_event_without_grieving_or_intervening_when_justice_does_not_call_for_intervention
    (Event : Type)
    (sorrowful : Event)
    (present knows grieves intervenes justiceCalls : Event → Prop)
    (here : present sorrowful)
    (sight : ∀ e, present e → knows e)
    (conformity : ∀ e, intervenes e → justiceCalls e)
    (noCommission : ¬ justiceCalls sorrowful)
    (peace : ¬ grieves sorrowful)
    : (knows sorrowful ∧ ¬ intervenes sorrowful ∧ ¬ grieves sorrowful) ∧ ¬ (∀ e, knows e → intervenes e) := by
  have k := sight _ here
  have no := fun h => noCommission (conformity _ h)
  exact ⟨⟨k,no,peace⟩,fun all => no (all _ k)⟩

/-- ST I. 89.8, ad 1 Petition before knowledge of the outcome. -/
theorem reciprocal_concern_for_the_living_and_the_dead_does_not_require_direct_access_to_their_current_state
    (Person : Type)
    (departed living : Person)
    (care knowsCondition : Person → Prop)
    (suffrage : care departed ∧ ¬ knowsCondition departed)
    (appeal : care living)
    : (care departed ∧ care living) ∧ ¬ (∀ p, care p → knowsCondition p) := by
  exact ⟨⟨suffrage.1,appeal⟩,fun law => suffrage.2 (law _ suffrage.1)⟩

/-- ST I. 89.8, ad 1 Ways later news can be known. -/
theorem learning_a_past_earthly_event_from_a_new_arrival_or_a_messenger_need_not_be_contemporary_observation
    (occurred delivered : Nat)
    (observedAt learnedAt : Nat → Prop)
    (later : occurred < delivered)
    (arrival : learnedAt delivered)
    (noWitness : ¬ observedAt occurred)
    : (learnedAt delivered ∧ ¬ observedAt occurred) ∧ delivered ≠ occurred ∧ ¬ (learnedAt delivered → observedAt occurred) := by
  exact ⟨⟨arrival,noWitness⟩,Nat.ne_of_gt later,fun law => noWitness (law arrival)⟩

/-- ST I. 89.8, ad 2 Eulogius’s dream about Cicero. -/
theorem eulogiuss_dream_of_augustine_excludes_the_universal_inference_from_an_apparitions_teaching_to_the_represented_persons_awareness
    (Vision : Type)
    (dream : Vision)
    (instructive representsPerson aware : Vision → Prop)
    (lesson : instructive dream)
    (likeness : representsPerson dream)
    (ignorance : ¬ aware dream)
    : (∃ v, instructive v ∧ representsPerson v ∧ ¬ aware v) ∧ ¬ (∀ v, instructive v → representsPerson v → aware v) := by
  exact ⟨⟨_,lesson,likeness,ignorance⟩,fun law => ignorance (law _ lesson likeness)⟩

/-- ST I. 89.8, ad 2 Samuel and the canon invoked in the alternative. -/
theorem accepting_sirachs_witness_selects_samuel_himself_without_making_summoning_the_dead_a_natural_power
    (acceptsSirach personal likeness magicalPower specialDispensation : Prop)
    (witness : acceptsSirach → personal)
    (source : personal → specialDispensation)
    (independence : specialDispensation → ¬ magicalPower)
    (alternative : ¬ personal → likeness)
    : (acceptsSirach → personal ∧ specialDispensation ∧ ¬ magicalPower) ∧ (¬ personal → ¬ acceptsSirach ∧ likeness) := by
  exact ⟨fun accept => ⟨witness accept,source (witness accept),independence (source (witness accept))⟩,fun no => ⟨fun accept => no (witness accept),alternative no⟩⟩

/-- ST I. 89.8, ad 3 Returning to the proposed cause. -/
theorem ignorance_can_follow_a_missing_determinate_relation_even_after_distance_has_been_eliminated_as_a_barrier
    (Event : Type)
    (news : Event)
    (determined locallyBlocked natural : Event → Prop)
    (scope : ∀ e, natural e → determined e)
    (noTie : ¬ determined news)
    (noBarrier : ¬ locallyBlocked news)
    : (¬ natural news ∧ ¬ locallyBlocked news) ∧ ¬ (∀ e, ¬ natural e → locallyBlocked e) := by
  have no := fun h => noTie (scope _ h)
  exact ⟨⟨no,noBarrier⟩,fun law => noBarrier (law _ no)⟩

end Aquinas.Prima
