import Scholasticism.Aquinas.StudyAndDesireToKnow
import Scholasticism.Aquinas.TheFreedomToResistTheInstrumentAndTheMoralSenseOfGenesisDisputed

namespace Aquinas.WisdomsAddresseeAndTheTwoDirectionsOfStudiousnessDisputed

/-- II-II.166.1, arg. 1. The objector extends care to every task worth doing well. Aquinas distinguishes the work as a further end and the cognition by which the work is directed. The same example can exhibit both. -/
theorem attention_required_for_every_work_can_have_knowledge_as_its_immediate_term
    {K A : Type}
    (studiesFor guides : K → A → Prop)
    (inquiry : K)
    (task : A)
    (intention : studiesFor inquiry task)
    (actionRule : ∀ k a, studiesFor k a → guides k a) :
    ∃ k, studiesFor k task ∧ guides k task := Aquinas.StudyAndDesireToKnow.practical_study_immediately_seeks_the_knowledge_that_guides_an_act studiesFor guides inquiry task intention actionRule

/-- II-II.166.1, arg. 2. The objection combines curiosity about dress with Romans 13. A bodily end of the agent’s care can be the subject matter of deliberation over how to obtain that end. Its being bodily does not exclude an intellectual act directed toward it. -/
theorem a_care_which_has_bodily_adornment_for_its_remote_end_can_involve_inquiry_about_achieving_it
    {G K : Type}
    (bodily : G → Prop)
    (asksHow : K → G → Prop)
    (apparel : G)
    (inquiry : K)
    (externalEnd : bodily apparel)
    (deliberation : asksHow inquiry apparel) :
    ∃ k g, bodily g ∧ asksHow k g := ⟨inquiry,apparel,externalEnd,deliberation⟩

/-- II-II.166.1, arg. 3. Jeremiah speaks of striving after gain. Directing an inquiry toward means of acquisition can explain this extended use of the word while preserving the distinction between knowledge and the wealth it helps acquire. -/
theorem jeremiahs_use_of_study_for_gain_can_name_the_end_of_an_earthly_expertise
    {K A : Type}
    (studiesFor directs : K → A → Prop)
    (expertise : K)
    (gain : A)
    (endOfInquiry : studiesFor expertise gain)
    (practical : ∀ k a, studiesFor k a → directs k a) :
    ∃ k, studiesFor k gain ∧ directs k gain := Aquinas.StudyAndDesireToKnow.practical_study_immediately_seeks_the_knowledge_that_guides_an_act studiesFor directs expertise gain endOfInquiry practical

inductive Wording | aquinas | novaVulgata deriving DecidableEq
inductive Speaker | parent | son deriving DecidableEq

def recipient : Wording → Speaker := fun _ => .son

def respondent : Wording → Speaker
  | .aquinas => .son
  | .novaVulgata => .parent

theorem the_two_wordings_of_proverbs_share_the_recipient_of_the_counsel_but_assign_the_response_to_different_speakers :
    recipient .aquinas = recipient .novaVulgata ∧
    respondent .aquinas ≠ respondent .novaVulgata := by decide

/-- II-II.166.1, ad 1. The reply specifies a dependency: performing an art or task in the right way presupposes rational direction about that task. A successful instance therefore exhibits a relevant cognition even if the aim extends beyond knowing. -/
theorem the_prior_rational_direction_of_a_practical_task_explains_why_knowledge_is_primary_in_its_study
    {K A : Type}
    (rationalDirection : K → A → Prop)
    (rightWork : A → Prop)
    (task : A)
    (successful : rightWork task)
    (depends : ∀ a, rightWork a → ∃ k, rationalDirection k a) :
    ∃ k, rationalDirection k task := depends task successful

/-- II-II.166.1, ad 2. Aquinas takes Matthew 6 to explain why bodily care attracts thought. A strong attachment can prompt inquiry about means even when the end that motivates it is bodily. The resulting care is intelligible through the activity of thought. -/
theorem matthews_relation_of_treasure_and_heart_explains_attention_through_the_end_to_which_someone_is_attached
    {P G : Type}
    (attached inquiresHow : P → G → Prop)
    (bodily : G → Prop)
    (person : P)
    (comfort : G)
    (treasure : attached person comfort)
    (object : bodily comfort)
    (attention : ∀ p g, attached p g → inquiresHow p g) :
    ∃ p g, bodily g ∧ attached p g ∧ inquiresHow p g := ⟨person,comfort,object,treasure,attention _ _ treasure⟩

/-- II-II.166.1, ad 3. Aquinas explains Jeremiah’s wording through expertise in earthly matters necessary for obtaining gain. A person can seek both knowledge and wealth, with the former ordered to the latter. The objects remain distinct. -/
theorem the_knowledge_acquired_for_gain_can_be_real_while_its_purpose_is_acquisitive
    {G : Type}
    (sought : G → Prop)
    (orderedTo : G → G → Prop)
    (expertise wealth : G)
    (educates : sought expertise)
    (endWanted : sought wealth)
    (means : orderedTo expertise wealth)
    (different : expertise ≠ wealth) :
    ∃ x y, sought x ∧ sought y ∧ orderedTo x y ∧ x ≠ y := ⟨expertise,wealth,educates,endWanted,means,different⟩

/-- II-II.166.2, arg. 1. The objector appeals to the broad Aristotelian usage of studious or earnest. The fact that several acts earn one description does not equate their immediate matters, as already shown for another instance of a common moral name. -/
theorem a_general_term_for_a_virtuous_person_does_not_make_every_virtue_an_instance_of_this_special_mode_of_restraint
    {A : Type}
    (earnest regulatesStudy : A → Prop)
    (sensibleChoice : A)
    (broad : earnest sensibleChoice)
    (difference : ¬ regulatesStudy sensibleChoice) :
    ¬ (∀ a, earnest a → regulatesStudy a) := fun h => difference (h _ broad)

/-- II-II.166.2, arg. 2. The objection locates intellectual virtues in the cognitive power and notes that solicitude belongs to prudence. One can already will a subject of inquiry in due order while still lacking the answer. The earlier distinction under modesty therefore applies. -/
theorem judging_a_truth_and_willing_to_inquire_are_separately_measurable_acts
    {P S : Type}
    (appropriateDesire knows : P → S → Prop)
    (learner : P)
    (subjectMatter : S)
    (study : appropriateDesire learner subjectMatter)
    (stillOpen : ¬ knows learner subjectMatter) :
    ¬ (∀ p s, appropriateDesire p s → knows p s) := Aquinas.ModestyTheCommonNameOfMeasureAndItsFourFieldsDisputed.the_desire_to_know_and_the_truth_of_what_is_known_can_be_measured_separately appropriateDesire knows learner subjectMatter study stillOpen

/-- II-II.166.2, arg. 3. The objection invokes etymology in Isidore and contrasts forceful attention with restraining excess. A person can need to exert herself in one respect and to limit the scope of the inquiry in another. The two acts of regulation can coincide. -/
theorem the_name_taken_from_assiduous_application_does_not_exclude_an_upper_measure_on_the_same_pursuit
    {A : Type}
    (requiresEffort restrainsScope : A → Prop)
    (study : A)
    (labor : requiresEffort study)
    (limit : restrainsScope study) :
    ¬ (∀ a, requiresEffort a → ¬ restrainsScope a) := fun h => h _ labor limit

/-- II-II.166.2, s. c.. Augustine connects the prohibition of curiosity with temperance. The earlier body applies the general account of allied virtues to this specific naturally desired object, knowledge. -/
theorem augustines_restraint_of_curiosity_can_ground_an_alliance_with_temperance_under_its_mode_of_regulation
    {V : Type}
    (measuresKnowledge measuresAppetite allied : V → Prop)
    (studiousness : V)
    (discipline : measuresKnowledge studiousness)
    (natural : ∀ v, measuresKnowledge v → measuresAppetite v)
    (classification : ∀ v, measuresAppetite v → allied v) :
    allied studiousness := Aquinas.StudyAndDesireToKnow.studiousness_shares_temperances_mode_of_governing_an_appetite measuresKnowledge measuresAppetite allied studiousness discipline natural classification

/-- II-II.166.2, ad 1. Aquinas explains the general use of the word by prudence’s determining role in the moral virtues. Sharing a cognitive requirement makes the term applicable broadly without assigning the same special object to all virtues. -/
theorem prudences_role_in_every_moral_virtue_can_extend_a_name_based_on_reasoned_care
    {V : Type}
    (moral requiresPrudence underBroadName : V → Prop)
    (director : ∀ v, moral v → requiresPrudence v)
    (extension : ∀ v, requiresPrudence v → underBroadName v) :
    ∀ v, moral v → underBroadName v := fun v h => extension v (director v h)

/-- II-II.166.2, ad 2. The reply distinguishes the truth attained by cognition from the appetitive virtue that directs attention to this subject at this time. An investigation can attain a truth while being undertaken for a disordered aim. -/
theorem an_intellectually_successful_inquiry_can_still_need_a_moral_appraisal_of_why_it_was_undertaken
    {A : Type}
    (trueResult improperAim ordered : A → Prop)
    (inquiry : A)
    (found : trueResult inquiry)
    (motive : improperAim inquiry)
    (order : ∀ a, improperAim a → ¬ ordered a) :
    ∃ a, trueResult a ∧ ¬ ordered a := ⟨inquiry,found,order _ motive⟩

/-- II-II.166.2, ad 3. Aquinas distinguishes a bodily inclination to avoid effort from a mental inclination to seek knowledge. A discipline ordered both against neglect and against excess can share temperance’s mode of restraint while taking its name from strong application. -/
theorem the_same_study_may_require_steadiness_against_fatigue_and_restraint_against_excessive_curiosity
    {A : Type}
    (countersFatigue restrainsExcess : A → Prop)
    (disciplined : A)
    (effort : countersFatigue disciplined)
    (restraint : restrainsExcess disciplined) :
    ∃ a, countersFatigue a ∧ restrainsExcess a := ⟨disciplined,effort,restraint⟩

end Aquinas.WisdomsAddresseeAndTheTwoDirectionsOfStudiousnessDisputed
