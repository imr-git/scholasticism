import Scholasticism.Aquinas.CuriosityAndKnowledge
import Scholasticism.Aquinas.ContemplationAndItsLimits
import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments
import Scholasticism.Aquinas.WisdomsAddresseeAndTheTwoDirectionsOfStudiousnessDisputed

namespace Aquinas.TheValueOfTruthTheEndsOfEnquiryAndTheCaseOfAlypiusDisputed

/-- II-II.167.1, arg. 1. The objector cites Aristotle and Dionysius on cognition as a positive perfection. The earlier treatment of beatitude proves that knowing one truth can coexist with ignorance of a further truth relevant to completion. The goodness of the first cognition does not settle every comparison of ends. -/
theorem actualizing_the_intellect_in_one_respect_does_not_by_itself_perfect_its_whole_order_to_truth
    {G : Type}
    (learned further : G)
    (known required : G → Prop)
    (act : known learned)
    (horizon : required further)
    (incomplete : ¬ known further) :
    (∃ g, known g) ∧ ¬ (∀ g, required g → known g) ∧ learned ≠ further := Aquinas.ContemplationAndItsLimits.actualization_with_respect_to_one_truth_leaves_open_another_truth learned further known required act horizon incomplete

/-- II-II.167.1, arg. 2. The objection assembles Sirach, Wisdom, Hebrews and First Samuel on the divine source and exemplar of knowledge. The earlier distinction between truth acquired and the purpose of study leaves a successful inquiry compatible with pride in its pursuit. -/
theorem the_goodness_of_knowing_a_truth_given_by_god_does_not_make_every_purpose_of_inquiry_orderly
    {A : Type}
    (acquiresTruth soughtForPride ordered : A → Prop)
    (inquiry : A)
    (truth : acquiresTruth inquiry)
    (endChosen : soughtForPride inquiry)
    (dueMeasure : ∀ a, soughtForPride a → ¬ ordered a) :
    ∃ a, acquiresTruth a ∧ ¬ ordered a := Aquinas.CuriosityAndKnowledge.knowing_a_truth_and_well_ordered_pursuit_of_it_can_diverge acquiresTruth soughtForPride ordered inquiry truth endChosen dueMeasure

/-- II-II.167.1, arg. 3. Jerome treats the youths’ acceptance of instruction and refusal of the king’s food as evidence that they distinguished their moral status. Augustine also allows a philosophical truth to be appropriated for a good use. An admissible object of study suffices against a blanket prohibition. -/
theorem daniels_students_can_receive_babylonian_learning_while_refusing_what_they_consider_defiling
    {G : Type}
    (learns receives : G → Prop)
    (teaching food : G)
    (study : learns teaching ∧ receives teaching)
    (refusal : ¬ receives food) :
    (∃ g, learns g ∧ receives g) ∧ teaching ≠ food := ⟨⟨teaching,study⟩,fun h => refusal (h ▸ study.2)⟩

/-- II-II.167.1, s. c.. Jerome’s description invokes vanity and darkness in the prolonged pursuit of dialectic or natural philosophy. The conclusion is existential. A case that fits the disordered description leaves the discipline itself outside the scope of a universal condemnation. -/
theorem jeromes_description_of_a_misordered_pursuit_yields_a_case_without_condemning_every_exercise_of_dialectic
    {A : Type}
    (intellectual vain ordered : A → Prop)
    (caseStudy : A)
    (discipline : intellectual caseStudy)
    (obsession : vain caseStudy)
    (norm : ∀ a, vain a → ¬ ordered a) :
    ∃ a, intellectual a ∧ ¬ ordered a := ⟨caseStudy,discipline,norm caseStudy obsession⟩

/-- II-II.167.1, ad 1. The reply appeals to the inquiry into beatitude. A particular truth can already be known while a truth required for full attainment remains unknown. Consequently knowing some truth cannot stand in for the complete knowledge of the highest truth. -/
theorem truths_which_perfect_the_intellect_in_part_need_not_supply_knowledge_of_the_highest_truth
    {G : Type}
    (particular highest : G)
    (known required : G → Prop)
    (knowledge : known particular)
    (perfection : required highest)
    (waiting : ¬ known highest) :
    (∃ g, known g) ∧ ¬ (∀ g, required g → known g) ∧ particular ≠ highest := Aquinas.ContemplationAndItsLimits.actualization_with_respect_to_one_truth_leaves_open_another_truth particular highest known required knowledge perfection waiting

/-- II-II.167.1, ad 2. Aquinas grants intrinsic goodness to knowing the truth and distinguishes abuse of that knowledge from the truth known. The preceding article separates intellectual success and the choice of why an inquiry is undertaken. -/
theorem a_use_of_true_knowledge_can_be_disordered_even_where_the_knowledge_has_a_good_object
    {A : Type}
    (trueResult improperAim ordered : A → Prop)
    (research : A)
    (success : trueResult research)
    (endChoice : improperAim research)
    (measure : ∀ a, improperAim a → ¬ ordered a) :
    ∃ a, trueResult a ∧ ¬ ordered a := Aquinas.WisdomsAddresseeAndTheTwoDirectionsOfStudiousnessDisputed.an_intellectually_successful_inquiry_can_still_need_a_moral_appraisal_of_why_it_was_undertaken trueResult improperAim ordered research success endChoice measure

/-- II-II.167.1, ad 3. Aquinas allows truths acquired in philosophy and condemns their deliberate misuse against the faith. Lombard’s reading of Augustine distinguishes knowledge of human things at large from the special knowledge serving faith. The additional premise about a hostile use is necessary to call this instance an abuse. -/
theorem a_knowable_human_truth_can_fall_outside_teaching_that_serves_faith_while_a_different_study_serves_it
    {S : Type}
    (idle teaching : S)
    (human knowable nourishes serves special hostile misused : S → Prop)
    (study : human idle ∧ knowable idle)
    (unrelated : ¬ serves idle)
    (instruction : human teaching ∧ nourishes teaching)
    (benefit : ∀ s, nourishes s → serves s)
    (scope : ∀ s, special s ↔ human s ∧ serves s)
    (hostility : hostile idle)
    (abuse : ∀ s, hostile s → misused s) :
    (human idle ∧ knowable idle ∧ ¬ special idle) ∧ special teaching ∧ misused idle := by
  have ranges := Lombard.knowledge_of_human_things_in_general_extends_beyond_the_knowledge_which_serves_faith idle teaching human knowable nourishes serves special study unrelated instruction benefit scope
  exact ⟨ranges.1,ranges.2.1,abuse idle hostility⟩

/-- II-II.167.2, arg. 1. The objector assigns touch and taste to lust and gluttony and infers that seeing likewise falls outside curiosity. A desire to find out about a disagreeable sensory object can be present without any liking for using it. The two motives therefore cannot be identified. -/
theorem pleasure_in_sensory_use_and_interest_in_discovering_something_can_have_different_objects
    {G : Type}
    (seeksExperience enjoysUse : G → Prop)
    (unpleasant : G)
    (interest : seeksExperience unpleasant)
    (dislike : ¬ enjoysUse unpleasant) :
    ¬ (∀ g, seeksExperience g → enjoysUse g) := fun h => dislike (h _ interest)

/-- II-II.167.2, arg. 2. The objector joins Augustine’s story of Alypius with Aristotle on the natural pleasure of representation. A particular attention can be pleasurable as representation and still draw the spectator toward cruelty. Those two judgments concern different aspects of the episode. -/
theorem enjoying_a_representation_does_not_by_itself_justify_the_attention_alypius_gives_it
    {A : Type}
    (enjoysRepresentation attractsToCruelty wellOrdered : A → Prop)
    (watching : A)
    (pleasure : enjoysRepresentation watching)
    (disposition : attractsToCruelty watching)
    (concern : ∀ a, attractsToCruelty a → ¬ wellOrdered a) :
    ∃ a, enjoysRepresentation a ∧ ¬ wellOrdered a := ⟨watching,pleasure,concern watching disposition⟩

/-- II-II.167.2, arg. 3. The objection connects Bede’s curiosity about a neighbor with Sirach’s instruction regarding one’s neighbor. The body distinguishes inquiry for good understanding from scrutiny intended to disparage. Care as a general end leaves the latter outside the approved scope. -/
theorem the_charge_to_care_for_ones_neighbor_does_not_justify_every_motive_for_scrutiny
    {A : Type}
    (understands disparages ordered : A → Prop)
    (inquiry scrutiny : A)
    (proper : understands inquiry)
    (detraction : disparages scrutiny)
    (legitimate : ∀ a, understands a → ordered a)
    (wrongful : ∀ a, disparages a → ¬ ordered a) :
    ordered inquiry ∧ ¬ ordered scrutiny := Aquinas.CuriosityAndKnowledge.sensory_attention_can_serve_either_a_due_end_or_harmful_backbiting understands disparages ordered inquiry scrutiny proper detraction legitimate wrongful

/-- II-II.167.2, s. c.. The contrary takes First John 2 together with Augustine and Bede. In this exegesis the fault of attending for the sake of a neighbor’s disparagement gives a sensory instance. The scriptural name need not restrict the vice to a desire for physical beauty. -/
theorem bedes_cases_of_spectatorship_and_fault_finding_supply_particular_objects_under_the_lust_of_the_eyes
    {A : Type}
    (attendsParticular forDisparagement vice : A → Prop)
    (scrutiny : A)
    (object : attendsParticular scrutiny)
    (motive : forDisparagement scrutiny)
    (borneInBede : ∀ a, forDisparagement a → vice a) :
    ∃ a, attendsParticular a ∧ vice a := ⟨scrutiny,object,borneInBede _ motive⟩

/-- II-II.167.2, ad 1. Augustine notes that curiosity may seek even what normally repels the senses. The objector’s distinction between touch, taste and sight cannot substitute for a distinction between motives. The earlier example already makes the difference visible. -/
theorem augustines_example_of_a_disagreeable_sensory_object_separates_the_urge_to_find_out_from_a_desire_for_pleasure
    {G : Type}
    (seeksExperience enjoysUse : G → Prop)
    (disagreeable : G)
    (curious : seeksExperience disagreeable)
    (aversion : ¬ enjoysUse disagreeable) :
    ¬ (∀ g, seeksExperience g → enjoysUse g) := pleasure_in_sensory_use_and_interest_in_discovering_something_can_have_different_objects seeksExperience enjoysUse disagreeable curious aversion

/-- II-II.167.2, ad 2. The reply restricts its censure to viewing that promotes cruelty or sexual disorder. Aristotle’s general point about pleasure in representing does not entail this effect for every representation. The example is presented as a moral assessment within Augustine’s narrative. -/
theorem the_harm_attributed_to_a_spectacle_depends_on_the_disposition_it_encourages
    {A : Type}
    (representation promotesCruelty judgedHarmful : A → Prop)
    (exampleSeen other : A)
    (caseOfAlypius : representation exampleSeen ∧ promotesCruelty exampleSeen)
    (assessment : ∀ a, promotesCruelty a → judgedHarmful a)
    (contrast : representation other ∧ ¬ promotesCruelty other) :
    judgedHarmful exampleSeen ∧ ¬ (∀ a, representation a → promotesCruelty a) := ⟨assessment _ caseOfAlypius.2,fun h => contrast.2 (h _ contrast.1)⟩

/-- II-II.167.2, ad 3. The reply contrasts Hebrews 10 on encouragement, correction under charity and due office, and the prohibition in Proverbs 24. Keeping the person observed constant leaves sharply different ends for the observer’s attention. -/
theorem attention_to_the_same_neighbors_deeds_can_aim_at_learning_correction_or_disparagement
    {A P : Type}
    (observes : A → P)
    (edifies disparages ordered : A → Prop)
    (encouragement scrutiny : A)
    (neighbor : P)
    (object : observes encouragement = neighbor ∧ observes scrutiny = neighbor)
    (exampleGiven : edifies encouragement)
    (motive : disparages scrutiny)
    (legitimate : ∀ a, edifies a → ordered a)
    (wrongful : ∀ a, disparages a → ¬ ordered a) :
    observes encouragement = observes scrutiny ∧ ordered encouragement ∧ ¬ ordered scrutiny := ⟨object.1.trans object.2.symm,legitimate _ exampleGiven,wrongful _ motive⟩

end Aquinas.TheValueOfTruthTheEndsOfEnquiryAndTheCaseOfAlypiusDisputed
