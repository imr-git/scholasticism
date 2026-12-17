import Scholasticism.Aquinas.PatienceCharitableCorrectionAndTheCausesOfInsultDisputed
import Scholasticism.Aquinas.JusticeAndDetraction

namespace Aquinas.TheSubjectOfAReportAndTheGoodOfReputationDisputed

/-- II-II.73.1, arg. 1. The objection regards the difference between what is public and private as accidental in every wrong. Its inference depends on treating this particular feature as incidental. -/
theorem the_objection_about_publicity_treats_it_as_merely_a_count_of_how_many_people_know
    {F : Type}
    (accidental specifiesKind : F → Prop)
    (audienceSize : F)
    (circumstance : accidental audienceSize)
    (criterion : ∀ f, accidental f → ¬ specifiesKind f) :
    ¬ specifiesKind audienceSize := criterion audienceSize circumstance

/-- II-II.73.1, arg. 2. The objector argues from the public character of a reputation to the impossibility of altering it by a statement made in someone’s absence. This requires identifying the knowledge of the audience with that of the subject. -/
theorem public_reputation_and_knowledge_on_the_part_of_the_person_named_are_different_relations
    {P F : Type}
    (knows : P → F → Prop)
    (hearer subject : P)
    (report : F)
    (audienceKnowledge : knows hearer report)
    (absentSubject : ¬ knows subject report) :
    ¬ (∀ p q f, knows p f → knows q f) := fun h => absentSubject (h hearer subject report audienceKnowledge)

/-- II-II.73.1, arg. 3. The objector supplies the case of truthful speech about a fault and construes detraction as subtraction from truth. The case separates loss of standing from literal falsity. -/
theorem a_factually_true_disclosure_can_lower_the_reputation_of_the_person_described
    {R : Type}
    (trueReport diminishesStanding : R → Prop)
    (disclosure : R)
    (fact : trueReport disclosure)
    (consequence : diminishesStanding disclosure) :
    ¬ (∀ r, diminishesStanding r → ¬ trueReport r) := fun h => h disclosure consequence fact

/-- II-II.73.1, s. c.. Aquinas reads the serpent comparison in Ecclesiastes 10 as applying to an injury to reputation suffered in the person’s absence. -/
theorem the_ecclesiastes_comparison_identifies_a_harm_that_can_reach_someone_before_they_know_of_it
    {C : Type}
    (harmsName subjectAware : C → Prop)
    (citedCase : C)
    (injury : harmsName citedCase)
    (text : ¬ subjectAware citedCase) :
    ∃ c, harmsName c ∧ ¬ subjectAware c := ⟨citedCase, injury, text⟩

/-- II-II.73.1, ad 1. The reply reuses the classification of involuntary wrongs in q.66. The selection proves the earlier distinction appealed to, leaving the analogy to words explicit in the reading. -/
theorem the_earlier_distinction_of_involuntary_grounds_limits_the_claim_that_public_and_private_are_always_incidental
    {A G : Type}
    (groundOfInvoluntariness : A → G)
    (theft robbery : A)
    (ignorance compulsion : G)
    (first : groundOfInvoluntariness theft = ignorance)
    (second : groundOfInvoluntariness robbery = compulsion)
    (distinctGrounds : ignorance ≠ compulsion) :
    theft ≠ robbery := Aquinas.JusticeAndPossession.ignorance_and_compulsion_are_different_grounds_of_involuntariness groundOfInvoluntariness theft robbery ignorance compulsion first second distinctGrounds

/-- II-II.73.1, ad 2. The good opinion of one hearer can be lost independently. -/
theorem one_hearer_can_change_their_estimation_while_the_other_hearer_retains_a_good_opinion :
    ∃ (before after : Bool → Prop), (∀ p, before p) ∧ ¬ after true ∧ after false :=
  ⟨fun _ => True, fun p => p = false, fun _ => True.intro, by decide, rfl⟩

/-- II-II.73.1, ad 3. Aquinas understands the subtraction as loss of good name. A true disclosure made to harm and a false allegation may therefore injure the same good. -/
theorem a_loss_of_good_name_can_result_from_a_truthful_disclosure_as_well_as_from_an_untrue_allegation
    {R : Type}
    (trueReport injuresName : R → Prop)
    (truthfulDisclosure falseAllegation : R)
    (trueCase : trueReport truthfulDisclosure)
    (falseCase : ¬ trueReport falseAllegation)
    (firstInjury : injuresName truthfulDisclosure)
    (secondInjury : injuresName falseAllegation) :
    truthfulDisclosure ≠ falseAllegation ∧ injuresName truthfulDisclosure ∧ injuresName falseAllegation := ⟨fun h => falseCase (h ▸ trueCase), firstInjury, secondInjury⟩

/-- II-II.73.2, arg. 1. The objection considers a disclosure made for a neighbor’s amendment or for public justice. A virtuous case refutes classification of every disclosure as mortal wrongdoing. -/
theorem corrective_denunciation_and_a_just_accusation_challenge_a_classification_by_disclosure_alone
    {A : Type}
    (disclosure virtuous mortal : A → Prop)
    (correction : A)
    (act : disclosure correction)
    (charity : virtuous correction)
    (virtue : ∀ a, virtuous a → ¬ mortal a) :
    ¬ (∀ a, disclosure a → mortal a) := fun h => virtue correction charity (h correction act)

/-- II-II.73.2, arg. 2. The objector combines the gloss on Proverbs 24 with the claim that at least one person abstains from mortal fault. The inference requires that the very fault under discussion occur in everyone. -/
theorem the_argument_from_universality_requires_every_person_to_commit_the_same_kind_of_fault
    {P : Type}
    (faultInQuestion mortal : P → Prop)
    (abstinent : P)
    (objectorsReading : ∀ p, faultInQuestion p)
    (exampleOfAbstinence : ¬ mortal abstinent) :
    ¬ (∀ p, faultInQuestion p → mortal p) := fun h => exampleOfAbstinence (h abstinent (objectorsReading abstinent))

/-- II-II.73.2, arg. 3. The objection cites a homily placing hasty ill-speaking among lesser faults. Its example challenges an unrestricted classification, leaving the scope of the quotation in question. -/
theorem the_passage_attributed_to_augustine_gives_a_light_fault_without_determining_every_speech_injury
    {A : Type}
    (illSpeaking minorFault : A → Prop)
    (rashRemark : A)
    (description : illSpeaking rashRemark)
    (quotedHomily : minorFault rashRemark) :
    ∃ a, illSpeaking a ∧ minorFault a := ⟨rashRemark, description, quotedHomily⟩

/-- II-II.73.2, s. c.. The contrary cites Romans 1 and the gloss warning against counting the wrong lightly merely because it consists in words. -/
theorem the_gloss_on_romans_rejects_reducing_the_gravity_of_a_wrong_simply_because_it_is_spoken
    {A : Type}
    (verbal light : A → Prop)
    (detraction : A)
    (medium : verbal detraction)
    (gloss : ¬ light detraction) :
    ¬ (∀ a, verbal a → light a) := fun h => gloss (h detraction medium)

/-- II-II.73.2, ad 1. The reply exempts appropriately ordered denunciation and accusation from detraction as formally intended. The proof makes the required difference of aim explicit. -/
theorem the_aim_of_a_just_disclosure_can_be_correction_or_public_justice_without_a_purpose_to_destroy_a_good_name
    {A : Type}
    (orderedToCorrection seeksLossOfName formalDetraction : A → Prop)
    (disclosure : A)
    (amendment : orderedToCorrection disclosure)
    (intent : ¬ seeksLossOfName disclosure)
    (formalAim : ∀ a, formalDetraction a → seeksLossOfName a) :
    orderedToCorrection disclosure ∧ ¬ formalDetraction disclosure := ⟨amendment, fun h => intent (formalAim disclosure h)⟩

/-- II-II.73.2, ad 2. The reply calls attention to the gloss’s qualification nearly. A single exception to a very widespread practice refutes universal incidence. -/
theorem almost_everyone_and_everyone_have_different_logical_force
    {P : Type}
    (engages : P → Prop)
    (affected exceptionPerson : P)
    (prevalentInstance : engages affected)
    (exceptionCase : ¬ engages exceptionPerson) :
    (∃ p, engages p) ∧ ¬ (∀ p, engages p) := ⟨⟨affected, prevalentInstance⟩, fun h => exceptionCase (h exceptionPerson)⟩

/-- II-II.73.2, ad 3. Aquinas restricts the homily to slight adverse speech from carelessness or a slip of the tongue without an intention to harm. -/
theorem a_light_unintended_remark_in_the_quoted_homily_does_not_define_deliberate_reputational_injury
    {A : Type}
    (lightAdverseRemark intendsInjury formalDetraction : A → Prop)
    (remark : A)
    (scope : lightAdverseRemark remark)
    (inadvertence : ¬ intendsInjury remark)
    (formalEnd : ∀ a, formalDetraction a → intendsInjury a) :
    lightAdverseRemark remark ∧ ¬ formalDetraction remark := ⟨scope, fun h => inadvertence (formalEnd remark h)⟩

end Aquinas.TheSubjectOfAReportAndTheGoodOfReputationDisputed
