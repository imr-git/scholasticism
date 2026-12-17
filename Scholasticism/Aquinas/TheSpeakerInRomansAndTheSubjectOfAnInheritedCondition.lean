import Scholasticism.Aquinas.AdamsSoulTheSixDaysAndAugustinesConditionalProposal
import Scholasticism.Aquinas.TheStainOfAnActAndTheObjectOfLove
import Scholasticism.Aquinas.ThePowersOfTransmissionAndTheSenseOfTouch

namespace Aquinas.TheSpeakerInRomansAndTheSubjectOfAnInheritedCondition

/-- I-II.83.1, s. c.. Aquinas on Romans 7:18 answers the Manichaean inference by distinguishing the good of grace from natural goodness. First Timothy 4:4 supplies the separate universal premise about created things. -/
theorem the_good_absent_from_the_flesh_under_pauls_qualification_need_not_be_the_good_of_its_created_nature
    {B : Type}
    (flesh mind : B)
    (created naturallyGood graceInThisRespect : B → Prop)
    (creation : created flesh)
    (paul : ∀ b, created b → naturallyGood b)
    (qualifier : ¬ graceInThisRespect flesh)
    (redeemed : graceInThisRespect mind) :
    (naturallyGood flesh ∧ ¬ graceInThisRespect flesh) ∧ flesh ≠ mind ∧ ¬ (∀ b, ¬ graceInThisRespect b → ¬ naturallyGood b) := by
  have g := paul _ creation
  exact ⟨⟨g,qualifier⟩,fun e => qualifier (e.symm ▸ redeemed),fun h => h _ qualifier g⟩

/-- I-II.83.1, ad 1. Aquinas’s Romans 7 lecture allows both Augustinian applications and prefers the second. Captivity can include consent and operation in the sinner while the person under grace experiences the movement without that consent. -/
theorem captivity_through_consent_and_captivity_as_an_unbidden_movement_can_be_attributed_to_two_speakers_without_the_same_personal_liability
    {P : Type}
    (underSin underGrace : P)
    (experiences consents carriesOut captiveWithConsent captiveThroughMovement : P → Prop)
    (first : experiences underSin ∧ consents underSin ∧ carriesOut underSin)
    (second : experiences underGrace ∧ ¬ consents underGrace)
    (operation : ∀ p, consents p → carriesOut p → captiveWithConsent p)
    (motion : ∀ p, experiences p → captiveThroughMovement p)
    (requirement : ∀ p, captiveWithConsent p → consents p) :
    (captiveWithConsent underSin ∧ captiveThroughMovement underSin) ∧ (captiveThroughMovement underGrace ∧ ¬ captiveWithConsent underGrace) ∧ ¬ (∀ p, captiveThroughMovement p → captiveWithConsent p) := by
  have n := fun h => second.2 (requirement _ h)
  have movement := motion _ second.1
  exact ⟨⟨operation _ first.2.1 first.2.2,motion _ first.1⟩,⟨movement,n⟩,fun h => n (h _ movement)⟩

/-- I-II.83.1, co.. The Romans lecture reads the Latin relative as referring either to the first person or to the prior sin. The common claim concerns origin. Personal commission by the descendant requires an additional premise excluded in the case of the child. -/
theorem two_antecedents_for_the_latin_in_quo_connect_the_descendant_to_an_origin_without_making_the_descendant_the_author_of_adams_act
    {P R : Type}
    (child : P)
    (personReading sinReading : R)
    (bornWith personallyWilled personallyBlamed : P → Prop)
    (refersToPerson refersToOffense explainsByOrigin : R → Prop)
    (birth : bornWith child)
    (noDeed : ¬ personallyWilled child)
    (authorship : ∀ p, personallyBlamed p → personallyWilled p)
    (readings : refersToPerson personReading ∧ refersToOffense sinReading)
    (viaPerson : ∀ r, refersToPerson r → explainsByOrigin r)
    (viaSin : ∀ r, refersToOffense r → explainsByOrigin r) :
    (explainsByOrigin personReading ∧ explainsByOrigin sinReading) ∧ (bornWith child ∧ ¬ personallyBlamed child) ∧ ¬ (∀ p, bornWith p → personallyBlamed p) := by
  have h := Aquinas.OriginImitationAndTheCommonNature.being_born_with_a_condition_supplies_no_personal_volition_of_that_condition child bornWith personallyWilled personallyBlamed birth noDeed authorship
  exact ⟨⟨viaPerson _ readings.1,viaSin _ readings.2⟩,h⟩

/-- I-II.83.1, ad 4. De malo IV.3 ad 3 applies the earlier solar comparison to two distinct unions. The Word is united to the flesh without being its substantial form. The soul does inform the body. The further illustration is light obscured in a cloudy medium. -/
theorem the_untarnished_ray_of_the_incarnation_argument_and_the_clouded_light_of_the_embodied_soul_use_different_relations_to_matter
    {N : Type}
    (ray word soul : N)
    (reaches cleans affected informs : N → Prop)
    (exampleRay : reaches ray ∧ cleans ray ∧ ¬ affected ray)
    (higher : ¬ affected ray → ¬ affected word)
    (unions : ¬ informs word ∧ informs soul)
    (bodyCase : informs soul → affected soul) :
    (cleans ray ∧ ¬ affected word ∧ ¬ informs word) ∧ (informs soul ∧ affected soul) ∧ ¬ (∀ x, reaches x → affected x) := by
  have h := Aquinas.TheStainOfAnActAndTheObjectOfLove.the_sunbeam_that_dries_the_filth_without_contracting_it_is_a_counterexample_to_defilement_by_contact_alone ray word reaches cleans affected exampleRay higher
  exact ⟨⟨h.1.1,h.1.2,unions.1⟩,⟨unions.2,bodyCase unions.2⟩,h.2⟩

/-- I-II.83.1, ad 5. I.90.4 draws out the proper subject required by a soul introduced as the form of a body. Aquinas then adds a distinct personal good: grace makes escape from condemnation possible. Neither consideration is supplied by the story of a liquid transferred from somewhere else. -/
theorem giving_the_soul_its_natural_embodied_beginning_and_allowing_a_gracious_rescue_do_not_require_a_preexistent_soul_facing_an_inevitable_loss
    {T B : Type}
    (beginning : T)
    (body : B)
    (introduced present : T → B → Prop)
    (recovered condemned : T → Prop)
    (possibleAfter : T → T → Prop)
    (incorporation : introduced beginning body)
    (needed : ∀ t x, introduced t x → present t x)
    (help : ∃ t, possibleAfter beginning t ∧ recovered t)
    (incompatible : ∀ t, recovered t → ¬ condemned t) :
    (present beginning body ∧ ¬ (∀ x, ¬ present beginning x)) ∧ ¬ (∀ t, possibleAfter beginning t → condemned t) := by
  have embodied := Aquinas.Prima.the_first_actuality_of_this_organic_body_requires_an_appropriate_subject_if_the_soul_is_introduced_as_its_form T B beginning body introduced present incorporation needed
  obtain ⟨t,p,r⟩ := help
  exact ⟨embodied,fun universal => incompatible _ r (universal _ p)⟩

/-- I-II.83.2, co.. The house example in De malo IV.3 locates the built form in its materials, its design in the principal agent, and acquired efficacy in the tool. The distinction clarifies how instrumental transmission can precede its effect without making the instrument its proper subject. -/
theorem the_materials_the_design_in_the_builders_mind_and_the_tools_define_three_distinct_senses_in_which_the_form_of_a_house_is_present
    {E : Type}
    (materials builder tool : E)
    (bearsForm plansForm movedByPlanner confersShape conduces : E → Prop)
    (house : bearsForm materials)
    (design : plansForm builder)
    (toolWork : movedByPlanner tool ∧ ¬ bearsForm tool)
    (chief : ∀ x, plansForm x → confersShape x)
    (instrument : ∀ x, movedByPlanner x → conduces x) :
    (bearsForm materials ∧ confersShape builder ∧ conduces tool) ∧ ¬ (∀ x, conduces x → bearsForm x) := by
  have i := instrument _ toolWork.1
  exact ⟨⟨house,chief _ design,i⟩,fun h => toolWork.2 (h _ i)⟩

/-- I-II.83.3, s. c.. In De conceptu virginali 29 Anselm considers the same cognitive inability before and after baptism. After forgiveness an inability remaining without personal fault excuses the present lack of an act of justice. His account of the debt distinguishes the two states. -/
theorem anselms_baptized_infant_can_remain_unable_to_perform_the_deliberate_act_of_justice_after_the_original_liability_has_been_remitted
    {S : Type}
    (prior baptized : S)
    (canUnderstand personallyKeeps charged forgiven lacksDue : S → Prop)
    (infancy : ¬ canUnderstand prior ∧ ¬ canUnderstand baptized)
    (exercise : ∀ s, personallyKeeps s → canUnderstand s)
    (inherited : lacksDue prior)
    (obligation : ∀ s, lacksDue s → charged s)
    (remission : forgiven baptized)
    (pardon : ∀ s, forgiven s → ¬ charged s) :
    (¬ personallyKeeps prior ∧ charged prior) ∧ (¬ personallyKeeps baptized ∧ ¬ charged baptized) ∧ ¬ (∀ s, ¬ personallyKeeps s → charged s) := by
  have before := fun h => infancy.1 (exercise _ h)
  have after := fun h => infancy.2 (exercise _ h)
  have released := pardon _ remission
  exact ⟨⟨before,obligation _ inherited⟩,⟨after,released⟩,fun all => released (all _ after)⟩

/-- I-II.83.4, s. c.. Augustine, City of God XIV.24, starts with common voluntary use of the hands and reports rare voluntary ear movements. The exception rebuts an inference from present ordinary absence to an absolute limit. The claim about the originally bestowed gift remains theological. -/
theorem unusual_voluntary_control_of_the_ears_excludes_inferring_a_fixed_limit_of_human_possibility_from_what_is_usual_in_present_experience
    {P : Type}
    (usual exceptional : P)
    (movesEars movesHands human : P → Prop)
    (ordinary : human usual ∧ movesHands usual ∧ ¬ movesEars usual)
    (caseReported : human exceptional ∧ movesEars exceptional) :
    (movesHands usual ∧ ¬ movesEars usual) ∧ (∃ p, human p ∧ movesEars p) ∧ ¬ (∀ p, human p → ¬ movesEars p) := ⟨ordinary.2,⟨_,caseReported⟩,fun h => h _ caseReported.1 caseReported.2⟩

/-- I-II.83.1, co.. Aquinas takes the genealogy of Luke 3 as proof of real material descent. The Romans lecture distinguishes ordinary seminal origin from the exceptional active principle of Christ’s conception. The genealogical premise alone therefore does not imply transmission of the inherited fault. -/
theorem christs_descent_from_adam_tests_the_scope_of_the_participation_asserted_in_the_lecture_on_romans_five
    {P : Type}
    (ordinary christ : P)
    (material seminal bearsOriginal : P → Prop)
    (descent : material ordinary ∧ material christ)
    (sources : seminal ordinary ∧ ¬ seminal christ)
    (requirement : ∀ p, bearsOriginal p → seminal p)
    (inheritance : ∀ p, material p → seminal p → bearsOriginal p) :
    (bearsOriginal ordinary ∧ material christ ∧ ¬ bearsOriginal christ) ∧ ordinary ≠ christ ∧ ¬ (∀ p, material p → seminal p) := by
  have h := Aquinas.MaterialDescentAndTheActiveLineOfGeneration.sharing_corporeal_substance_and_sharing_a_seminal_principle_are_two_distinguishable_senses_of_presence_in_an_ancestor ordinary christ material seminal descent sources
  exact ⟨⟨inheritance _ h.1.1 sources.1,h.1.2.1,fun b => sources.2 (requirement _ b)⟩,h.1.2.2,h.2⟩

end Aquinas.TheSpeakerInRomansAndTheSubjectOfAnInheritedCondition
