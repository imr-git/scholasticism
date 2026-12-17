import Scholasticism.Lombard.AncestralDisorderArguments
import Scholasticism.Aquinas.PassionsInChrist

namespace Aquinas.SinDisorderedAppetiteAndPrivativeIgnorance

/-- III.15.1, arg. 1. The objection couples Jesus’ quotation on the cross with the psalm’s first-person language of offenses. It assumes an unchanging personal referent. -/
theorem the_psalms_first_person_confession_implies_personal_guilt_if_the_one_uttering_it_is_always_the_bearer_of_the_fault
    {P : Type}
    (christ : P)
    (utters bearsFault : P → Prop)
    (cross : utters christ)
    (reading : ∀ p, utters p → bearsFault p) :
    bearsFault christ := reading christ cross

/-- III.15.1, ad 1. The first rule of Tyconius allows a switch of referent within the voice of Christ and the Church. Speaking their words as head does not ascribe the members’ guilt to him. -/
theorem the_head_may_utter_the_members_words_of_fault_without_himself_being_the_person_who_committed_it
    {P : Type}
    (head member : P)
    (speaksFor : P → P → Prop)
    (bearsFault uttersConfession : P → Prop)
    (union : speaksFor head member)
    (membersFault : bearsFault member)
    (representation : ∀ p q, speaksFor p q → bearsFault q → uttersConfession p)
    (innocent : ¬ bearsFault head) :
    (uttersConfession head ∧ bearsFault member) ∧ ¬ (∀ p, uttersConfession p → bearsFault p) := by
  have h := representation head member union membersFault
  exact ⟨⟨h,membersFault⟩,fun all => innocent (all head h)⟩

/-- III.15.1, arg. 2. The objection subsumes Christ’s Adamic descent under an unspecified form of original presence. Romans 5 supplies the rule read in that unrestricted sense. -/
theorem the_unqualified_original_presence_in_adam_read_into_romans_would_extend_inherited_fault_to_christ
    {P : Type}
    (christ : P)
    (descended originallyInAdam inherited : P → Prop)
    (flesh : descended christ)
    (reading : ∀ p, descended p → originallyInAdam p)
    (romans : ∀ p, originallyInAdam p → inherited p) :
    inherited christ := romans christ (reading christ flesh)

/-- III.15.1, ad 2. Augustine separates the flesh received from the Virgin from the mode of conception. Lombard’s counterexample refutes material descent alone as a rule of inherited fault, here applied to Aquinas’s distinction of material and active derivation. -/
theorem material_descent_from_adam_remains_when_the_seminal_mode_required_for_inheritance_is_absent
    {P : Type}
    (christ : P)
    (material seminal inherited fromVirgin : P → Prop)
    (birth : fromVirgin christ)
    (substance : ∀ p, fromVirgin p → material p)
    (conception : ¬ seminal christ)
    (transmission : ∀ p, inherited p → seminal p) :
    material christ ∧ ¬ inherited christ ∧ ¬ (∀ p, material p → inherited p) := by
  have flesh := substance christ birth
  exact ⟨flesh,Lombard.christs_descent_defeats_an_unqualified_inference_from_adamic_flesh_to_inherited_fault christ material seminal inherited flesh conception transmission⟩

/-- III.15.1, arg. 3. Hebrews 2 associates help for the tempted with Christ’s suffering temptation. The objection extends the correspondence from temptation to committing sin. -/
theorem the_inference_from_succor_to_personal_sin_needs_a_rule_that_the_helper_has_undergone_the_sufferers_very_fault
    {A : Type}
    (fault : A)
    (need givesAid undergone : A → Prop)
    (humanNeed : need fault)
    (mediator : ∀ a, need a → givesAid a)
    (sameness : ∀ a, givesAid a → undergone a) :
    undergone fault := sameness fault (mediator fault humanNeed)

/-- III.15.1, arg. 4. The objection recognizes divine action as effective. Its inference still requires deciding what is predicated by Paul’s expression. -/
theorem being_made_sin_in_second_corinthians_implies_personal_guilt_only_if_sin_denotes_a_fault_of_the_victim
    {P : Type}
    (christ : P)
    (calledSin madeSo personallyGuilty : P → Prop)
    (paul : calledSin christ)
    (efficacy : ∀ p, calledSin p → madeSo p)
    (reading : ∀ p, madeSo p → personallyGuilty p) :
    personallyGuilty christ := reading christ (efficacy christ paul)

/-- III.15.1, ad 4. The priests’ eating sins in Hosea is read as eating offerings for sin. In the same sense the one handed over for many in Isaiah can be called sin while innocent. -/
theorem the_sacrificial_reading_of_sin_in_hosea_and_paul_does_not_ascribe_the_offense_to_the_victim
    {P : Type}
    (christ : P)
    (victim namedSin guilty : P → Prop)
    (offering : victim christ)
    (sacrificialIdiom : ∀ p, victim p → namedSin p)
    (innocence : ¬ guilty christ) :
    (namedSin christ ∧ ¬ guilty christ) ∧ ¬ (∀ p, namedSin p → guilty p) := by
  have h := sacrificialIdiom christ offering
  exact ⟨⟨h,innocence⟩,fun all => innocence (all christ h)⟩

/-- III.15.1, arg. 5. The appeal to Augustine’s exemplar is joined with the need of the penitent. The objection presupposes that only a penitent for a personal offense could supply the example. -/
theorem the_requirement_of_an_example_for_penitents_implies_personal_sin_if_modeling_penance_requires_ones_own_offense
    {P : Type}
    (christ : P)
    (exemplarOfPenance guilty : P → Prop)
    (needExample : Prop)
    (need : needExample)
    (office : needExample → exemplarOfPenance christ)
    (restriction : ∀ p, exemplarOfPenance p → guilty p) :
    guilty christ := restriction christ (office need)

/-- III.15.1, ad 5. The reply identifies voluntarily accepting penalty as the trait the penitent can imitate. The same trait can be exemplified by bearing a penalty for others. -/
theorem voluntary_bearing_of_penalty_for_others_exemplifies_the_praiseworthy_element_in_penance
    {P : Type}
    (christ : P)
    (suffersForOthers acceptsPenalty exemplifies guilty : P → Prop)
    (passion : suffersForOthers christ)
    (voluntary : ∀ p, suffersForOthers p → acceptsPenalty p)
    (imitation : ∀ p, acceptsPenalty p → exemplifies p)
    (innocent : ¬ guilty christ) :
    (exemplifies christ ∧ ¬ guilty christ) ∧ ¬ (∀ p, exemplifies p → guilty p) := by
  have h := imitation christ (voluntary christ passion)
  exact ⟨⟨h,innocent⟩,fun all => innocent (all christ h)⟩

/-- III.15.1, s. c.. John 8:46 asks who convicts the speaker. The inference from no true allegation to sinlessness requires that any actual fault be open to such a true charge. -/
theorem the_challenge_in_john_excludes_a_fault_on_the_reading_that_any_fault_could_be_truly_brought_home
    {F : Type}
    (actual convictable : F → Prop)
    (john : ¬ (∃ f, convictable f))
    (truth : ∀ f, actual f → convictable f) :
    ¬ (∃ f, actual f) := fun ⟨f,h⟩ => john ⟨f,truth f h⟩

/-- III.15.2, arg. 1. The objection treats the two weaknesses as effects of one lost gift. To reverse the inference from a bodily effect back to that cause it requires a converse premise. -/
theorem bodily_passibility_and_disordered_appetite_follow_together_only_if_the_first_always_implies_loss_of_original_justice
    (passible lostJustice rebellious : Prop)
    (body : passible)
    (converse : passible → lostJustice)
    (lowerPowers : lostJustice → rebellious) :
    rebellious := lowerPowers (converse body)

/-- III.15.2, ad 1. Aquinas distinguishes the lower sensitive powers which can answer to reason from bodily processes outside its control. Complete order in appetite therefore need not remove bodily passibility. -/
theorem natural_obedience_of_sensitive_appetite_to_reason_differs_from_the_bodys_exposure_to_suffering
    {M : Type}
    (appetite bodilyProcess : M)
    (subjectToReason obeys passible : M → Prop)
    (lower : subjectToReason appetite)
    (virtue : ∀ m, subjectToReason m → obeys m)
    (body : passible bodilyProcess ∧ ¬ subjectToReason bodilyProcess) :
    (obeys appetite ∧ passible bodilyProcess) ∧ appetite ≠ bodilyProcess := ⟨⟨virtue appetite lower,body.1⟩,fun e => body.2 (e ▸ lower)⟩

/-- III.15.2, arg. 2. Damascene gives genuine natural activity of the flesh. The objection reads the gloss’s concupiscence without distinguishing orderly desires for food and rest. -/
theorem the_flesh_desiring_what_it_finds_pleasant_entails_the_fomes_only_if_every_such_desire_is_disordered
    {M : Type}
    (hunger : M)
    (natural pleasantDesire fomes : M → Prop)
    (body : natural hunger)
    (inclination : ∀ m, natural m → pleasantDesire m)
    (glossReading : ∀ m, pleasantDesire m → fomes m) :
    fomes hunger := glossReading hunger (inclination hunger body)

/-- III.15.2, arg. 3. Galatians describes the flesh opposing the spirit. The crown of Second Timothy and Revelation supports the inference only if there are no other opponents relevant to victory. -/
theorem the_victors_crown_entails_internal_rebellion_only_if_every_victory_is_over_ones_own_disordered_appetite
    {P : Type}
    (christ : P)
    (crowned victorious internalFomes : P → Prop)
    (revelation : crowned christ)
    (combat : ∀ p, crowned p → victorious p)
    (enemy : ∀ p, victorious p → internalFomes p) :
    internalFomes christ := enemy christ (combat christ revelation)

/-- III.15.2, ad 3. The reply distinguishes external contest from the internal resistance prevented by the highest strength of spirit. There is still a victory under that ordering. -/
theorem victory_over_an_external_adversary_can_coexist_with_the_spirits_complete_government_of_sensitive_appetite
    {P : Type}
    (christ : P)
    (ordered internallyResists externalVictory crowned : P → Prop)
    (strength : ordered christ)
    (order : ∀ p, ordered p → ¬ internallyResists p)
    (opponents : externalVictory christ)
    (victory : ∀ p, externalVictory p → crowned p) :
    (crowned christ ∧ ¬ internallyResists christ) ∧ ¬ (∀ p, crowned p → internallyResists p) := by
  have c := victory christ opponents
  have h := order christ strength
  exact ⟨⟨c,h⟩,fun all => h (all christ c)⟩

/-- III.15.2, s. c.. Matthew 1:20 supplies the origin of the conception. Aquinas takes the Spirit to exclude both sin and the inclination to sin which defines the fomes. -/
theorem matthews_attribution_of_the_birth_to_the_spirit_reaches_the_fomes_through_a_premise_about_disordered_inclination
    {P : Type}
    (christ : P)
    (conceivedOfSpirit disordered hasFomes : P → Prop)
    (matthew : conceivedOfSpirit christ)
    (sanctity : ∀ p, conceivedOfSpirit p → ¬ disordered p)
    (definitionOfFomes : ∀ p, hasFomes p → disordered p) :
    ¬ hasFomes christ := fun h => sanctity christ matthew (definitionOfFomes christ h)

/-- III.15.3, arg. 1. Damascene calls the assumed nature ignorant and servile. The objection moves from what its natural power provides to the actual condition of the person assuming it. -/
theorem assuming_a_nature_lacking_natural_foreknowledge_yields_actual_ignorance_only_if_no_other_principle_supplies_it
    {P : Type}
    (christ : P)
    (human lacksNaturally ignorant : P → Prop)
    (incarnation : human christ)
    (damascene : ∀ p, human p → lacksNaturally p)
    (transfer : ∀ p, lacksNaturally p → ignorant p) :
    ignorant christ := transfer christ (damascene christ incarnation)

/-- III.15.3, ad 1. Damascene is read of the nature in its species. John 1 gives fullness in the incarnate Word. The presence of a gift defeats a transfer from deficiency of the natural source alone. -/
theorem knowledge_from_personal_union_can_exceed_the_information_available_from_human_nature_as_such
    {O : Type}
    (future : O)
    (naturallyKnown revealed known : O → Prop)
    (specific : ¬ naturallyKnown future)
    (fullness : revealed future)
    (union : ∀ x, revealed x → known x) :
    (known future ∧ ¬ naturallyKnown future) ∧ ¬ (∀ x, ¬ naturallyKnown x → ¬ known x) := by
  have h := union future fullness
  exact ⟨⟨h,specific⟩,fun all => all future specific h⟩

/-- III.15.3, arg. 2. The objector construes the Pauline expression as lacking the knowledge whose absence constitutes ignorance. The reply distinguishes knowing by commission and simple recognition. -/
theorem pauls_claim_that_christ_knew_no_sin_implies_a_cognitive_deficiency_if_knowledge_by_experience_exhausts_knowledge_of_it
    {O : Type}
    (fault : O)
    (experienced known : O → Prop)
    (paul : ¬ experienced fault)
    (reading : ∀ x, known x → experienced x) :
    ¬ known fault := fun h => paul (reading fault h)

/-- III.15.3, arg. 3. The objection reads the prophecy of naming father and mother as identifying an interval of human existence in which that ability to know was absent. -/
theorem isaiahs_temporal_clause_yields_ignorance_only_if_it_places_a_time_of_personal_human_existence_before_knowledge
    {T : Type}
    (human knowsParents : T → Prop)
    (beforeNaming : T → Prop)
    (chronology : ∃ t, human t ∧ beforeNaming t)
    (reading : ∀ t, beforeNaming t → ¬ knowsParents t) :
    ∃ t, human t ∧ ¬ knowsParents t := by
  obtain ⟨t,h,b⟩ := chronology
  exact ⟨t,h,reading t b⟩

/-- III.15.3, ad 3. Augustine interprets Isaiah by the Magi and their gifts before the child spoke human words. The interpretive distinction is between possessing and manifesting knowledge. -/
theorem the_magi_can_arrive_before_the_child_utters_the_names_without_deciding_when_he_knows_them
    {T : Type}
    (visit : T)
    (knows uttersNames receivesGifts : T → Prop)
    (magi : receivesGifts visit)
    (infancy : ¬ uttersNames visit)
    (knowledge : knows visit) :
    (receivesGifts visit ∧ knows visit ∧ ¬ uttersNames visit) ∧ ¬ (∀ t, knows t → uttersNames t) := ⟨⟨magi,knowledge,infancy⟩,fun all => infancy (all visit knowledge)⟩

/-- III.15.3, s. c.. Luke 1 describes illumination of those in darkness and the shadow of death. The principle of the counterargument concerns the respect in which one removes ignorance. -/
theorem illuminating_those_in_darkness_requires_the_illuminator_to_possess_the_light_he_gives
    {O : Type}
    (supplies known ignorant : O → Prop)
    (mission : ∀ x, supplies x)
    (light : ∀ x, supplies x → known x)
    (privation : ∀ x, ignorant x → ¬ known x) :
    ∀ x, ¬ ignorant x := fun x h => privation x h (light x (mission x))

end Aquinas.SinDisorderedAppetiteAndPrivativeIgnorance
