import Scholasticism.Aquinas.CommunicatingExcellenceAndJudgingTheWorkOfMinisters

namespace Aquinas.IntentionFaithAndTheMoralObjectOfMinistry

/-- III.64.8, arg. 1. The objection models the minister on an inanimate instrument receiving all its motion from the principal. The model has to exclude the minister’s own voluntary determination to act for the conclusion to follow. -/
theorem an_instrument_that_contributes_no_voluntary_motion_cannot_require_an_independent_intention
    {E : Type}
    (minister : E)
    (voluntaryMotion needsIntention : E → Prop)
    (passiveOnly : ¬ voluntaryMotion minister)
    (presupposition : ∀ x, needsIntention x → voluntaryMotion x) :
    ¬ needsIntention minister := fun h => passiveOnly (presupposition _ h)

/-- III.64.8, ad 1. In a voluntary minister the movement of the body is also directed through the will. The minister can intend the act of Christ and the Church precisely as a subordinate agent. A lifeless instrument supplies the comparison with motion alone. -/
theorem a_living_instrument_can_be_moved_by_the_principal_and_also_voluntarily_order_its_own_action
    {E : Type}
    (minister water : E)
    (moved voluntarilySubmits : E → Prop)
    (human : moved minister ∧ voluntarilySubmits minister)
    (element : moved water ∧ ¬ voluntarilySubmits water) :
    (moved minister ∧ voluntarilySubmits minister) ∧ ¬ (∀ x, moved x → voluntarilySubmits x) := ⟨human,fun all => element.2 (all _ element.1)⟩

/-- III.64.8, arg. 2. The objection moves from the privacy of intention to an epistemic consequence for a recipient. The inference requires that knowing one received a sacrament require direct knowledge of the minister’s inward state. -/
theorem the_inaccessibility_of_anothers_private_intention_would_exclude_certainty_if_only_immediate_access_could_justify_recognition
    {P : Type}
    (recipient : P)
    (knowsMind canRecognize : P → Prop)
    (privacy : ¬ knowsMind recipient)
    (access : ∀ p, canRecognize p → knowsMind p) :
    ¬ canRecognize recipient := fun h => privacy (access _ h)

/-- III.64.8, ad 2. Aquinas reports a proposal that a defect might be supplied by Christ for the infant or by faith for the adult. He distinguishes justification from the character, then prefers the ecclesial intention expressed in the words unless a contrary intention is expressed outwardly. The argument records that public criterion. -/
theorem an_outward_ecclesial_profession_can_support_recognition_without_claiming_access_to_the_ministers_unexpressed_mind
    {C : Type}
    (ordinary contrary : C)
    (churchWords outwardContrary recognized : C → Prop)
    (usual : churchWords ordinary ∧ ¬ outwardContrary ordinary)
    (contraryCase : churchWords contrary ∧ outwardContrary contrary)
    (positive : ∀ c, churchWords c → ¬ outwardContrary c → recognized c)
    (limit : ∀ c, outwardContrary c → ¬ recognized c) :
    recognized ordinary ∧ ¬ (∀ c, churchWords c → recognized c) := ⟨positive _ usual.1 usual.2,fun all => limit _ contraryCase.2 (all _ contraryCase.1)⟩

/-- III.64.8, arg. 3. The objection observes the minister thinking about something else. Treating current attentiveness as a necessary condition of all intention would make distraction alone sufficient to exclude the needed intention. -/
theorem momentary_distraction_would_erase_intention_if_only_a_current_act_of_attention_counted
    {C : Type}
    (interval : C)
    (presentlyAttentive intends : C → Prop)
    (distracted : ¬ presentlyAttentive interval)
    (currentOnly : ∀ c, intends c → presentlyAttentive c) :
    ¬ intends interval := fun h => distracted (currentOnly _ h)

/-- III.64.8, ad 3. Aquinas calls the earlier intention habitual in this passage and relies on the force of the first intention in the continuing action. He still requires the minister to strive for attention. Distraction without abandonment supplies the counterexample to the proposed necessity of continuous attention. -/
theorem a_prior_intention_continuing_to_govern_an_act_can_survive_an_interval_of_involuntary_distraction
    {C : Type}
    (act : C)
    (initiallyIntended continues presentlyAttentive valid : C → Prop)
    (first : initiallyIntended act)
    (sameAct : continues act)
    (lapse : ¬ presentlyAttentive act)
    (persists : ∀ c, initiallyIntended c → continues c → valid c) :
    valid act ∧ ¬ (∀ c, valid c → presentlyAttentive c) := by
  have rite := persists _ first sameAct
  exact ⟨rite,fun all => lapse (all _ rite)⟩

/-- III.64.8, s. c.. The contrast is between an intended operation and a chance occurrence of the same exterior features. On the article’s rule about acts outside intention, a sacramental operation cannot be assigned to an unintended coincidence. -/
theorem the_deliberate_character_of_the_rite_excludes_treating_its_sacramental_determination_as_a_coincidence
    {C : Type}
    (rite : C)
    (intended accidental : C → Prop)
    (order : ¬ accidental rite)
    (chance : ∀ c, ¬ intended c → accidental c) :
    intended rite := Classical.byContradiction (fun absent => order (chance _ absent))

/-- III.64.9, arg. 1. Augustine is invoked on faith directing intention. The objection needs every sacramental intention to be impossible without the minister’s own correct belief. The two conditions then imply the objection’s conclusion. -/
theorem faith_directing_intention_does_not_make_personal_orthodoxy_necessary_without_a_converse_about_every_relevant_intention
    {P : Type}
    (minister : P)
    (valid intends believes : P → Prop)
    (need : ∀ p, valid p → intends p)
    (converse : ∀ p, intends p → believes p)
    (error : ¬ believes minister) :
    ¬ valid minister := fun h => error (converse _ (need _ h))

/-- III.64.9, ad 1. Aquinas distinguishes an error about another proposition, an error about the value of the rite and intention to carry out the Church’s act. The parallel in Lombard IV.6 compares two outwardly matching cases under a common error and with different intentions. Only one of the cases warrants the baptismal conclusion under the stated conditions. -/
theorem a_ministers_error_and_a_real_intention_to_enact_the_churchs_rite_can_coexist
    {A : Type}
    (empty sincere : A)
    (fullExterior mistaken intends valid mayRepeat : A → Prop)
    (forms : fullExterior empty ∧ fullExterior sincere)
    (errors : mistaken empty ∧ mistaken sincere)
    (intentions : ¬ intends empty ∧ intends sincere)
    (necessary : ∀ a, valid a → intends a)
    (sufficient : ∀ a, fullExterior a → intends a → valid a)
    (once : ∀ a, valid a → ¬ mayRepeat a) :
    (mistaken sincere ∧ valid sincere ∧ ¬ mayRepeat sincere) ∧ (fullExterior empty ∧ ¬ valid empty) ∧ ¬ (∀ a, mistaken a → mayRepeat a) := Lombard.the_distinction_between_faith_and_baptismal_intention_preserves_the_validity_of_an_erring_ministers_solemn_act empty sincere fullExterior mistaken intends valid mayRepeat forms errors intentions necessary sufficient once

/-- III.64.9, arg. 2. The objection cites Cyprian’s denial and Leo’s account of the interruption of sacrifice and chrism at Alexandria. The latter text also appears in Lombard IV.25. Its factual report alone cannot fix the capacity of all who ministered there. Two interpretations of authorization demonstrate the underdetermination. -/
theorem leos_report_of_interrupted_rites_at_alexandria_is_consistent_with_different_accounts_of_ministerial_power
    {P : Type}
    (alexandria : P)
    (offering chrism : P → Prop)
    (report : ¬ offering alexandria ∧ ¬ chrism alexandria) :
    (∃ authorized : P → Prop, (∀ p, offering p ∨ chrism p → authorized p) ∧ authorized alexandria) ∧ (∃ authorized : P → Prop, (∀ p, offering p ∨ chrism p → authorized p) ∧ ¬ authorized alexandria) := Lombard.the_interruption_of_public_rites_at_alexandria_alone_does_not_decide_ministerial_power alexandria offering chrism report

/-- III.64.9, ad 2. Aquinas distinguishes those who fail to preserve the Church’s form, those who preserve it and the situation of a recipient knowingly participating in separation. The argument in Lombard IV.25 gives a corresponding distinction between validity of the rite and its fruit for that person. Aquinas invokes Fulgentius under Augustine’s name, interprets Leo by the fruit and rejects Cyprian’s denial of the sacrament itself. -/
theorem a_form_preserved_in_a_rite_can_coexist_with_the_recipient_lacking_its_saving_fruit
    {R P : Type}
    (rite : R)
    (recipient : P)
    (keepsForm valid : R → Prop)
    (unworthy receivesFruit : R → P → Prop)
    (form : keepsForm rite)
    (recognition : ∀ r, keepsForm r → valid r)
    (state : unworthy rite recipient)
    (obstacle : ∀ r p, unworthy r p → ¬ receivesFruit r p) :
    valid rite ∧ ¬ receivesFruit rite recipient ∧ ¬ (∀ r p, valid r → receivesFruit r p) := Lombard.the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient rite recipient keepsForm valid unworthy receivesFruit form recognition state obstacle

/-- III.64.9, arg. 3. The objection appeals to 2 John and Titus on avoiding the teacher of error. Taking separation as loss of authorization gives loss of power only with an additional necessity relation between lawful exercise and ability. -/
theorem the_prohibition_of_communion_would_remove_capacity_to_confer_only_if_permission_were_necessary_for_capacity
    {P : Type}
    (separated : P)
    (permitted hasCapacity : P → Prop)
    (discipline : ¬ permitted separated)
    (identification : ∀ p, hasCapacity p → permitted p) :
    ¬ hasCapacity separated := fun h => discipline (identification _ h)

/-- III.64.9, ad 3. Aquinas uses indelibility from the preceding question to separate permission from power. The minister who exercises the retained capacity in defiance of the prohibition can confer the rite and incur fault. A recipient’s possible excuse through ignorance is a further qualification. -/
theorem suspension_can_remove_permission_for_an_act_while_the_sacramental_character_retains_its_capacity
    {P : Type}
    (minister : P)
    (character permitted confers culpable : P → Prop)
    (office : character minister)
    (prohibited : ¬ permitted minister)
    (exercise : ∀ p, character p → confers p)
    (disorder : ∀ p, confers p → ¬ permitted p → culpable p) :
    (confers minister ∧ culpable minister) ∧ ¬ (∀ p, character p → permitted p) := by
  have rite := exercise _ office
  exact ⟨⟨rite,disorder _ rite prohibited⟩,fun all => prohibited (all _ office)⟩

/-- III.64.9, s. c.. Augustine against Petilian distinguishes the abiding sanctity of the sacrament from its different fruit in recipients, including apostates who return. Two recipients sharing the sacrament and differing in conduct disprove a rule measuring its presence by their common moral condition. -/
theorem augustines_unchanged_sacrament_can_be_present_in_two_subjects_with_different_conduct
    {P : Type}
    (one other : P)
    (receives walksWell : P → Prop)
    (first : receives one ∧ walksWell one)
    (second : receives other ∧ ¬ walksWell other) :
    (receives one ∧ receives other) ∧ ¬ (∀ p, receives p → walksWell p) := ⟨⟨first.1,second.1⟩,fun all => second.2 (all _ second.1)⟩

/-- III.64.10, arg. 1. The Church intends both the sacrament and its good use. The objection treats agreement with the first as necessarily involving agreement with the second at the level of the minister’s purpose. -/
theorem conformity_to_the_churchs_intention_concerning_the_rite_implies_rectitude_of_every_end_only_with_a_transfer_rule
    {P : Type}
    (minister : P)
    (intendsRite intendsGoodUse valid : P → Prop)
    (first : ∀ p, valid p → intendsRite p)
    (transfer : ∀ p, intendsRite p → intendsGoodUse p)
    (ulterior : ¬ intendsGoodUse minister) :
    ¬ valid minister := fun h => ulterior (transfer _ (first _ h))

/-- III.64.10, ad 1. Aquinas distinguishes the rectitude that determines the sacramental act from the good use relevant to the minister’s merit. The general result on perverse ulterior intention applies with a genuine intention to perform the rite and a further culpable purpose. -/
theorem a_rite_truly_intended_by_the_minister_can_be_valid_even_when_the_ministers_further_end_is_culpable
    {P : Type}
    (minister : P)
    (intendsRite evilEnd valid culpable : P → Prop)
    (near : intendsRite minister)
    (remote : evilEnd minister)
    (rite : ∀ p, intendsRite p → valid p)
    (moral : ∀ p, evilEnd p → culpable p) :
    valid minister ∧ culpable minister := Aquinas.Tertia.an_evil_further_purpose_can_follow_a_valid_sacramental_intention P minister intendsRite evilEnd valid culpable near remote rite moral

/-- III.64.10, arg. 2. The objection ranks the ulterior purpose as morally worse than play and transfers the failure of the simulated performance. The transfer requires validity to decrease monotonically with the moral gravity of a distinct further end. -/
theorem the_a_fortiori_from_a_playful_pretense_to_an_evil_ulterior_aim_requires_moral_gravity_to_order_invalidation
    {A : Type}
    (pretense evilAim : A)
    (worse : A → A → Prop)
    (valid : A → Prop)
    (gravity : worse evilAim pretense)
    (simulation : ¬ valid pretense)
    (monotone : ∀ a b, worse a b → valid a → valid b) :
    ¬ valid evilAim := fun h => simulation (monotone _ _ gravity h)

/-- III.64.10, ad 2. Aquinas classifies a performance meant only as a jest through the absence of the proximate intention. Lombard IV.6 c.5 distinguishes Augustine’s reservation about a wholly staged case from the school’s negative ruling under the intentional criterion. This result gives the conditional exclusion without imputing that ruling to Augustine. -/
theorem play_that_excludes_the_intended_rite_differs_from_an_ulterior_end_after_a_genuinely_intended_rite
    {A : Type}
    (theatrical : A)
    (immerses formula intends approved affirmed denied : A → Prop)
    (water : immerses theatrical)
    (words : formula theatrical)
    (play : ¬ intends theatrical)
    (requirement : ∀ a, approved a → intends a)
    (reservation : ¬ affirmed theatrical ∧ ¬ denied theatrical) :
    (¬ affirmed theatrical ∧ ¬ denied theatrical) ∧ ¬ approved theatrical ∧ ¬ (∀ a, immerses a → formula a → approved a) := Lombard.augustines_suspension_of_judgment_about_an_entirely_playful_act_is_distinct_from_the_schools_negative_determination theatrical immerses formula intends approved affirmed denied water words play requirement reservation

/-- III.64.10, arg. 3. Luke 11 supplies the image of a darkened whole. The objection interprets the minister’s corrupt action as an intrinsic corruption of the sacrament. With the premise of the sacrament’s inviolability this would exclude the proposed coincidence. -/
theorem the_objection_from_the_darkened_eye_requires_the_fault_of_the_agent_to_taint_the_sacrament_itself
    {C : Type}
    (act : C)
    (rite evilAim corrupted : C → Prop)
    (fault : evilAim act)
    (extension : ∀ a, evilAim a → corrupted a)
    (inviolable : ∀ a, rite a → ¬ corrupted a) :
    ¬ rite act := fun h => inviolable _ h (extension _ fault)

/-- III.64.10, ad 3. The same delivery of alms may be commanded by the giver for a right end and executed by a messenger pursuing a bad end. Assigning the ethical defect to its own subject preserves the transfer of the gift. This explains Aquinas’s difference between the minister’s operation and Christ’s. -/
theorem a_messengers_bad_intention_need_not_alter_the_givers_intention_or_the_actual_delivery_of_alms
    {P A : Type}
    (giver messenger : P)
    (alms : A)
    (carries : P → A → Prop)
    (rightEnd badEnd : P → Prop)
    (gift : carries messenger alms)
    (sender : rightEnd giver)
    (perverse : badEnd messenger)
    (contrary : ∀ p, badEnd p → ¬ rightEnd p) :
    (carries messenger alms ∧ rightEnd giver) ∧ messenger ≠ giver := ⟨⟨gift,sender⟩,fun same => contrary _ perverse (same ▸ sender)⟩

/-- III.64.10, s. c.. The contrary argument includes a perverse intention under the minister’s personal malice. Its strength depends on the qualification then made in the determination, that this malice concerns a further purpose while the rite itself is intended. -/
theorem a_fault_counted_as_personal_malice_would_leave_validity_intact_under_the_earlier_result
    {P : Type}
    (minister : P)
    (personalMalice intendsRite valid : P → Prop)
    (fault : personalMalice minister)
    (near : intendsRite minister)
    (conditions : ∀ p, intendsRite p → valid p) :
    valid minister ∧ personalMalice minister := ⟨conditions _ near,fault⟩

end Aquinas.IntentionFaithAndTheMoralObjectOfMinistry
