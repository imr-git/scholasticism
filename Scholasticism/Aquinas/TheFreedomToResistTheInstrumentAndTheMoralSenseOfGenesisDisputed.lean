import Scholasticism.Aquinas.TemptationAndProvidence
import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.OriginalPrivilegesTheTreeOfLifeAndTheOpeningOfTheEyesDisputed

namespace Aquinas.TheFreedomToResistTheInstrumentAndTheMoralSenseOfGenesisDisputed

/-- II-II.165.1, arg. 1. The objection appeals to Matthew 25 concerning a common final penalty. The human and angelic falls in the theological narrative can share such a penalty while differing as to an external suggestion. Equal outcomes do not make every antecedent equal. -/
theorem two_offenses_can_incur_the_same_final_penalty_without_having_the_same_external_occasion
    {A P : Type}
    (penalty : A → P)
    (externallySuggested : A → Prop)
    (angel human : A)
    (matthew : penalty angel = penalty human)
    (angelic : ¬ externallySuggested angel)
    (humanCase : externallySuggested human) :
    ¬ (∀ a b, penalty a = penalty b → (externallySuggested a ↔ externallySuggested b)) := fun h => angelic ((h _ _ matthew).2 humanCase)

/-- II-II.165.1, arg. 2. The objection reasons from foreknowledge to the inappropriateness of permitting the trial. The body allows a person to face the temptation without its necessitating consent. Knowing the actual outcome does not yet supply that necessity. -/
theorem knowledge_that_a_free_person_will_consent_does_not_of_itself_remove_the_power_to_resist
    {P : Type}
    (tempted resistsByChoice necessaryConsent : P → Prop)
    (person : P)
    (occasion : tempted person)
    (power : resistsByChoice person)
    (alternative : ∀ p, resistsByChoice p → ¬ necessaryConsent p) :
    ∃ p, tempted p ∧ ¬ necessaryConsent p := Aquinas.TemptationAndProvidence.permission_to_be_tried_is_compatible_with_the_ability_to_resist tempted resistsByChoice necessaryConsent person occasion power alternative

/-- II-II.165.1, arg. 3. The objector cites Proverbs 16 about enemies being brought to peace. Treating opposition as a penalty before any fault would require every opposition to involve the difficulty that makes it punitive. -/
theorem reconciliation_with_enemies_as_a_reward_does_not_make_every_prior_encounter_a_punishment
    {P : Type}
    (facesTrial resistsWithoutDifficulty punitiveBurden : P → Prop)
    (innocent : P)
    (challenge : facesTrial innocent)
    (ease : resistsWithoutDifficulty innocent)
    (penal : ∀ p, punitiveBurden p → ¬ resistsWithoutDifficulty p) :
    ∃ p, facesTrial p ∧ ¬ punitiveBurden p := ⟨innocent,challenge,fun h => penal _ h ease⟩

/-- II-II.165.1, s. c.. The contrary quotes Sirach 34 on what the untried know. Experience gained by one who resists exposes the gap between undergoing the trial and being guilty through consent. A specific capacity to stand is a theological premise in the original state. -/
theorem sirachs_appeal_to_experience_distinguishes_being_tried_from_having_failed_the_trial
    {P : Type}
    (hears consents guilty : P → Prop)
    (hearer : P)
    (trial : hears hearer)
    (resistance : ¬ consents hearer)
    (responsibility : ∀ p, guilty p → consents p) :
    (¬ guilty hearer) ∧ ¬ (∀ p, hears p → guilty p) := Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted hearer hears consents guilty trial resistance responsibility

/-- II-II.165.1, ad 1. The reply invokes James 1 and the source’s ordering of natures. A corrupted superior is posited for the human case. If an angel’s only superior is God and God does not solicit evil, no superior supplies that kind of suggestion in the angelic case. -/
theorem the_narrative_distinguishes_an_available_corrupt_superior_from_a_good_superior_who_does_not_entice_to_evil
    {B : Type}
    (superior solicits : B → B → Prop)
    (god angel : B)
    (supreme : ∀ x, superior x angel → x = god)
    (james : ¬ solicits god angel) :
    ¬ (∃ x, superior x angel ∧ solicits x angel) := fun ⟨x,above,tempts⟩ => james (supreme x above ▸ tempts)

/-- II-II.165.1, ad 2. Aquinas explicitly joins the foreknown fall and the foreknown ability of the will to resist. His argument requires distinguishing what occurs from what is necessary. It does not identify the actual and the resisted course. -/
theorem the_ability_to_refuse_remains_while_the_actual_consent_is_foreknown
    {C : Type}
    (actual alternative : C)
    (consents available : C → Prop)
    (foreseen : consents actual)
    (freedom : available alternative ∧ ¬ consents alternative) :
    consents actual ∧ (∃ c, available c ∧ ¬ consents c) ∧ actual ≠ alternative := ⟨foreseen,⟨alternative,freedom⟩,fun eq => freedom.2 (eq ▸ foreseen)⟩

/-- II-II.165.1, ad 3. The reply locates the penal element in having to resist with difficulty. Under the special condition ascribed to innocence, resistance was available without that burden. The preceding argument therefore yields a trial lacking this penal feature. -/
theorem a_trial_resistible_without_difficulty_need_not_be_a_penalty_before_any_fault
    {P : Type}
    (facesTrial easy penalBurden : P → Prop)
    (innocent : P)
    (encounter : facesTrial innocent)
    (ease : easy innocent)
    (penal : ∀ p, penalBurden p → ¬ easy p) :
    ∃ p, facesTrial p ∧ ¬ penalBurden p := reconciliation_with_enemies_as_a_reward_does_not_make_every_prior_encounter_a_punishment facesTrial easy penalBurden innocent encounter ease penal

/-- II-II.165.2, arg. 1. The objection invokes a medieval rank of angel, human, man and woman. Even if an assumed priority constrained principal agency, extending it to every instrument would require a further rule equating their roles. The theorem concerns the transfer of an ordering only. -/
theorem an_order_ascribed_to_natures_cannot_settle_the_direction_in_which_every_instrument_operates
    {B : Type}
    (assists higher : B → B → Prop)
    (helper recipient : B)
    (narrative : assists helper recipient)
    (rank : ¬ higher helper recipient) :
    ¬ (∀ a b, assists a b → higher a b) := fun h => rank (h _ _ narrative)

/-- II-II.165.2, arg. 2. The objector says a suggestion can occur without a visible creature and raises the question for innocence. Lombard shows how the suggestion to Judas can lack a visible encounter. That existential possibility does not specify the narrative mode in Genesis. -/
theorem one_story_of_an_inward_suggestion_does_not_entail_that_every_temptation_uses_the_inward_mode
    {P : Type}
    (judas : P)
    (suggested outward visible : P → Prop)
    (narrative : suggested judas)
    (inward : ¬ outward judas)
    (unseen : ¬ visible judas) :
    suggested judas ∧ ¬ (∀ p, suggested p → outward p ∨ visible p) := Lombard.judass_inward_suggestion_does_not_require_the_tempters_visible_or_local_approach judas suggested outward visible narrative inward unseen

/-- II-II.165.2, arg. 3. The objector supposes that a different animal might be more attractive. Even granting the proposed ranking, the inference about which means should have been used depends on its availability under divine permission. -/
theorem the_comparison_of_animals_by_attractiveness_assumes_the_speaker_could_choose_any_of_them
    {B : Type}
    (preferable permitted : B → Prop)
    (other : B)
    (appearance : preferable other)
    (restricted : ¬ permitted other) :
    ¬ (∀ x, preferable x → permitted x) := fun h => restricted (h other appearance)

/-- II-II.165.2, arg. 4. The objection treats attributed prudence, speech and punishment as requiring a rational animal. Lombard II.21 also distinguishes the speaking agent from the permitted instrument. Within that exegesis the animal need not take authorship of the utterance. -/
theorem speech_attributed_to_an_animal_does_not_make_the_animal_the_rational_author_of_what_is_said
    {B : Type}
    (devil serpent : B)
    (speaksThrough : B → B → Prop)
    (rational author : B → Prop)
    (through : speaksThrough devil serpent)
    (animal : ¬ rational serpent)
    (authorship : ∀ x, author x → rational x) :
    speaksThrough devil serpent ∧ ¬ author serpent := Lombard.the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author devil serpent speaksThrough rational author through animal authorship

/-- II-II.165.2, s. c.. The contrary attributes to Augustine an allegory of sensory suggestion, delight in lower reason and consent in higher reason. Lombard II.24 transmits and explains the same figure. The rational offices are distinguishable while belonging to one mind. -/
theorem the_augustinian_figure_of_two_rational_offices_does_not_require_two_rational_subjects
    {O M : Type}
    (higher lower : O)
    (bearer : O → M)
    (attendsEternal : O → Prop)
    (unity : bearer higher = bearer lower)
    (contemplation : attendsEternal higher)
    (temporal : ¬ attendsEternal lower) :
    higher ≠ lower ∧ bearer higher = bearer lower := Lombard.distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower bearer attendsEternal unity contemplation temporal

/-- II-II.165.2, ad 1. The reply appeals to a hierarchy of gender and to human association in its reconstruction of the narrative. The formal distinction concerns the rank rule for the two causal roles. The historical gender ranking is not needed as a mathematical premise. -/
theorem the_principal_agent_and_an_instrument_are_assessed_under_different_conditions_in_the_sources_account
    {B : Type}
    (principal instrument ranksAbove : B → B → Prop)
    (agent helper recipient : B)
    (cause : principal agent recipient)
    (mediation : instrument helper recipient)
    (rule : ∀ x y, principal x y → ranksAbove x y)
    (limit : ¬ ranksAbove helper recipient) :
    ranksAbove agent recipient ∧ ¬ (∀ x y, instrument x y → ranksAbove x y) := ⟨rule _ _ cause,fun h => limit (h _ _ mediation)⟩

/-- II-II.165.2, ad 2. Aquinas claims that the greater access required to act upon imagination was unavailable before the Fall and confines this episode to external suggestion. The distinct conditions explain why the later case of Judas cannot simply be transferred. -/
theorem a_bar_on_an_inward_change_of_imagination_leaves_an_exterior_suggestion_available
    {C : Type}
    (inward externalSuggestion changesImagination : C → Prop)
    (firstTrial : C)
    (appearance : externalSuggestion firstTrial)
    (originalLimit : ¬ changesImagination firstTrial)
    (condition : ∀ c, inward c → changesImagination c) :
    externalSuggestion firstTrial ∧ ¬ inward firstTrial := ⟨appearance,fun h => originalLimit (condition _ h)⟩

/-- II-II.165.2, ad 3. The reply follows Augustine in saying that the serpent was used because this was the instrument permitted. Given the unique permission and the restriction to permitted means, anything used must be the serpent. The claim concerns Augustine’s exegesis. -/
theorem a_unique_permitted_instrument_excludes_a_free_choice_among_all_apparently_attractive_instruments
    {B : Type}
    (permitted used : B → Prop)
    (serpent : B)
    (permission : ∀ x, permitted x → x = serpent)
    (limit : ∀ x, used x → permitted x) :
    ∀ x, used x → x = serpent := fun x h => permission x (limit x h)

/-- II-II.165.2, ad 4. Aquinas compares speech through the serpent with Balaam’s donkey. Lombard’s distinction between agent and instrument preserves the attribution of rational authorship. The moral reading takes the offspring of the woman as the good work resisting a bad suggestion. Attributing consent to the hearer requires more than merely receiving that suggestion. -/
theorem an_utterance_through_the_serpent_leaves_rational_authorship_with_the_agent_and_the_resisted_suggestion_without_assent
    {B P : Type}
    (actor animal : B)
    (speaksThrough : B → B → Prop)
    (rational authors : B → Prop)
    (hearer : P)
    (receives assents guiltyOfAssent : P → Prop)
    (narration : speaksThrough actor animal)
    (instrument : ¬ rational animal)
    (authorship : ∀ x, authors x → rational x)
    (badSuggestion : receives hearer)
    (goodWorkOfResistance : ¬ assents hearer)
    (imputability : ∀ p, guiltyOfAssent p → assents p) :
    (speaksThrough actor animal ∧ ¬ authors animal) ∧ (¬ guiltyOfAssent hearer ∧ ¬ (∀ p, receives p → guiltyOfAssent p)) := ⟨Lombard.the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author actor animal speaksThrough rational authors narration instrument authorship,Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted hearer receives assents guiltyOfAssent badSuggestion goodWorkOfResistance imputability⟩

end Aquinas.TheFreedomToResistTheInstrumentAndTheMoralSenseOfGenesisDisputed
