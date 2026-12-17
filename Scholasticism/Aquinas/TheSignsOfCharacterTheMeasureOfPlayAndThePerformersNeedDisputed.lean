import Scholasticism.Aquinas.PlayAndOutwardConduct
import Scholasticism.Aquinas.HumilityAndAspiration
import Scholasticism.Aquinas.CharityAndAlms
import Scholasticism.Aquinas.TheValueOfTruthTheEndsOfEnquiryAndTheCaseOfAlypiusDisputed

namespace Aquinas.TheSignsOfCharacterTheMeasureOfPlayAndThePerformersNeedDisputed

/-- II-II.168.1, arg. 1. The gloss on Psalm 44 locates the spiritual beauty of the king’s daughter in conscience. To exclude bodily expression the objection must also exclude exterior signs of interior dispositions. A sign and the good it signifies can occupy different places. -/
theorem the_interior_location_of_conscience_does_not_settle_whether_it_can_be_expressed_by_an_exterior_sign
    {S : Type}
    (interior : S → Prop)
    (expresses : S → S → Prop)
    (gesture conscience : S)
    (visibility : ¬ interior gesture)
    (hiddenGood : interior conscience)
    (sign : expresses gesture conscience) :
    gesture ≠ conscience ∧ (∃ x y, ¬ interior x ∧ interior y ∧ expresses x y) := ⟨fun h => visibility (h ▸ hiddenGood),⟨gesture,conscience,visibility,hiddenGood,sign⟩⟩

/-- II-II.168.1, arg. 2. The objector cites Aristotle against identifying virtue with a natural disposition, then appeals to native quickness or slowness. A single natural pace can enter both a deliberately moderated gait and an unmoderated gait. The propensity does not fix the chosen use. -/
theorem a_natural_disposition_to_quick_movement_can_underlie_different_deliberate_actions
    {A P : Type}
    (pace : A → P)
    (deliberate : A → Prop)
    (trained ordinary : A)
    (nativePace : P)
    (constitution : pace trained = nativePace ∧ pace ordinary = nativePace)
    (ordering : deliberate trained)
    (untrained : ¬ deliberate ordinary) :
    pace trained = pace ordinary ∧ trained ≠ ordinary := ⟨constitution.1.trans constitution.2.symm,fun h => untrained (h ▸ ordering)⟩

/-- II-II.168.1, arg. 3. The objection divides moral virtue between passions and dealings with another. Its exclusion of a gesture assumes that being distinct from a passion prevents a gesture from signifying it. Relations of signification can cross the division. -/
theorem an_action_can_signify_a_passion_without_itself_being_a_passion
    {A : Type}
    (passion : A → Prop)
    (signifies : A → A → Prop)
    (gesture affection : A)
    (outward : ¬ passion gesture)
    (inward : passion affection)
    (expression : signifies gesture affection) :
    ¬ (∀ x y, signifies x y → passion y → passion x) := fun h => outward (h _ _ expression inward)

/-- II-II.168.1, arg. 4. The objector joins the obligation of diligence in virtue with Ambrose’s rejection of studied affectation in a person’s bearing. Corrective attention can attend to movement without fabricating its appearance. This case defeats an identification of all care with affectation. -/
theorem ambroses_objection_to_affected_carriage_requires_distinguishing_two_kinds_of_attention
    {A : Type}
    (diligent feigned : A → Prop)
    (correction : A)
    (care : diligent correction)
    (sincerity : ¬ feigned correction) :
    ¬ (∀ a, diligent a → feigned a) := fun h => sincerity (h _ care)

/-- II-II.168.1, s. c.. Ambrose gives voice and gesture as examples whose measure can exhibit honorable bearing. Aquinas uses the connection between honorable beauty and virtue to infer a judgment about a specific outward act. -/
theorem ambroses_becoming_conduct_supplies_an_outward_case_relevant_to_moral_beauty
    {A : Type}
    (bodily honorable judgedByVirtue : A → Prop)
    (gesture : A)
    (visible : bodily gesture)
    (decorum : honorable gesture)
    (ruleOfBeauty : ∀ a, honorable a → judgedByVirtue a) :
    ∃ a, bodily a ∧ judgedByVirtue a := ⟨gesture,visible,ruleOfBeauty _ decorum⟩

/-- II-II.168.1, ad 1. Sirach 19 and Ambrose describe clothing, laughter and gait as indications of a disposition. The account of humility already distinguishes a monk’s words from bodily bearing while allowing them to signify one interior disposition. -/
theorem different_signs_from_speech_and_gait_can_make_the_same_disposition_recognizable
    {A P : Type}
    (signifies : A → P → Prop)
    (speech gesture : A)
    (agent : P)
    (voice : signifies speech agent)
    (gait : signifies gesture agent)
    (different : speech ≠ gesture) :
    ∃ a c p, signifies a p ∧ signifies c p ∧ a ≠ c := Aquinas.HumilityAndAspiration.a_disposition_can_be_manifested_by_different_outward_signs signifies speech gesture agent voice gait different

/-- II-II.168.1, ad 2. Ambrose grants nature a role in shaping movement. Aquinas then gives deliberate effort a corrective role. Two performances can retain the same natural disposition while correction changes which one fits the situation. -/
theorem reason_can_correct_the_expression_of_a_natural_propensity_while_the_propensity_remains
    {A P : Type}
    (impulse : A → P)
    (fitting : A → Prop)
    (corrected initial : A)
    (nativePace : P)
    (continuity : impulse corrected = nativePace ∧ impulse initial = nativePace)
    (change : fitting corrected ∧ ¬ fitting initial) :
    impulse corrected = impulse initial ∧ corrected ≠ initial := ⟨continuity.1.trans continuity.2.symm,fun h => change.2 (h ▸ change.1)⟩

/-- II-II.168.1, ad 3. Aquinas assigns truthfulness to showing one’s inward disposition and affability to regard for those with whom one lives. The same movement can express an actual disposition and affect someone present, and therefore have both moral relations. -/
theorem one_gesture_can_come_under_truthfulness_as_a_sign_and_affability_in_its_effect_on_neighbors
    {A : Type}
    (manifests affects truthConcern sociableConcern : A → Prop)
    (bearing : A)
    (expression : manifests bearing)
    (neighbor : affects bearing)
    (truthRule : ∀ a, manifests a → truthConcern a)
    (companyRule : ∀ a, affects a → sociableConcern a) :
    ∃ a, truthConcern a ∧ sociableConcern a := ⟨bearing,truthRule _ expression,companyRule _ neighbor⟩

/-- II-II.168.1, ad 4. The reply asks whether diligence corrects a disorder or manufactures a sign that contradicts the person’s actual disposition. Corrective diligence supplies the witness already distinguished in the objection. -/
theorem ambroses_demand_for_correction_and_his_rejection_of_a_counterfeit_appearance_are_consistent
    {A : Type}
    (studied feigned : A → Prop)
    (correction : A)
    (attention : studied correction)
    (integrity : ¬ feigned correction) :
    ¬ (∀ a, studied a → feigned a) := ambroses_objection_to_affected_carriage_requires_distinguishing_two_kinds_of_attention studied feigned correction attention integrity

/-- II-II.168.2, arg. 1. The objection reads Ambrose and the woe in Luke as excluding every joke. One fitting occasion outside sacred teaching suffices to defeat extension of a restriction on that office to all human conversation. -/
theorem a_restriction_on_joking_in_exposition_of_sacred_things_cannot_be_universalized_from_its_subject_alone
    {A : Type}
    (sacred permitted : A → Prop)
    (instruction conversation : A)
    (office : sacred instruction)
    (gravity : ∀ a, sacred a → ¬ permitted a)
    (recreation : permitted conversation) :
    ¬ permitted instruction ∧ ¬ sacred conversation ∧ ¬ (∀ a, ¬ permitted a) := ⟨gravity _ office,fun h => gravity _ h recreation,fun h => h _ recreation⟩

/-- II-II.168.2, arg. 2. Chrysostom cites the people’s play in Exodus. A particular instance can furnish a disordered use, while an act with a different end restores a person for useful work. The first example alone cannot prohibit every instance. -/
theorem the_fault_of_the_play_in_exodus_does_not_follow_from_its_being_play_alone
    {A : Type}
    (play wrong : A → Prop)
    (atFeast atRest : A)
    (feast : play atFeast ∧ wrong atFeast)
    (respite : play atRest ∧ ¬ wrong atRest) :
    (∃ a, play a ∧ wrong a) ∧ ¬ (∀ a, play a → wrong a) := ⟨⟨atFeast,feast⟩,fun h => respite.2 (h _ respite.1)⟩

/-- II-II.168.2, arg. 3. The objection invokes Aristotle on what play produces in its own kind and on choosing a virtuous act for an end. A chain from enjoyment through restored attention to further work makes room for both claims. -/
theorem the_direct_enjoyment_of_a_game_can_mediate_an_end_beyond_the_game
    {A : Type}
    (relieves restores furthersWork : A → Prop)
    (game : A)
    (pleasure : relieves game)
    (capacity : ∀ a, relieves a → restores a)
    (service : ∀ a, restores a → furthersWork a) :
    furthersWork game := Aquinas.PlayAndOutwardConduct.fitting_play_can_restore_finite_powers_for_further_work relieves restores furthersWork game pleasure capacity service

/-- II-II.168.2, s. c.. Augustine’s discussion of music allows the wise person to relax sustained attention at times. Aristotle names the corresponding excellence eutrapelia. The proposed instance establishes compatibility without claiming that all amusement is wise. -/
theorem augustines_occasional_respite_gives_a_counterexample_to_the_exclusion_of_play_from_wise_conduct
    {A : Type}
    (playful refreshes fitting : A → Prop)
    (respite : A)
    (recreation : playful respite ∧ refreshes respite)
    (measure : ∀ a, refreshes a → playful a → fitting a) :
    ∃ a, playful a ∧ fitting a := ⟨respite,recreation.1,measure _ recreation.2 recreation.1⟩

/-- II-II.168.2, ad 1. Cicero allows an orator to relieve an audience’s fatigue unless the dignity of the matter excludes the joke. A fitting relation to the hearer leaves the occasion as a further necessary condition. Aquinas reads Ambrose’s counsel in the context of sacred teaching. -/
theorem an_orators_fitting_use_of_humor_depends_on_the_business_as_well_as_the_condition_of_fatigued_hearers
    {A : Type}
    (fitsHearer fitsMatter fitting : A → Prop)
    (interlude : A)
    (weariness : fitsHearer interlude)
    (gravity : ¬ fitsMatter interlude)
    (condition : ∀ a, fitting a → fitsMatter a) :
    ∃ a, fitsHearer a ∧ ¬ fitting a := Aquinas.PlayAndOutwardConduct.a_gesture_can_fit_a_person_yet_fail_to_fit_an_occasion fitsHearer fitsMatter fitting interlude weariness gravity condition

/-- II-II.168.2, ad 2. Aquinas reads Chrysostom through Wisdom 15 and Cicero’s account of serious pursuits. The assessment turns on treating the pleasure as the final end. A person taking refreshment to resume work need not belong to the condemned class. -/
theorem chrysostoms_warning_applies_when_pleasure_in_play_is_made_the_end_of_life
    {A : Type}
    (usesPlay treatsAsLastEnd condemnedHere : A → Prop)
    (devotion rest : A)
    (idleness : usesPlay devotion ∧ treatsAsLastEnd devotion)
    (leisure : usesPlay rest ∧ ¬ treatsAsLastEnd rest)
    (interpretation : ∀ a, condemnedHere a ↔ treatsAsLastEnd a) :
    condemnedHere devotion ∧ ¬ condemnedHere rest := ⟨(interpretation _).2 idleness.2,fun h => leisure.2 ((interpretation _).1 h)⟩

/-- II-II.168.2, ad 3. Aristotle’s statement concerns what the act of play produces in its own species. The enjoyment in doing it can restore attention. Aquinas likens choosing this rest to choosing sleep in due relation to serious occupations. -/
theorem play_can_be_chosen_for_the_rest_afforded_by_its_pleasure_although_it_has_no_external_product
    {A : Type}
    (directProduct refreshes restores serves : A → Prop)
    (game : A)
    (noProduct : ¬ directProduct game)
    (pleasure : refreshes game)
    (capacity : ∀ a, refreshes a → restores a)
    (work : ∀ a, restores a → serves a) :
    ¬ directProduct game ∧ serves game := ⟨noProduct,the_direct_enjoyment_of_a_game_can_mediate_an_end_beyond_the_game refreshes restores serves game pleasure capacity work⟩

/-- II-II.168.3, arg. 1. The objection observes that the same utterance can be grave when made in earnest and mild or innocent in play. A playful act with wrongful matter is a counterinstance to the generalization that its playful intent excuses the entire act. -/
theorem the_fact_that_a_joke_can_remove_one_ground_of_wrong_does_not_remove_every_ground_of_wrong
    {A : Type}
    (playful wrongful fitting : A → Prop)
    (amusement : A)
    (motive : playful amusement)
    (matter : wrongful amusement)
    (norm : ∀ a, fitting a → ¬ wrongful a) :
    ∃ a, playful a ∧ ¬ fitting a := Aquinas.PlayAndOutwardConduct.a_playful_purpose_does_not_remove_a_wrong_in_the_kind_of_act playful wrongful fitting amusement motive matter norm

/-- II-II.168.3, arg. 2. The objector cannot place excessive play among the seven principal vices. Aquinas supplies an intermediate term, foolish mirth, which Gregory assigns to gluttony. A vice and a vice from which it proceeds need not have the same name. -/
theorem gregorys_list_of_capital_vices_need_not_name_excessive_play_to_give_it_a_genealogy
    {V : Type}
    (formOf daughterOf : V → V → Prop)
    (excess mirth gluttony : V)
    (classification : formOf excess mirth)
    (gregory : daughterOf mirth gluttony) :
    ∃ v, formOf excess v ∧ daughterOf v gluttony := ⟨mirth,classification,gregory⟩

/-- II-II.168.3, arg. 3. The Lives of the Fathers present a performer as a future companion of Paphnutius. Given the exemplum’s claim about his future state, membership in the profession cannot by itself imply final exclusion for every performer. -/
theorem the_juggler_in_the_account_of_paphnutius_challenges_a_universal_exclusion_of_professional_performers
    {P : Type}
    (performer sharesBeatitude : P → Prop)
    (juggler : P)
    (profession : performer juggler)
    (exemplum : sharesBeatitude juggler) :
    ¬ (∀ p, performer p → ¬ sharesBeatitude p) := fun h => h _ profession exemplum

/-- II-II.168.3, s. c.. Proverbs 14 describes sorrow mixed with laughter. The gloss calls the sorrow perpetual, and the objector uses a further theological premise restricting that consequence to mortal fault. Until that qualification is supplied, sorrow alone does not warrant the inference. -/
theorem the_gloss_on_sorrow_after_laughter_requires_a_perpetual_sorrow_to_infer_mortal_fault
    {A : Type}
    (sorrow lasting mortal : A → Prop)
    (disordered other : A)
    (gloss : sorrow disordered ∧ lasting disordered)
    (otherCase : sorrow other ∧ ¬ mortal other)
    (consequence : ∀ a, lasting a → mortal a) :
    mortal disordered ∧ ¬ (∀ a, sorrow a → mortal a) := ⟨consequence _ gloss.2,fun h => otherCase.2 (h _ otherCase.1)⟩

/-- II-II.168.3, ad 1. The reply distinguishes an act whose wrong consists entirely in an intention to offend from one already wrong in kind. In the first specified case removal of that intention suffices; the independent ground remains available in the second. -/
theorem a_playful_intention_can_remove_an_intended_insult_while_leaving_a_wrong_in_the_chosen_act
    {A : Type}
    (offendsByIntention wrongInKind wrong : A → Prop)
    (banter harmfulAct : A)
    (first : wrong banter ↔ offendsByIntention banter)
    (noInsult : ¬ offendsByIntention banter)
    (matter : wrongInKind harmfulAct)
    (rule : ∀ a, wrongInKind a → wrong a) :
    ¬ wrong banter ∧ wrong harmfulAct ∧ banter ≠ harmfulAct := by
  have acceptable : ¬ wrong banter := fun h => noInsult (first.1 h)
  have improper := rule _ matter
  exact ⟨acceptable,improper,fun h => acceptable (h ▸ improper)⟩

/-- II-II.168.3, ad 2. Gregory names foolish mirth among gluttony’s daughters. Aquinas treats immoderate play as a species of that mirth and reads the feast followed by play in Exodus as an illustration of this genealogy. -/
theorem foolish_mirth_supplies_the_intermediate_term_between_gluttony_and_excess_in_play
    {V : Type}
    (formOf daughterOf : V → V → Prop)
    (excess mirth gluttony : V)
    (classification : formOf excess mirth)
    (gregory : daughterOf mirth gluttony) :
    ∃ v, formOf excess v ∧ daughterOf v gluttony := gregorys_list_of_capital_vices_need_not_name_excessive_play_to_give_it_a_genealogy formOf daughterOf excess mirth gluttony classification gregory

/-- II-II.168.3, ad 3. Aquinas permits proportionate wages for a legitimate service and distinguishes paying to encourage a wrongful performance from feeding the same performer in extreme need. The earlier treatment of alms supplies the duty in the special case of available surplus and no timely aid. -/
theorem a_duty_to_feed_a_performer_in_extreme_need_can_coexist_with_a_prohibition_on_subsidizing_a_wrongful_performance
    {P G : Type}
    (urgent lacksOther : P → Prop)
    (surplus : G → Prop)
    (aid subsidizes : G → P → Prop)
    (permittedSubsidy : G → Prop)
    (performer : P)
    (food payment : G)
    (danger : urgent performer)
    (alone : lacksOther performer)
    (means : surplus food)
    (obligation : ∀ g p, surplus g → urgent p → lacksOther p → aid g p)
    (support : subsidizes payment performer)
    (rule : ∀ g, subsidizes g performer → ¬ permittedSubsidy g) :
    (∃ g, surplus g ∧ aid g performer) ∧ ¬ permittedSubsidy payment := ⟨Aquinas.CharityAndAlms.an_unmet_extreme_need_can_make_assistance_obligatory urgent lacksOther surplus aid performer food danger alone means obligation,rule _ support⟩

/-- II-II.168.4, arg. 1. The authority on penance requires withdrawal from amusements for the penitent. The scope of this prescription allows a case of fitting abstinence while leaving open the ill-timed refusal of measured play in common life. -/
theorem the_prescription_of_abstinence_in_penance_supplies_only_a_case_of_fitting_abstinence
    {A : Type}
    (abstains enjoined fitting : A → Prop)
    (penance obstruction : A)
    (discipline : abstains penance ∧ enjoined penance)
    (justPrescription : ∀ a, enjoined a → fitting a)
    (different : abstains obstruction ∧ ¬ fitting obstruction) :
    fitting penance ∧ ¬ (∀ a, abstains a → fitting a) := ⟨justPrescription _ discipline.2,fun h => different.2 (h _ different.1)⟩

/-- II-II.168.4, arg. 2. The objection gives Jeremiah and Tobit as commendations of abstinence. The reply assigns the first to a time of mourning and the second to avoidance of levity. Two grounds for abstention do not supply a ground for every refusal of companionship. -/
theorem jeremiahs_solitude_and_sarahs_testimony_do_not_give_every_abstention_their_particular_reason
    {A : Type}
    (abstains mourning refusesLevity : A → Prop)
    (prophet sarah rigid : A)
    (jeremiah : abstains prophet ∧ mourning prophet)
    (tobit : abstains sarah ∧ refusesLevity sarah)
    (other : abstains rigid ∧ ¬ mourning rigid ∧ ¬ refusesLevity rigid) :
    (∃ a, abstains a ∧ mourning a) ∧ (∃ a, abstains a ∧ refusesLevity a) ∧ ¬ (∀ a, abstains a → mourning a ∨ refusesLevity a) := ⟨⟨prophet,jeremiah⟩,⟨sarah,tobit⟩,fun h => (h _ other.1).elim other.2.1 other.2.2⟩

/-- II-II.168.4, arg. 3. Andronicus names austerity among the virtues. If a person accepts some fitting pleasure and refuses an excessive one, refusal of the latter cannot identify austerity with refusing every pleasure of conversation. -/
theorem the_praise_of_austerity_depends_on_which_conversational_pleasures_are_refused
    {A : Type}
    (welcomed : A → Prop)
    (fitting excessive : A)
    (accepted : welcomed fitting)
    (refused : ¬ welcomed excessive) :
    fitting ≠ excessive ∧ ¬ (∀ a, ¬ welcomed a) := ⟨fun h => refused (h ▸ accepted),fun h => h _ accepted⟩

/-- II-II.168.4, s. c.. Aristotle identifies a deficiency as well as an excess in play. The body of the article supplies the concrete relation which makes an unreasonable obstruction of companions’ measured pleasure a defect in a social virtue. -/
theorem aristotles_defect_in_play_can_be_seen_in_the_burden_imposed_on_ones_companions
    {A : Type}
    (refuses burdens sociable : A → Prop)
    (obstruction : A)
    (refusal : refuses obstruction)
    (effect : ∀ a, refuses a → burdens a)
    (friendship : ∀ a, sociable a → ¬ burdens a) :
    ¬ sociable obstruction := Aquinas.PlayAndOutwardConduct.a_defect_of_play_can_burden_other_people_in_common_life refuses burdens sociable obstruction refusal effect friendship

/-- II-II.168.4, ad 1. Aquinas treats mourning for sins as an appropriate circumstance for the penitent. His account of the vice requires falling below what reason calls for in this case. The two predicates therefore give different judgments about outwardly similar abstention. -/
theorem prescribed_mourning_supplies_a_reason_that_excludes_the_fault_of_an_unreasonable_deficiency
    {A : Type}
    (fitting abstains deficient : A → Prop)
    (mourner : A)
    (penance : abstains mourner ∧ fitting mourner)
    (measure : ∀ a, deficient a → ¬ fitting a) :
    ∃ a, abstains a ∧ ¬ deficient a := ⟨mourner,penance.1,fun h => measure _ h penance.2⟩

/-- II-II.168.4, ad 2. Jeremiah adds that he sat alone in bitterness. Sarah’s prayer in the text Aquinas reads disclaims association with the frivolous. On those qualifications a justified withdrawal may answer a time of grief or the character of particular company. -/
theorem the_following_words_in_each_biblical_testimony_supply_a_different_ground_for_abstention
    {A : Type}
    (mourning refusesLevity justified : A → Prop)
    (prophet sarah : A)
    (jeremiah : mourning prophet)
    (tobit : refusesLevity sarah)
    (circumstance : ∀ a, mourning a ∨ refusesLevity a → justified a) :
    justified prophet ∧ justified sarah := ⟨circumstance _ (Or.inl jeremiah),circumstance _ (Or.inr tobit)⟩

/-- II-II.168.4, ad 3. Aquinas restricts the definition from Andronicus to excessive or disordered conversational pleasure. If one accepts an instance of fitting pleasure, the restriction is consistent with affability and rules out a blanket refusal. -/
theorem austerity_can_refuse_every_excessive_pleasure_and_still_admit_some_fitting_pleasure
    {A : Type}
    (excessive admits : A → Prop)
    (fitting : A)
    (rule : ∀ a, excessive a → ¬ admits a)
    (conversation : admits fitting) :
    ¬ excessive fitting ∧ ¬ (∀ a, ¬ admits a) := ⟨fun h => rule _ h conversation,fun h => h _ conversation⟩

end Aquinas.TheSignsOfCharacterTheMeasureOfPlayAndThePerformersNeedDisputed
