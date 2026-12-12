import Scholasticism.Aquinas.TertiaSacramentalMinistry
import Scholasticism.Lombard.BaptismalFormAndReceptionArguments

namespace Aquinas.Tertia

/-- ST III.66.1. The sign, the intermediate reality and the ultimate effect. -/
theorem the_baptismal_character_is_both_signified_and_signifying
    (E : Type)
    (washing character grace : E)
    (signifies : E → E → Prop)
    (outerSign : signifies washing character)
    (innerSign : signifies character grace)
    : ∃ middle, signifies washing middle ∧ signifies middle grace := ⟨character, outerSign, innerSign⟩

/-- ST III.66.2. Institution and the command to receive. -/
theorem institution_of_a_rite_and_promulgation_of_its_obligation_can_occur_at_distinct_times
    (E : Type)
    (jordan afterResurrection : E)
    (confersInstitution promulgatesObligation : E → Prop)
    (institution : confersInstitution jordan)
    (command : promulgatesObligation afterResurrection)
    (dates : jordan ≠ afterResurrection)
    : ∃ x y, confersInstitution x ∧ promulgatesObligation y ∧ x ≠ y := ⟨jordan, afterResurrection, institution, command, dates⟩

/-- ST III.66.3. Water as matter. -/
theorem the_material_of_a_generally_needed_rite_is_fitting_if_available_and_significative
    (E : Type)
    (water : E)
    (readilyAvailable cleanses fittingMatter : E → Prop)
    (availability : readilyAvailable water)
    (property : cleanses water)
    (fitness : ∀ x, readilyAvailable x → cleanses x → fittingMatter x)
    : fittingMatter water := fitness water availability property

/-- ST III.66.4. Mixture and the identity of water. -/
theorem an_admixture_is_decisive_if_it_changes_the_kind_of_liquid
    (E : Type)
    (mixture : E)
    (retainsWaterKind materiallyEligible : E → Prop)
    (criterion : ∀ x, materiallyEligible x ↔ retainsWaterKind x)
    (altered : ¬ retainsWaterKind mixture)
    : ¬ materiallyEligible mixture := fun h => altered ((criterion mixture).mp h)

/-- ST III.66.5. What the baptismal words specify. -/
theorem the_words_identify_both_the_instrumental_act_and_its_principal_source
    (E : Type)
    (form : E)
    (namesMinisterialWashing invokesTrinity expressesBaptism : E → Prop)
    (act : namesMinisterialWashing form)
    (source : invokesTrinity form)
    (specification : ∀ x, namesMinisterialWashing x → invokesTrinity x → expressesBaptism x)
    : expressesBaptism form := specification form act source

/-- ST III.66.6. Baptism in the name of Christ. -/
theorem an_exceptional_apostolic_command_does_not_supply_an_ordinary_permission_to_omit_the_trinitarian_form
    (E : Type)
    (practice : E)
    (exceptionallyCommissioned ordinaryPermission : E → Prop)
    (caseInActs : exceptionallyCommissioned practice)
    (postapostolicRule : ¬ ordinaryPermission practice)
    : ¬ (∀ x, exceptionallyCommissioned x → ordinaryPermission x) := fun h => postapostolicRule (h practice caseInActs)

/-- ST III.66.7. Immersion and other ways of washing. -/
theorem a_valid_washing_without_immersion_refutes_the_claim_that_immersion_is_essential
    (E : Type)
    (pouring : E)
    (bodilyWashing immersed : E → Prop)
    (ablution : bodilyWashing pouring)
    (mode : ¬ immersed pouring)
    : ¬ (∀ x, bodilyWashing x → immersed x) := fun h => mode (h pouring ablution)

/-- ST III.66.8. The number of immersions. -/
theorem one_and_three_immersions_can_differ_in_signification_while_effecting_washing
    (one three : Nat)
    (effectsWashing : Nat → Prop)
    (single : one = 1 ∧ effectsWashing one)
    (triple : three = 3 ∧ effectsWashing three)
    : effectsWashing one ∧ effectsWashing three ∧ one ≠ three := by
  refine ⟨single.2, triple.2, ?_⟩
  rw [single.1, triple.1]
  decide

/-- ST III.66.9. The nonrepetition of baptism. -/
theorem uniqueness_of_regeneration_excludes_two_distinct_valid_baptisms_of_one_person
    (E F : Type)
    (person : E)
    (first second : F)
    (regenerates : F → E → Prop)
    (oneBirth : ∀ x a b, regenerates a x → regenerates b x → a = b)
    (initiation : regenerates first person)
    (repetition : regenerates second person)
    : first = second := oneBirth person first second initiation repetition

/-- ST III.66.10. Essentials and solemn observances. -/
theorem essentials_of_the_rite_do_not_include_every_observance_of_solemnity
    (E : Type)
    (incidental : E)
    (solemn essential : E → Prop)
    (rite : solemn incidental)
    (distinction : ¬ essential incidental)
    : ¬ (∀ x, solemn x → essential x) := fun h => distinction (h incidental rite)

/-- ST III.66.11. Water, blood and the desire for baptism. -/
theorem the_principal_cause_can_give_an_effect_without_its_ordinary_instrument
    (E : Type)
    (martyr : E)
    (ordinaryWashing participatesInPassion obtainsBaptismalEffect : E → Prop)
    (absence : ¬ ordinaryWashing martyr)
    (witness : participatesInPassion martyr)
    (effect : ∀ x, participatesInPassion x → obtainsBaptismalEffect x)
    : obtainsBaptismalEffect martyr ∧ ¬ ordinaryWashing martyr := ⟨effect martyr witness, absence⟩

/-- ST III.66.12. The comparison of the baptism of blood. -/
theorem blood_can_represent_the_sources_of_baptism_by_a_distinctive_kind_of_participation
    (E : Type)
    (martyrdom : E)
    (imitatesPassionInAct exercisesGreatLove exceptionalParticipation : E → Prop)
    (suffering : imitatesPassionInAct martyrdom)
    (charity : exercisesGreatLove martyrdom)
    (comparison : ∀ x, imitatesPassionInAct x → exercisesGreatLove x → exceptionalParticipation x)
    : exceptionalParticipation martyrdom := comparison martyrdom suffering charity

/-- ST III.67.1. The diaconal office. -/
theorem a_ministers_preparatory_office_does_not_itself_designate_the_principal_ordinary_washing
    (E : Type)
    (deacon : E)
    (assistsInSacraments ordinarilyPrincipalMinister : E → Prop)
    (office : assistsInSacraments deacon)
    (limitOfOffice : ¬ ordinarilyPrincipalMinister deacon)
    : ¬ (∀ x, assistsInSacraments x → ordinarilyPrincipalMinister x) := fun h => limitOfOffice (h deacon office)

/-- ST III.67.2. Why baptism belongs to the priestly office. -/
theorem responsibility_for_the_sacramental_whole_includes_disposition_of_its_members
    (E : Type)
    (priest : E)
    (ministersEucharist receivesMembers ordinaryBaptizer : E → Prop)
    (whole : ministersEucharist priest)
    (membership : ∀ x, ministersEucharist x → receivesMembers x)
    (entry : ∀ x, receivesMembers x → ordinaryBaptizer x)
    : ordinaryBaptizer priest := entry priest (membership priest whole)

/-- ST III.67.3. Lay ministry in necessity. -/
theorem universal_availability_in_need_rules_out_an_absolute_ordained_minister_requirement
    (E : Type)
    (layperson : E)
    (ordained canBaptizeInNeed : E → Prop)
    (status : ¬ ordained layperson)
    (mercy : canBaptizeInNeed layperson)
    : ¬ (∀ x, canBaptizeInNeed x → ordained x) := fun h => status (h layperson mercy)

/-- ST III.67.4. Women as ministers in necessity. -/
theorem the_principal_baptizer_remains_the_same_across_different_human_ministers
    (E F : Type)
    (woman man : E)
    (christ : F)
    (principal : E → F)
    (first : principal woman = christ)
    (second : principal man = christ)
    : principal woman = principal man := first.trans second.symm

/-- ST III.67.5. The case left open by Augustine. -/
theorem an_unbaptized_minister_can_act_with_the_churchs_intention_and_required_form
    (E : Type)
    (minister : E)
    (baptized intendsChurch formGiven valid : E → Prop)
    (status : ¬ baptized minister)
    (will : intendsChurch minister)
    (formula : formGiven minister)
    (sacramentalRule : ∀ x, intendsChurch x → formGiven x → valid x)
    : valid minister ∧ ¬ baptized minister := ⟨sacramentalRule minister will formula, status⟩

/-- ST III.67.6. Several ministers and one baptism. -/
theorem two_external_ministers_need_not_imply_two_principal_baptizers
    (E F : Type)
    (first second : E)
    (principal : E → F)
    (christ : F)
    (distinct : first ≠ second)
    (one : principal first = christ)
    (same : principal second = christ)
    : first ≠ second ∧ principal first = principal second := ⟨distinct, one.trans same.symm⟩

/-- ST III.67.7. The sponsor’s educational office. -/
theorem spiritual_regeneration_introduces_a_need_for_teaching_after_the_washing
    (E : Type)
    (child : E)
    (newlyRegenerated needsInstruction requiresSponsor : E → Prop)
    (birth : newlyRegenerated child)
    (development : ∀ x, newlyRegenerated x → needsInstruction x)
    (care : ∀ x, needsInstruction x → requiresSponsor x)
    : requiresSponsor child := care child (development child birth)

/-- ST III.67.8. When a sponsor is bound to act. -/
theorem accepting_the_sponsors_office_entails_care_when_ordinary_instruction_fails
    (E : Type)
    (sponsor : E)
    (acceptedOffice instructionLacking mustIntervene : E → Prop)
    (undertaking : acceptedOffice sponsor)
    (need : instructionLacking sponsor)
    (duty : ∀ x, acceptedOffice x → instructionLacking x → mustIntervene x)
    : mustIntervene sponsor := duty sponsor undertaking need

/-- ST III.66.6 arg. 1 The objection combines the Acts practice and the unity of faith and baptism, extending the apostolic practice to the present. -/
theorem the_argument_from_one_baptism_requires_an_unchanging_permission_for_the_same_invocation {Time : Type}
    (apostolic present : Time)
    (sameFaith sameBaptism : Time → Time → Prop)
    (allowed : Time → Prop)
    (acts : allowed apostolic)
    (unity : sameFaith apostolic present ∧ sameBaptism apostolic present)
    (extension : ∀ s t, sameFaith s t → sameBaptism s t → allowed s → allowed t) :
    allowed present ∧ allowed apostolic := by
  exact ⟨extension apostolic present unity.1 unity.2 acts, acts⟩

/-- ST III.66.6 arg. 2 Ambrose supplies the three persons designated in one name, which the objector treats as sufficient for the baptismal form. -/
theorem ambroses_three_referents_reach_an_ordinary_permission_only_if_intelligible_invocation_is_sufficient {Person : Type}
    (son father spirit : Person)
    (spoken indicated anointed anointer instrument : Person → Prop)
    (permitted : Prop)
    (utterance : ∀ p, spoken p ↔ p = son)
    (distinct : father ≠ son ∧ spirit ≠ son)
    (subject : anointed son)
    (agent : anointer father)
    (unction : instrument spirit)
    (subjectRule : ∀ x, anointed x → indicated x)
    (agentRule : ∀ x, anointer x → indicated x)
    (meansRule : ∀ x, instrument x → indicated x)
    (semanticCriterion : indicated father ∧ indicated son ∧ indicated spirit → permitted) :
    permitted ∧ (indicated father ∧ ¬ spoken father) := by
  have roles := Lombard.naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name son father spirit spoken indicated anointed anointer instrument utterance distinct subject agent unction subjectRule agentRule meansRule
  exact ⟨semanticCriterion ⟨roles.1.2.1, roles.1.1, roles.1.2.2⟩, roles.1.2.1, roles.2.1.2.1⟩

/-- ST III.66.6 arg. 3 Nicholas excludes a second baptism in the case of the Christ-name invocation. The objector uses the converse test that someone still lacking the sacrament would have to be baptized. -/
theorem the_nonrepetition_ruling_recognizes_the_rite_in_nicholass_case_without_a_separate_grant_for_every_case {Person : Type}
    (recipient : Person)
    (namedTrinity namedChrist received mayRepeat : Person → Prop)
    (christName : namedChrist recipient)
    (trinitarian : ∀ p, namedTrinity p → received p)
    (christForm : ∀ p, namedChrist p → received p)
    (once : ∀ p, received p → ¬ mayRepeat p)
    (ifMissing : ∀ p, ¬ received p → mayRepeat p) :
    (namedChrist recipient ∧ ¬ mayRepeat recipient) ∧ ¬ (¬ received recipient) := by
  have ruling := Lombard.accepting_either_baptismal_invocation_in_nicholass_case_excludes_a_second_baptism_on_either_ground recipient namedTrinity namedChrist received mayRepeat (Or.inr christName) trinitarian christForm once
  exact ⟨⟨christName, ruling.2.1⟩, fun missing => ruling.2.1 (ifMissing recipient missing)⟩

/-- ST III.66.6 s. c. Pelagius instructs Gaudentius to administer Trinitarian baptism where only the Lord’s name was reported. Didymus treats omission of an instituted name as a defect of the rite. -/
theorem pelagiuss_ruling_and_didymuss_argument_agree_for_a_person_who_reports_only_the_lords_name {Case : Type}
    (convert : Case)
    (onlyLord omitsName complete administerTrinitarian : Case → Prop)
    (report : onlyLord convert)
    (decree : ∀ x, onlyLord x → administerTrinitarian x)
    (speech : ∀ x, onlyLord x → omitsName x)
    (didymus : ∀ x, omitsName x → ¬ complete x) :
    (administerTrinitarian convert ∧ ¬ complete convert) ∧ ¬ (∀ x, onlyLord x → complete x) := by
  have defect := didymus convert (speech convert report)
  exact ⟨⟨decree convert report, defect⟩, fun universal => defect (universal convert report)⟩

/-- ST III.66.6 co. Under the instituted requirement for a sensible invocation, intelligible reference and inward orthodoxy are insufficient absent a dispensation. The reply allows the apostolic exception. -/
theorem a_sensible_form_or_special_dispensation_is_needed_even_where_naming_christ_indicates_the_three_persons {Person : Type}
    (son father spirit : Person)
    (spoken indicated anointed anointer instrument : Person → Prop)
    (rightFaith authorized valid : Prop)
    (utterance : ∀ p, spoken p ↔ p = son)
    (distinct : father ≠ son ∧ spirit ≠ son)
    (subject : anointed son)
    (agent : anointer father)
    (unction : instrument spirit)
    (subjectRule : ∀ x, anointed x → indicated x)
    (agentRule : ∀ x, anointer x → indicated x)
    (meansRule : ∀ x, instrument x → indicated x)
    (faith : rightFaith)
    (ordinary : ¬ authorized)
    (instituted : valid → authorized ∨ (spoken father ∧ spoken son ∧ spoken spirit)) :
    ((indicated father ∧ indicated son ∧ indicated spirit) ∧ rightFaith) ∧ ¬ valid ∧ ¬ ((indicated father ∧ indicated son ∧ indicated spirit) → rightFaith → valid) := by
  have roles := Lombard.naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name son father spirit spoken indicated anointed anointer instrument utterance distinct subject agent unction subjectRule agentRule meansRule
  have allNames := And.intro roles.1.2.1 (And.intro roles.1.1 roles.1.2.2)
  have invalid : ¬ valid := fun h => (instituted h).elim ordinary (fun all => roles.2.1.2.1 all.1)
  exact ⟨⟨allNames, faith⟩, invalid, fun sufficient => invalid (sufficient allNames faith)⟩

/-- ST III.66.6 co. Aquinas adduces the distinct visible or audible manifestations of the divine persons at Christ’s baptism, which he identifies as the origin of sanctification of Christian baptism. -/
theorem at_christs_baptism_the_voice_humanity_and_dove_exhibit_three_distinct_sensible_signs {Person Sign : Type}
    (father son spirit : Person)
    (voice flesh dove : Sign)
    (appears : Person → Sign)
    (sensible : Sign → Prop)
    (manifestations : appears father = voice ∧ appears son = flesh ∧ appears spirit = dove)
    (signs : sensible voice ∧ sensible flesh ∧ sensible dove)
    (distinctions : voice ≠ flesh ∧ voice ≠ dove ∧ flesh ≠ dove) :
    (sensible (appears father) ∧ sensible (appears son) ∧ sensible (appears spirit)) ∧ (appears father ≠ appears son ∧ appears father ≠ appears spirit ∧ appears son ≠ appears spirit) := by
  rw [manifestations.1, manifestations.2.1, manifestations.2.2]
  exact ⟨signs, distinctions⟩

/-- ST III.66.6 ad 1 The apostolic revelation honors the name of Christ in a setting where it was despised. The granting of the Spirit at invocation and the institution of ordinary baptism have separate evidential roles. -/
theorem an_apostolic_invocation_can_honor_christs_name_without_establishing_an_ordinary_license {Case : Type}
    (apostolic : Case)
    (commissioned invokesChrist spiritGiven honorsName ordinaryPermission : Case → Prop)
    (revelation : commissioned apostolic)
    (invocation : invokesChrist apostolic)
    (gift : ∀ x, commissioned x → invokesChrist x → spiritGiven x)
    (honor : ∀ x, invokesChrist x → spiritGiven x → honorsName x)
    (limit : ¬ ordinaryPermission apostolic) :
    (spiritGiven apostolic ∧ honorsName apostolic) ∧ ¬ (∀ x, commissioned x → ordinaryPermission x) := by
  have given := gift apostolic revelation invocation
  have exceptionOnly := an_exceptional_apostolic_command_does_not_supply_an_ordinary_permission_to_omit_the_trinitarian_form Case apostolic commissioned ordinaryPermission revelation limit
  exact ⟨⟨given, honor apostolic invocation given⟩, exceptionOnly⟩

/-- ST III.66.6 ad 2 Aquinas uses the anointing relations to explain the fittingness of a dispensation that preserved the intelligible content of the Gospel form. -/
theorem the_ambrosian_reading_preserves_intelligible_trinitarian_content_in_the_exceptional_invocation {Person : Type}
    (son father spirit : Person)
    (spoken indicated anointed anointer instrument : Person → Prop)
    (commissioned fitting : Prop)
    (utterance : ∀ p, spoken p ↔ p = son)
    (distinct : father ≠ son ∧ spirit ≠ son)
    (subject : anointed son)
    (agent : anointer father)
    (unction : instrument spirit)
    (subjectRule : ∀ x, anointed x → indicated x)
    (agentRule : ∀ x, anointer x → indicated x)
    (meansRule : ∀ x, instrument x → indicated x)
    (dispensation : commissioned)
    (reason : commissioned → indicated father → indicated son → indicated spirit → fitting) :
    fitting ∧ (indicated father ∧ ¬ spoken father) ∧ (indicated spirit ∧ ¬ spoken spirit) := by
  have roles := Lombard.naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name son father spirit spoken indicated anointed anointer instrument utterance distinct subject agent unction subjectRule agentRule meansRule
  exact ⟨reason dispensation roles.1.2.1 roles.1.1 roles.1.2.2, ⟨roles.1.2.1, roles.2.1.2.1⟩, ⟨roles.1.2.2, roles.2.1.2.2⟩⟩

/-- ST III.66.6 ad 3 Aquinas refers Nicholas to the first two solutions, grounding the exceptional apostolic case on commission and the intelligible Trinitarian content of the name. -/
theorem nicholass_exclusion_of_repetition_is_answered_by_distinguishing_the_apostolic_case_from_ordinary_permission {Case : Type}
    (apostolic : Case)
    (commissioned invokesChrist signifiesTrinity valid mustRepeat ordinaryPermission : Case → Prop)
    (first : commissioned apostolic)
    (practice : invokesChrist apostolic)
    (second : ∀ x, invokesChrist x → signifiesTrinity x)
    (authorized : ∀ x, commissioned x → signifiesTrinity x → valid x)
    (once : ∀ x, valid x → ¬ mustRepeat x)
    (scope : ¬ ordinaryPermission apostolic) :
    (signifiesTrinity apostolic ∧ valid apostolic ∧ ¬ mustRepeat apostolic) ∧ ¬ (∀ x, commissioned x → ordinaryPermission x) := by
  have content := second apostolic practice
  have accepted := authorized apostolic first content
  have qualified := an_exceptional_apostolic_command_does_not_supply_an_ordinary_permission_to_omit_the_trinitarian_form Case apostolic commissioned ordinaryPermission first scope
  exact ⟨⟨content, accepted, once apostolic accepted⟩, qualified⟩

end Aquinas.Tertia
