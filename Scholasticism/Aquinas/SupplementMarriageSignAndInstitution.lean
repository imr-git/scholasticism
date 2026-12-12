import Scholasticism.Aquinas.SupplementReasonAndConjugalIntention

namespace Aquinas.Supplement

/-- ST Suppl. 42.1. The absent candidate for form (objection 1). -/
theorem the_absence_of_an_essential_priestly_blessing_excludes_sacramental_form_only_if_that_blessing_is_its_only_candidate
    (E : Type)
    (blessing : E)
    (essentialForm : E → Prop)
    (sacrament : Prop)
    (dispensable : ¬ essentialForm blessing)
    (soleCandidate : ∀ x, essentialForm x → x = blessing)
    (formRequired : sacrament → ∃ x, essentialForm x)
    : ¬ sacrament := fun h => (formRequired h).elim (fun x hx => dispensable (soleCandidate x hx ▸ hx))

/-- ST Suppl. 42.1. Hugh’s definition and the material element (objection 2). -/
theorem hughs_material_element_requirement_would_exclude_marriage_if_it_always_meant_a_physical_element_distinct_from_the_agents_acts
    (E : Type)
    (marriage : E)
    (hasElement sacrament : E → Prop)
    (absence : ¬ hasElement marriage)
    (materialDefinition : ∀ x, sacrament x → hasElement x)
    : ¬ sacrament marriage := fun h => absence (materialDefinition marriage h)

/-- ST Suppl. 42.1. Which feature of the Passion gives conformity? (objection 3). -/
theorem pleasure_would_block_connection_with_the_passion_only_if_conformity_were_confined_to_suffering
    (E : Type)
    (marriage : E)
    (painful conforms efficacious : E → Prop)
    (contrast : ¬ painful marriage)
    (narrowConformity : ∀ x, conforms x → painful x)
    (source : ∀ x, efficacious x → conforms x)
    : ¬ efficacious marriage := fun h => contrast (narrowConformity marriage (source marriage h))

/-- ST Suppl. 42.1. A sign of Christ and the Church (objection 4). -/
theorem failure_to_cause_the_union_of_christ_and_the_church_would_exclude_marriage_only_if_every_signified_reality_were_caused
    (E F : Type)
    (marriage : E)
    (christChurchUnion : F)
    (signifies effects : E → F → Prop)
    (sacrament : E → Prop)
    (figure : signifies marriage christChurchUnion)
    (noCausation : ¬ effects marriage christChurchUnion)
    (blanketRule : ∀ x y, sacrament x → signifies x y → effects x y)
    : ¬ sacrament marriage := fun h => noCausation (blanketRule marriage christChurchUnion h figure)

/-- ST Suppl. 42.1. Repeatability and an intermediate reality (objection 5). -/
theorem repeatability_excludes_the_intermediate_reality_only_if_it_must_be_an_indelible_character
    (E : Type)
    (marriage : E)
    (repeatable character intermediate : E → Prop)
    (canRepeat : repeatable marriage)
    (indelible : ∀ x, character x → ¬ repeatable x)
    (identification : ∀ x, intermediate x → character x)
    : ¬ intermediate marriage := fun h => indelible marriage (identification marriage h) canRepeat

/-- ST Suppl. 42.1. The referent in Ephesians 5 (contrary argument 1). -/
theorem the_epistle_names_marriage_a_sacrament_under_the_authors_reading_of_its_referent
    (E : Type)
    (marriage referent : E)
    (namedSacrament : E → Prop)
    (paulineText : namedSacrament referent)
    (interpreted : referent = marriage)
    : namedSacrament marriage := interpreted ▸ paulineText

/-- ST Suppl. 42.1. A sign of a sacred reality (contrary argument 2). -/
theorem the_sacred_sign_definition_and_the_spousal_figure_supply_the_minor_and_major_of_the_contrary
    (E F : Type)
    (marriage : E)
    (union : F)
    (sacred : F → Prop)
    (signifies : E → F → Prop)
    (sacrament : E → Prop)
    (figure : signifies marriage union)
    (sacredReality : sacred union)
    (definitionBySign : ∀ x, (∃ y, signifies x y ∧ sacred y) → sacrament x)
    : sacrament marriage := definitionBySign marriage ⟨union, figure, sacredReality⟩

/-- ST Suppl. 42.1. Words of consent and the priest’s blessing (reply 1). -/
theorem consent_words_can_supply_essential_form_without_the_priestly_blessing_being_essential
    (E : Type)
    (consentWords blessing : E)
    (essentialForm sacramentalBlessing : E → Prop)
    (formOfConsent : essentialForm consentWords)
    (priest : sacramentalBlessing blessing ∧ ¬ essentialForm blessing)
    : (∃ s, essentialForm s) ∧ (∃ s, sacramentalBlessing s ∧ ¬ essentialForm s) := ⟨⟨consentWords, formOfConsent⟩, ⟨blessing, priest⟩⟩

/-- ST Suppl. 42.1. Penance as the comparison for matter (reply 2). -/
theorem the_participants_sensible_acts_can_supply_matter_in_both_penance_and_marriage
    (E F : Type)
    (penance marriage : E)
    (penitentialAct consentAct : F)
    (perceptible : F → Prop)
    (constitutive suppliesMatter : F → E → Prop)
    (acts : perceptible penitentialAct ∧ perceptible consentAct)
    (constitution : constitutive penitentialAct penance ∧ constitutive consentAct marriage)
    (rule : ∀ act rite, perceptible act → constitutive act rite → suppliesMatter act rite)
    : suppliesMatter penitentialAct penance ∧ suppliesMatter consentAct marriage := ⟨rule penitentialAct penance acts.1 constitution.1, rule consentAct marriage acts.2 constitution.2⟩

/-- ST Suppl. 42.1. Charity as the point of resemblance (reply 3). -/
theorem shared_charity_gives_one_respect_of_conformity_without_a_shared_penal_experience
    (E F : Type)
    (marriage passion : E)
    (charity pain : F)
    (exhibits : E → F → Prop)
    (selfGift : exhibits passion charity ∧ exhibits marriage charity)
    (penalContrast : exhibits passion pain ∧ ¬ exhibits marriage pain)
    : (∃ r, exhibits passion r ∧ exhibits marriage r) ∧ ¬ (∀ r, exhibits passion r → exhibits marriage r) := ⟨⟨charity, selfGift⟩, fun h => penalContrast.2 (h pain penalContrast.1)⟩

/-- ST Suppl. 42.1. What the sign contains and what it figures (reply 4). -/
theorem the_rule_for_effecting_contained_reality_does_not_imply_effecting_everything_figured
    (E : Type)
    (grace spousalUnion : E)
    (signified contained caused : E → Prop)
    (graceRole : signified grace ∧ contained grace)
    (unionRole : signified spousalUnion ∧ ¬ caused spousalUnion)
    (criterion : ∀ x, signified x → contained x → caused x)
    : caused grace ∧ ¬ (∀ x, signified x → caused x) ∧ ¬ contained spousalUnion := ⟨criterion grace graceRole.1 graceRole.2, fun h => unionRole.2 (h spousalUnion unionRole.1), fun h => unionRole.2 (criterion spousalUnion unionRole.1 h)⟩

/-- ST Suppl. 42.1. Three levels of the sacrament (reply 5). -/
theorem the_visible_acts_generate_a_bond_that_itself_signifies_and_has_a_further_effect
    (E : Type)
    (consentActs bond grace spousalUnion : E)
    (produces signifies : E → E → Prop)
    (contained : E → Prop)
    (visibleEffect : produces consentActs bond)
    (intermediate : signifies bond grace ∧ contained grace)
    (furtherFigure : signifies bond spousalUnion ∧ ¬ contained spousalUnion)
    : (∃ x, produces consentActs x ∧ signifies x grace) ∧ (∃ x, signifies bond x ∧ contained x) ∧ (∃ x, signifies bond x ∧ ¬ contained x) := ⟨⟨bond, visibleEffect, intermediate.1⟩, ⟨grace, intermediate⟩, ⟨spousalUnion, furtherFigure⟩⟩

/-- ST Suppl. 42.2. Does a natural good require institution? (objection 1). -/
theorem the_natural_law_argument_excludes_institution_only_if_every_specification_is_already_fixed_by_nature
    (E : Type)
    (marriage : E)
    (natural needsInstitution : E → Prop)
    (previous : natural marriage)
    (unqualified : ∀ x, natural x → ¬ needsInstitution x)
    : ¬ needsInstitution marriage := unqualified marriage previous

/-- ST Suppl. 42.2. Medicine before a disease (objection 2). -/
theorem the_medicine_argument_excludes_a_pre_fall_institution_only_if_each_institution_is_an_answer_to_sin
    (E : Type)
    (beforeFall : E)
    (wound presentMarriage : E → Prop)
    (innocence : ¬ wound beforeFall)
    (solelyMedicinal : ∀ t, presentMarriage t → wound t)
    : ¬ presentMarriage beforeFall := fun h => innocence (solelyMedicinal beforeFall h)

/-- ST Suppl. 42.2. Whether one institution is enough (objection 3). -/
theorem a_later_institution_rules_out_an_earlier_one_only_if_institution_is_unique_without_respect_to_end
    (E : Type)
    (earlier laterTime : E)
    (institution : E → Prop)
    (distinctPeriods : earlier ≠ laterTime)
    (laterInstitution : institution laterTime)
    (uniqueness : ∀ x y, institution x → institution y → x = y)
    : ¬ institution earlier := fun h => distinctPeriods (uniqueness earlier laterTime h laterInstitution)

/-- ST Suppl. 42.2. Speaker and addressee in Genesis (objection 4). -/
theorem adams_specific_words_and_a_command_also_given_to_animals_leave_no_divine_institution_under_a_restrictive_rule_of_evidence
    (E : Type)
    (wordsOfAdam commonCommand : E)
    (expresslyDivine specificallyMarital : E → Prop)
    (speaker : ¬ expresslyDivine wordsOfAdam)
    (address : ¬ specificallyMarital commonCommand)
    (exhausts : ∀ x, expresslyDivine x ∧ specificallyMarital x → x = wordsOfAdam ∨ x = commonCommand)
    : ¬ (∃ x, expresslyDivine x ∧ specificallyMarital x) := fun h => h.elim (fun x hx => (exhausts x hx).elim (fun eq => speaker (eq ▸ hx.1)) (fun eq => address (eq ▸ hx.2)))

/-- ST Suppl. 42.2. Institution by Christ (objection 5). -/
theorem the_new_laws_beginning_excludes_an_earlier_origin_only_if_marriage_has_one_aspect_of_institution
    (E : Type)
    (marriage : E)
    (newLaw earlierInstitution : E → Prop)
    (newLawStatus : newLaw marriage)
    (exclusivity : ∀ x, newLaw x → ¬ earlierInstitution x)
    : ¬ earlierInstitution marriage := exclusivity marriage newLawStatus

/-- ST Suppl. 42.2. The beginning in Matthew 19 (contrary argument 1). -/
theorem matthews_appeal_to_creation_grounds_an_institution_at_the_beginning_under_the_spousal_reading
    (E : Type)
    (beginning : E)
    (originalPair divineInstitution : E → Prop)
    (matthew : originalPair beginning)
    (interpretationOfPair : ∀ t, originalPair t → divineInstitution t)
    : divineInstitution beginning := interpretationOfPair beginning matthew

/-- ST Suppl. 42.2. The good of offspring in innocence (contrary argument 2). -/
theorem the_original_need_for_procreation_supplies_a_reason_for_marriage_independent_of_sin
    (E : Type)
    (innocence : E)
    (needsProcreation hasReasonToInstitute : E → Prop)
    (need : needsProcreation innocence)
    (institutionForEnd : ∀ t, needsProcreation t → hasReasonToInstitute t)
    : hasReasonToInstitute innocence := institutionForEnd innocence need

inductive MarriageInstitutionAspect where
  | procreation | remedyForSin | eligiblePersons | christAndChurch | domesticFriendship
  deriving DecidableEq

inductive MarriageInstitutionSetting where
  | innocence | lawOfNatureAfterFall | mosaicLaw | newLaw | civilLaw
  deriving DecidableEq

def marriageInstitutionSetting : MarriageInstitutionAspect → MarriageInstitutionSetting
  | .procreation => .innocence
  | .remedyForSin => .lawOfNatureAfterFall
  | .eligiblePersons => .mosaicLaw
  | .christAndChurch => .newLaw
  | .domesticFriendship => .civilLaw
def sacramentalInstitutionRespect : MarriageInstitutionAspect → Bool
  | .remedyForSin | .eligiblePersons | .christAndChurch => true
  | .procreation | .domesticFriendship => false

theorem the_five_aspects_of_marriage_have_distinct_institutional_settings_and_the_middle_three_have_sacramental_respect (a c : MarriageInstitutionAspect) :
    (marriageInstitutionSetting a = marriageInstitutionSetting c ↔ a = c) ∧
    (sacramentalInstitutionRespect a = true ↔
      a = .remedyForSin ∨ a = .eligiblePersons ∨ a = .christAndChurch) := by
  cases a <;> cases c <;> decide

/-- ST Suppl. 42.2. Natural law and positive determination (reply 1). -/
theorem a_general_natural_requirement_to_punish_wrongdoing_does_not_determine_one_sanction_for_all_offenses
    (E F : Type)
    (offenseA offenseB : E)
    (sanction : E → F)
    (punishable : E → Prop)
    (commonRule : punishable offenseA ∧ punishable offenseB)
    (positiveDeterminations : sanction offenseA ≠ sanction offenseB)
    : ¬ (∀ x y, punishable x → punishable y → sanction x = sanction y) := fun h => positiveDeterminations (h offenseA offenseB commonRule.1 commonRule.2)

/-- ST Suppl. 42.2. Two offices in one institution (reply 2). -/
theorem institution_for_procreation_in_innocence_is_compatible_with_the_absence_of_an_institution_as_remedy
    (E : Type)
    (period : E)
    (needsProcreation wounded institutionForNature institutionForRemedy : E → Prop)
    (early : needsProcreation period ∧ ¬ wounded period)
    (naturalOffice : ∀ t, needsProcreation t → institutionForNature t)
    (remedialOffice : ∀ t, institutionForRemedy t → wounded t)
    : institutionForNature period ∧ ¬ institutionForRemedy period := ⟨naturalOffice period early.1, fun h => early.2 (remedialOffice period h)⟩

/-- ST Suppl. 42.2. Uniqueness at a fixed respect (reply 3). -/
theorem two_institutions_at_distinct_times_are_compatible_with_uniqueness_at_a_fixed_aspect
    (E F : Type)
    (oldTime newTime : E)
    (natureAspect sacramentalAspect : F)
    (settles : E → F → Prop)
    (earlier : settles oldTime natureAspect)
    (later : settles newTime sacramentalAspect)
    (distinctTimes : oldTime ≠ newTime)
    (uniqueByAspect : ∀ t s a, settles t a → settles s a → t = s)
    : natureAspect ≠ sacramentalAspect := fun eq => distinctTimes (uniqueByAspect oldTime newTime sacramentalAspect (eq ▸ earlier) later)

/-- ST Suppl. 42.2. Adam’s utterance and its divine origin (reply 4). -/
theorem human_utterance_and_divine_institution_can_be_conjoined_through_inspiration_and_an_interpreted_deed
    (E : Type)
    (adam : E)
    (speaks marriageInspired : E → Prop)
    (formedAsHelper commandToMultiply : Prop)
    (speaker : speaks adam)
    (divineInterpretation : formedAsHelper ∧ commandToMultiply → marriageInspired adam)
    (narrative : formedAsHelper ∧ commandToMultiply)
    : speaks adam ∧ marriageInspired adam := ⟨speaker, divineInterpretation narrative⟩

end Aquinas.Supplement
