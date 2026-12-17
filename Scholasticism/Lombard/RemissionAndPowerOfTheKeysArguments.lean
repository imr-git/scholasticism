import Scholasticism.Lombard.SatisfactionAndConfessionArguments
namespace Lombard

/-- IV.18.4. Lombard’s explicit syllogism proceeds from contrition through charity to incompatibility with liability to eternal death. SCTA pl-l4d18c4-d1e169, pl-l4d18c4-d1e176, pl-l4d18c4-d1e212, pl-l4d18c5-d1e164. -/
theorem genuine_contrition_excludes_a_simultaneous_debt_of_eternal_death {Person : Type}
    (penitent : Person)
    (contrite charity worthyOfLife owesEternalDeath : Person → Prop)
    (turn : contrite penitent)
    (love : ∀ p, contrite p → charity p)
    (life : ∀ p, charity p → worthyOfLife p)
    (opposed : ∀ p, worthyOfLife p → ¬ owesEternalDeath p) :
    worthyOfLife penitent ∧ ¬ owesEternalDeath penitent := by
  have alive := life penitent (love penitent turn)
  exact ⟨alive, opposed penitent alive⟩

/-- IV.18.6. The example of the leper, already used in IV.17.1, distinguishes curing and subsequently declaring the cure. SCTA pl-l4d18c6-d1e115, pl-l4d18c6-d1e118, pl-l4d18c6-d1e133. -/
theorem cleansing_before_priestly_inspection_distinguishes_the_judgment_that_declares_it {Occasion : Type}
    (journey : Occasion)
    (cleansed seeking inspected declaresClean : Occasion → Prop)
    (cure : cleansed journey)
    (obedience : seeking journey)
    (beforeExamination : ¬ inspected journey)
    (declaratoryOffice : ∀ t, declaresClean t → inspected t) :
    (∃ t, seeking t ∧ cleansed t) ∧ ¬ (∀ t, cleansed t → declaresClean t) := by
  have earlier := lepers_cleansed_before_inspection_limit_temporal_necessity journey cleansed seeking inspected cure obedience beforeExamination
  exact ⟨earlier.1, fun automatic => earlier.2 (fun t clean => declaratoryOffice t (automatic t clean))⟩

/-- IV.18.6. The imposition of satisfaction indicates a judgment releasing the penitent from guilt. SCTA pl-l4d18c6-d1e143, pl-l4d18c6-d1e152, pl-l4d18c6-d1e155. -/
theorem binding_a_person_to_satisfaction_can_itself_declare_that_guilt_is_already_forgiven {Person : Type}
    (penitent : Person)
    (assigned judgedContrite declaredFree : Person → Prop)
    (penance : assigned penitent)
    (discretion : ∀ p, assigned p → judgedContrite p)
    (indication : ∀ p, judgedContrite p → declaredFree p) :
    assigned penitent ∧ declaredFree penitent := by
  exact ⟨penance, indication penitent (discretion penitent penance)⟩

/-- IV.18.8. Unlikeness can persist after the act ends and before true repentance. SCTA pl-l4d18c8-d1e128, pl-l4d18c8-d1e131. -/
theorem a_past_fault_can_leave_a_stain_after_its_act_and_its_immediate_intention_have_ended {Stage : Type}
    (afterward : Stage)
    (acting estranged stained : Stage → Prop)
    (cessation : ¬ acting afterward)
    (unrepaired : estranged afterward)
    (stainOfSin : ∀ t, estranged t → stained t) :
    stained afterward ∧ ¬ (∀ t, stained t → acting t) := by
  have stain := stainOfSin afterward unrepaired
  exact ⟨stain, fun all => cessation (all afterward stain)⟩

/-- IV.19.1. Knowledge without priestly office and priestly office without knowledge both fall short of the key of discernment. SCTA pl-l4d19c1-d1e118, pl-l4d19c1-d1e121, pl-l4d19c1-d1e125. -/
theorem ordination_and_expertise_are_distinct_conditions_of_the_key_of_discernment {Person : Type}
    (scholar novice : Person)
    (knows ordained key : Person → Prop)
    (expert : knows scholar)
    (lay : ¬ ordained scholar)
    (priest : ordained novice)
    (ignorant : ¬ knows novice)
    (office : ∀ p, key p → ordained p)
    (skill : ∀ p, key p → knows p) :
    (knows scholar ∧ ¬ key scholar) ∧ (ordained novice ∧ ¬ key novice) := by
  exact ⟨⟨expert, fun k => lay (office scholar k)⟩, ⟨priest, fun k => ignorant (skill novice k)⟩⟩

/-- IV.19.1. Office, apostolic manner of life, and worthy exercise differ. SCTA pl-l4d19c1-d1e118, pl-l4d19c1-d1e173, pl-l4d19c1-d1e176, pl-l4d19c2-d1e115, pl-l4d19c2-d1e136, pl-l4d19c2-d1e149, pl-l4d19c3-d1e161. -/
theorem an_unworthy_holder_of_office_can_possess_authority_without_exercising_it_worthily {Person : Type}
    (unworthy : Person)
    (priest authority apostolic worthyUse : Person → Prop)
    (ordination : priest unworthy)
    (grant : ∀ p, priest p → authority p)
    (life : ¬ apostolic unworthy)
    (worthiness : ∀ p, worthyUse p → apostolic p) :
    authority unworthy ∧ ¬ worthyUse unworthy := by
  exact ⟨grant unworthy ordination, fun right => life (worthiness unworthy right)⟩

/-- IV.19.3. A restored penitent priest need not immediately recover his earlier judicial authority. SCTA pl-l4d19c3-d1e155. -/
theorem forgiveness_after_a_priestly_fall_does_not_itself_entail_immediate_restoration_to_judicial_office {Case : Type}
    (restricted : Case)
    (forgiven automaticReturn reinstated : Case → Prop)
    (grace : forgiven restricted)
    (discipline : ¬ reinstated restricted)
    (immediate : ∀ c, automaticReturn c → reinstated c) :
    forgiven restricted ∧ ¬ (∀ c, forgiven c → automaticReturn c) := by
  exact ⟨grace, fun all => discipline (immediate restricted (all restricted grace))⟩

/-- IV.18. Origen’s two cases of being inside and outside. SCTA pl-l4d18c7-d1e115, pl-l4d18c7-d1e121, pl-l4d18c7-d1e124, pl-l4d18c7-d1e128. -/
theorem divine_and_external_membership_can_diverge_in_either_direction_under_a_mistaken_sentence {Person : Type}
    (wronglyExpelled unreconciled : Person)
    (externallyIncluded inCharity : Person → Prop)
    (mistaken : ¬ externallyIncluded wronglyExpelled ∧ inCharity wronglyExpelled)
    (hidden : externallyIncluded unreconciled ∧ ¬ inCharity unreconciled) :
    ¬ (∀ p, externallyIncluded p → inCharity p) ∧ ¬ (∀ p, inCharity p → externallyIncluded p) := by
  exact ⟨fun formal => hidden.2 (formal unreconciled hidden.1), fun inverse => mistaken.1 (inverse wronglyExpelled mistaken.2)⟩

/-- IV.18. Ambrose reasons from the parity of the commission in the promise of the keys. SCTA pl-l4d18c2-d1e115, pl-l4d18c2-d1e124, pl-l4d18c2-d1e133. -/
theorem the_common_commission_of_binding_and_loosing_excludes_possession_of_only_one_right {Minister : Type}
    (commission binds looses : Minister → Prop)
    (binding : ∀ p, binds p ↔ commission p)
    (loosing : ∀ p, looses p ↔ commission p) :
    ∀ p, (binds p ↔ looses p) ∧ (¬ looses p → ¬ binds p) := by
  intro p
  have same := (binding p).trans (loosing p).symm
  exact ⟨same, fun noRelease hasPower => noRelease (same.1 hasPower)⟩

/-- IV.18. Lombard glosses the minister’s depriving himself as making himself worthy of deprivation. SCTA pl-l4d18c3-d1e115. -/
theorem misusing_the_keys_can_deserve_deprivation_without_the_act_itself_constituting_deposition {Minister : Type}
    (priest : Minister)
    (misuses deservesRemoval holdsOffice : Minister → Prop)
    (act : misuses priest)
    (judgmentRule : ∀ p, misuses p → deservesRemoval p)
    (stillInOffice : holdsOffice priest) :
    deservesRemoval priest ∧ holdsOffice priest ∧ ¬ (∀ p, deservesRemoval p → ¬ holdsOffice p) := by
  have desert := judgmentRule priest act
  exact ⟨desert, stillInOffice, fun automatic => automatic priest desert stillInOffice⟩

/-- IV.18. The first school reads the apostolic unbinding as removal of eternal debt; Lombard’s determination reserves that release to God. SCTA pl-l4d18c1-d1e115, pl-l4d18c4-d1e118, pl-l4d18c4-d1e124, pl-l4d18c4-d1e134, pl-l4d18c5-d1e164. -/
theorem the_two_accounts_of_lazaruss_bonds_agree_on_interior_resurrection_but_differ_on_the_debt_released_by_the_priest {Account : Type}
    (first second : Account)
    (divineLife priestReleasesEternalDebt priestActs : Account → Prop)
    (raising : divineLife first ∧ divineLife second)
    (firstSchool : priestReleasesEternalDebt first)
    (secondSchool : ¬ priestReleasesEternalDebt second)
    (office : priestActs second) :
    (divineLife first ∧ divineLife second) ∧ first ≠ second ∧ ¬ (∀ a, priestActs a → priestReleasesEternalDebt a) := by
  exact ⟨raising, (fun same => secondSchool (same ▸ firstSchool)), fun identification => secondSchool (identification second office)⟩

/-- IV.18. The exegesis follows the sequence from covering through not regarding and not punishing to pardon. SCTA pl-l4d18c4-d1e134, pl-l4d18c4-d1e140, pl-l4d18c4-d1e151, pl-l4d18c4-d1e160, pl-l4d18c4-d1e169. -/
theorem the_psalms_language_of_covering_an_offense_removes_imputation_to_punishment_on_the_cited_reading {Fault : Type}
    (offense : Fault)
    (covered regardedForJudgment judiciallyPunished eternallyReserved : Fault → Prop)
    (psalm : covered offense)
    (first : ∀ f, covered f → ¬ regardedForJudgment f)
    (second : ∀ f, judiciallyPunished f → regardedForJudgment f)
    (reservation : ∀ f, eternallyReserved f → judiciallyPunished f) :
    ¬ regardedForJudgment offense ∧ ¬ judiciallyPunished offense ∧ ¬ eternallyReserved offense := by
  have unnoticed := first offense psalm
  have noPenalty : ¬ judiciallyPunished offense := fun h => unnoticed (second offense h)
  exact ⟨unnoticed, noPenalty, fun held => noPenalty (reservation offense held)⟩

/-- IV.18. The cited argument restricts the principal pardoner by the uniqueness of the one who died for sins. SCTA pl-l4d18c4-d1e188, pl-l4d18c4-d1e194, pl-l4d18c4-d1e212. -/
theorem the_ambrosian_appeal_to_christ_dying_for_sins_distinguishes_principal_pardon_from_the_priests_judicial_office {Agent : Type}
    (christ priest : Agent)
    (diedForSins pardonsByOwnPower actsAsJudge : Agent → Prop)
    (uniqueDeath : ∀ a, diedForSins a → a = christ)
    (atonement : ∀ a, pardonsByOwnPower a → diedForSins a)
    (distinct : priest ≠ christ)
    (ministry : actsAsJudge priest) :
    (∀ a, pardonsByOwnPower a → a = christ) ∧ (actsAsJudge priest ∧ ¬ pardonsByOwnPower priest) := by
  have sole : ∀ a, pardonsByOwnPower a → a = christ := fun a h => uniqueDeath a (atonement a h)
  exact ⟨sole, ministry, fun h => distinct (sole priest h)⟩

/-- IV.18. Augustine gives forgiveness, help to avoid further sin, and final life in which sin is impossible. SCTA pl-l4d18c4-d1e200. -/
theorem the_lambs_taking_away_sin_includes_deliverance_from_future_sin_as_well_as_pardon_of_the_past {Effect : Type}
    (forgiveness preservation finalLife : Effect)
    (concernsPast preventsSin excludesPossibility included : Effect → Prop)
    (past : concernsPast forgiveness)
    (aid : preventsSin preservation)
    (finality : excludesPossibility finalLife)
    (future : ¬ concernsPast preservation)
    (first : ∀ e, concernsPast e → included e)
    (second : ∀ e, preventsSin e → included e)
    (third : ∀ e, excludesPossibility e → included e) :
    (included forgiveness ∧ included preservation ∧ included finalLife) ∧ ¬ (∀ e, included e → concernsPast e) := by
  have guarding := second preservation aid
  exact ⟨⟨first forgiveness past, guarding, third finalLife finality⟩, fun narrow => future (narrow preservation guarding)⟩

/-- IV.18. The Augustinian reading of the Church’s charity relates the convert to the saints through the Spirit. SCTA pl-l4d18c5-d1e143. -/
theorem spiritual_communion_in_charity_can_hold_in_the_absence_of_bodily_acquaintance {Person : Type}
    (penitent saint : Person)
    (joined knowsPhysically sharesCommunion : Person → Person → Prop)
    (conversion : joined penitent saint)
    (unknown : ¬ knowsPhysically penitent saint)
    (bond : ∀ a b, joined a b → sharesCommunion a b) :
    sharesCommunion penitent saint ∧ ¬ (∀ a b, sharesCommunion a b → knowsPhysically a b) := by
  have relation := bond penitent saint conversion
  exact ⟨relation, fun familiarity => unknown (familiarity penitent saint relation)⟩

/-- IV.18. Augustine distinguishes the distribution of a sacrament from the personal or saintly agency to which he attributes grace. SCTA pl-l4d18c5-d1e152. -/
theorem administration_of_a_sacrament_by_a_bad_minister_does_not_grant_that_minister_the_principal_communication_of_grace {Agent : Type}
    (god badMinister : Agent)
    (administers givesGrace holy : Agent → Prop)
    (outward : administers badMinister)
    (distinct : badMinister ≠ god)
    (unholy : ¬ holy badMinister)
    (scope : ∀ a, givesGrace a → a = god ∨ holy a) :
    (administers badMinister ∧ ¬ givesGrace badMinister) ∧ ¬ (∀ a, administers a → givesGrace a) := by
  have excluded : ¬ givesGrace badMinister := fun h => (scope badMinister h).elim distinct unholy
  exact ⟨⟨outward, excluded⟩, fun same => excluded (same badMinister outward)⟩

/-- IV.18. Alongside the leper, Lombard cites Numbers on the person who places the name and the one who blesses. SCTA pl-l4d18c6-d1e115, pl-l4d18c6-d1e118, pl-l4d18c6-d1e133. -/
theorem the_priests_naming_of_god_in_numbers_and_his_discernment_of_leprosy_distinguish_ministry_from_effect {Agent : Type}
    (god priest : Agent)
    (placesName givesBlessing : Agent → Prop)
    (ministry : placesName priest)
    (blessing : givesBlessing god)
    (divine : ∀ a, givesBlessing a → a = god)
    (different : priest ≠ god) :
    (placesName priest ∧ ¬ givesBlessing priest) ∧ givesBlessing god ∧ ¬ (∀ a, placesName a → givesBlessing a) := by
  have noBlessing : ¬ givesBlessing priest := fun h => different (divine priest h)
  exact ⟨⟨ministry, noBlessing⟩, blessing, fun effect => noBlessing (effect priest ministry)⟩

/-- IV.18. Lombard expressly returns to Leo’s earlier description of assignment and reconciliation. SCTA pl-l4d18c5-d1e164, pl-l4d18c6-d1e143, pl-l4d18c6-d1e152, pl-l4d18c6-d1e155. -/
theorem leos_two_stages_explain_how_the_priest_can_bind_to_satisfaction_and_later_loose_into_communion {Stage : Type}
    (prescription returnToCommunion : Stage)
    (purified assigns readmits binds looses : Stage → Prop)
    (first : assigns prescription)
    (unfinished : ¬ purified prescription)
    (cleansed : purified returnToCommunion)
    (office : ∀ t, purified t → readmits t)
    (ordered : ∀ t, readmits t → purified t)
    (discipline : ∀ t, assigns t → binds t)
    (reconciliation : ∀ t, readmits t → looses t) :
    (binds prescription ∧ ¬ readmits prescription) ∧ (looses returnToCommunion ∧ prescription ≠ returnToCommunion) := by
  have sequence := leos_order_of_satisfaction_and_reconciliation_distinguishes_admission_to_communion_from_assigning_a_remedy prescription returnToCommunion purified assigns readmits first unfinished cleansed office ordered
  exact ⟨⟨discipline prescription sequence.1.1, sequence.1.2⟩, reconciliation returnToCommunion sequence.2, fun same => sequence.1.2 (same ▸ sequence.2)⟩

/-- IV.18. The disciplinary account joins public fault and refusal of correction; a person who returns can be restored to communion. SCTA pl-l4d18c6-d1e164. -/
theorem the_corrective_end_of_excommunication_distinguishes_the_conditions_for_exclusion_and_for_readmission {Stage : Type}
    (defiance returnStage : Stage)
    (manifestFault calledThree refuses repents excluded readmitted : Stage → Prop)
    (offense : manifestFault defiance)
    (warning : calledThree defiance)
    (contempt : refuses defiance)
    (sentence : ∀ s, manifestFault s → calledThree s → refuses s → excluded s)
    (change : repents returnStage)
    (reconcile : ∀ s, repents s → readmitted s)
    (notBoth : ∀ s, readmitted s → ¬ excluded s) :
    excluded defiance ∧ readmitted returnStage ∧ defiance ≠ returnStage := by
  have out := sentence defiance offense warning contempt
  have restored := reconcile returnStage change
  exact ⟨out, restored, fun same => notBoth returnStage restored (same ▸ out)⟩

/-- IV.18. The promise in Matthew is construed of an exercise of discretion corresponding to the actual merits. SCTA pl-l4d18c5-d1e127, pl-l4d18c7-d1e115, pl-l4d18c7-d1e121, pl-l4d18c7-d1e124, pl-l4d18c7-d1e128. -/
theorem a_mistaken_sentence_cannot_supply_the_merit_required_for_heavenly_ratification {Sentence : Type}
    (accurate mistaken : Sentence)
    (issued corresponds ratified : Sentence → Prop)
    (first : issued accurate)
    (fits : corresponds accurate)
    (second : issued mistaken)
    (error : ¬ corresponds mistaken)
    (promise : ∀ s, issued s → corresponds s → ratified s)
    (condition : ∀ s, ratified s → corresponds s) :
    ratified accurate ∧ ¬ ratified mistaken ∧ ¬ (∀ s, issued s → ratified s) := by
  have recognized := promise accurate first fits
  have excluded : ¬ ratified mistaken := fun h => error (condition mistaken h)
  exact ⟨recognized, excluded, fun blanket => excluded (blanket mistaken second)⟩

/-- IV.18. Lombard treats interior darkness and the stain after sin in separate steps. SCTA pl-l4d18c8-d1e121. -/
theorem the_darkening_of_the_intellect_is_explained_by_damaged_natural_goods_and_is_distinguished_from_the_finished_act {Stage : Type}
    (fallen restored : Stage)
    (naturalGoodDamaged intellectDulled inDarkness repaired : Stage → Prop)
    (injury : naturalGoodDamaged fallen)
    (effects : ∀ s, naturalGoodDamaged s → intellectDulled s)
    (interior : ∀ s, intellectDulled s → inDarkness s)
    (grace : repaired restored)
    (recovery : ∀ s, repaired s → ¬ inDarkness s) :
    inDarkness fallen ∧ ¬ inDarkness restored ∧ fallen ≠ restored := by
  have dark := interior fallen (effects fallen injury)
  have light := recovery restored grace
  exact ⟨dark, light, fun same => light (same ▸ dark)⟩

/-- IV.18. Augustine’s reading of the physicians in the Psalm limits the sense in which ministers heal. SCTA pl-l4d18c8-d1e131, pl-l4d18c8-d1e134. -/
theorem being_a_physician_of_living_souls_does_not_entail_power_to_raise_a_soul_from_spiritual_death {Agent : Type}
    (minister god : Agent)
    (healsLiving canRaiseSpiritualDead : Agent → Prop)
    (office : healsLiving minister)
    (grace : ∀ a, canRaiseSpiritualDead a → a = god)
    (different : minister ≠ god) :
    healsLiving minister ∧ ¬ canRaiseSpiritualDead minister ∧ ¬ (∀ a, healsLiving a → canRaiseSpiritualDead a) := by
  have excluded : ¬ canRaiseSpiritualDead minister := fun h => different (grace minister h)
  exact ⟨office, excluded, fun unbounded => excluded (unbounded minister office)⟩

/-- IV.18. Ambrose combines the common commission with a separate restriction on whom he counts as a true priest. SCTA pl-l4d18c2-d1e124, pl-l4d18c2-d1e133. -/
theorem the_equal_grant_of_the_two_keys_and_the_priesthood_condition_exclude_a_right_to_bind_alone {Person : Type}
    (excluded : Person)
    (commission binds looses truePriest : Person → Prop)
    (binding : ∀ p, binds p ↔ commission p)
    (loosing : ∀ p, looses p ↔ commission p)
    (restriction : ∀ p, commission p → truePriest p)
    (excludedCase : ¬ truePriest excluded) :
    (¬ looses excluded ∧ ¬ binds excluded) ∧ ¬ (∃ p, binds p ∧ ¬ looses p) := by
  have parity := the_common_commission_of_binding_and_loosing_excludes_possession_of_only_one_right commission binds looses binding loosing
  have noLoosing : ¬ looses excluded := fun h => excludedCase (restriction excluded ((loosing excluded).1 h))
  exact ⟨⟨noLoosing, (parity excluded).2 noLoosing⟩, fun ⟨p, holds, denies⟩ => denies ((parity p).1.1 holds)⟩

/-- IV.19. The capability to apply prior knowledge institutionally is gained upon ordination in the case Lombard describes. SCTA pl-l4d19c1-d1e118, pl-l4d19c1-d1e121, pl-l4d19c1-d1e125. -/
theorem ordination_can_make_existing_discernment_a_key_by_conferring_its_authorized_use {Stage : Type}
    (before after : Stage)
    (discerns ordained mayExercise holdsKey : Stage → Prop)
    (knowledge : discerns before ∧ discerns after)
    (previous : ¬ ordained before)
    (promotion : ordained after)
    (authority : ∀ s, mayExercise s ↔ ordained s)
    (key : ∀ s, holdsKey s ↔ discerns s ∧ mayExercise s) :
    (discerns before ∧ ¬ holdsKey before) ∧ (discerns after ∧ holdsKey after) ∧ before ≠ after := by
  have lacking : ¬ holdsKey before := fun h => previous ((authority before).1 ((key before).1 h).2)
  have granted := (key after).2 ⟨knowledge.2, (authority after).2 promotion⟩
  exact ⟨⟨knowledge.1, lacking⟩, ⟨knowledge.2, granted⟩, fun same => lacking (same ▸ granted)⟩

/-- IV.19. The rival school reads the cited texts as excluding every bad priest from the power itself. SCTA pl-l4d19c1-d1e131, pl-l4d19c1-d1e134, pl-l4d19c1-d1e143, pl-l4d19c1-d1e154, pl-l4d19c1-d1e164, pl-l4d19c1-d1e170, pl-l4d19c1-d1e173. -/
theorem reading_the_golden_plate_and_apostolic_imitation_as_conditions_of_worthy_exercise_changes_the_scope_of_the_restriction {Person : Type}
    (priest : Person)
    (ordained apostolicLifeAndTeaching holdsPower exercisesWorthily : Person → Prop)
    (order : ordained priest)
    (failure : ¬ apostolicLifeAndTeaching priest)
    (grant : ∀ p, ordained p → holdsPower p)
    (exampleRule : ∀ p, exercisesWorthily p → apostolicLifeAndTeaching p) :
    (holdsPower priest ∧ ¬ exercisesWorthily priest) ∧ ¬ (∀ p, holdsPower p → apostolicLifeAndTeaching p) := by
  have has := grant priest order
  have unfitting : ¬ exercisesWorthily priest := fun h => failure (exampleRule priest h)
  exact ⟨⟨has, unfitting⟩, fun narrow => failure (narrow priest has)⟩

/-- IV.19. The Matthean gloss ascribed to Jerome gives a reason for singling out Peter distinct from exclusive possession of authority. SCTA pl-l4d19c1-d1e176. -/
theorem the_special_address_to_peter_can_signify_ecclesial_unity_while_other_apostles_share_judicial_power {Person : Type}
    (peter other : Person)
    (expresslyAddressed judicialPower : Person → Prop)
    (specific : expresslyAddressed peter)
    (commission : judicialPower peter)
    (another : judicialPower other)
    (distinct : other ≠ peter) :
    (expresslyAddressed peter ∧ judicialPower peter) ∧ ¬ (∀ p, judicialPower p → p = peter) := by
  exact ⟨⟨specific, commission⟩, fun unique => distinct (unique other another)⟩

/-- IV.19. Lombard reuses Numbers and combines its distinction of agents with the cited case of Caiaphas. SCTA pl-l4d19c2-d1e115, pl-l4d19c2-d1e136. -/
theorem the_priestly_utterance_in_numbers_leaves_the_effect_of_blessing_to_god_even_through_an_unworthy_priest {Agent : Type}
    (god minister : Agent)
    (namesGod effectsBlessing worthy : Agent → Prop)
    (office : namesGod minister)
    (divine : effectsBlessing god)
    (principal : ∀ a, effectsBlessing a → a = god)
    (distinct : minister ≠ god)
    (defect : ¬ worthy minister) :
    (namesGod minister ∧ ¬ worthy minister ∧ ¬ effectsBlessing minister) ∧ effectsBlessing god := by
  have distinction := the_priests_naming_of_god_in_numbers_and_his_discernment_of_leprosy_distinguish_ministry_from_effect god minister namesGod effectsBlessing office divine principal distinct
  exact ⟨⟨distinction.1.1, defect, distinction.1.2⟩, distinction.2.1⟩

/-- IV.19. Lombard replies to Hesychius by distinguishing two senses of blessing. SCTA pl-l4d19c2-d1e139, pl-l4d19c2-d1e146, pl-l4d19c2-d1e149. -/
theorem the_blessing_common_to_the_good_and_the_blessing_reserved_to_office_have_different_conditions {Person : Type}
    (layperson priest : Person)
    (good ordained commonBlessing officialBlessing : Person → Prop)
    (virtuous : good layperson)
    (lay : ¬ ordained layperson)
    (shared : ∀ p, good p → commonBlessing p)
    (proper : ∀ p, officialBlessing p → ordained p)
    (ministry : officialBlessing priest) :
    (commonBlessing layperson ∧ ¬ officialBlessing layperson) ∧ ordained priest ∧ ¬ (∀ p, commonBlessing p → officialBlessing p) := by
  have benefit := shared layperson virtuous
  have excluded : ¬ officialBlessing layperson := fun h => lay (proper layperson h)
  exact ⟨⟨benefit, excluded⟩, proper priest ministry, fun collapse => excluded (collapse layperson benefit)⟩

/-- IV.19. Gregory’s warning distinguishes a hearer’s obedient response from the unworthy life of the priest. SCTA pl-l4d19c2-d1e149, pl-l4d19c2-d1e152. -/
theorem following_sound_advice_does_not_require_imitating_the_advisers_bad_conduct {Person : Type}
    (priest hearer : Person)
    (badLife followsSoundCounsel harmedByConduct : Person → Prop)
    (unworthy : badLife priest)
    (receives : followsSoundCounsel hearer)
    (protection : ∀ p, followsSoundCounsel p → ¬ harmedByConduct p) :
    badLife priest ∧ ¬ harmedByConduct hearer ∧ ¬ (badLife priest → harmedByConduct hearer) := by
  have safe := protection hearer receives
  exact ⟨unworthy, safe, fun dependence => safe (dependence unworthy)⟩

/-- IV.19. The first reported restriction of Malachi specifies both a severed minister and hearers who follow the error. SCTA pl-l4d19c3-d1e115, pl-l4d19c3-d1e124, pl-l4d19c3-d1e130. -/
theorem a_threat_attached_to_following_a_severed_teachers_error_does_not_include_every_recipient_of_a_priestly_blessing {Receiver : Type}
    (adherent faithful : Receiver)
    (receives followsError threatenedOnThisGround : Receiver → Prop)
    (hears : receives adherent ∧ receives faithful)
    (participates : followsError adherent)
    (refuses : ¬ followsError faithful)
    (scope : ∀ p, threatenedOnThisGround p ↔ followsError p) :
    (receives adherent ∧ threatenedOnThisGround adherent) ∧ (receives faithful ∧ ¬ threatenedOnThisGround faithful) ∧ ¬ (∀ p, receives p → threatenedOnThisGround p) := by
  have judgment := (scope adherent).2 participates
  have protection : ¬ threatenedOnThisGround faithful := fun h => refuses ((scope faithful).1 h)
  exact ⟨⟨hears.1, judgment⟩, ⟨hears.2, protection⟩, fun general => protection (general faithful hears.2)⟩

/-- IV.19. Lombard’s closing alternative repeats the reading in which a minister blesses wealthy wrongdoers to flatter them. SCTA pl-l4d19c3-d1e115, pl-l4d19c3-d1e164. -/
theorem on_the_flattery_reading_of_malachi_the_unjust_blessing_is_excluded_without_cursing_every_good_recipient {Blessing : Type}
    (favor honest : Blessing)
    (flatters threatened : Blessing → Prop)
    (wealthy : flatters favor)
    (genuine : ¬ flatters honest)
    (scope : ∀ b, threatened b ↔ flatters b) :
    threatened favor ∧ ¬ threatened honest ∧ favor ≠ honest := by
  have earlier := a_gloss_restricting_malachis_threat_to_flattery_requires_a_further_premise_to_reach_other_blessings favor honest flatters threatened wealthy scope genuine
  exact ⟨earlier.1, earlier.2.1, fun same => earlier.2.1 (same ▸ earlier.1)⟩

/-- IV.19. The cited argument distinguishes the absence of a competent accuser and the absence of an offense in the accused. SCTA pl-l4d19c3-d1e130, pl-l4d19c3-d1e140, pl-l4d19c3-d1e161. -/
theorem the_accusers_in_the_gospel_do_not_supply_a_qualified_agent_to_cast_the_first_stone {Person : Type}
    (accuser guilty eligible : Person → Prop)
    (remainingFault : ∀ p, accuser p → guilty p)
    (qualification : ∀ p, eligible p → ¬ guilty p)
    (scene : ∀ p, eligible p → accuser p) :
    ¬ (∃ p, accuser p ∧ eligible p) ∧ ¬ (∃ p, eligible p) := by
  have excluded : ∀ p, ¬ eligible p :=
    fun p h => qualification p h (remainingFault p (scene p h))
  exact ⟨fun ⟨p, _, h⟩ => excluded p h, fun ⟨p, h⟩ => excluded p h⟩

/-- IV.19. Lombard requires a just and discerning judge; the pastoral instructions order inquiry before assigning fitting penance. SCTA pl-l4d19c3-d1e140, pl-l4d19c3-d1e155, pl-l4d19c3-d1e161. -/
theorem lack_of_discerning_knowledge_and_failure_to_judge_ones_own_fault_are_distinct_defects_in_a_judge {Judge : Type}
    (ignorant compromised : Judge)
    (knowsFacts upright fit : Judge → Prop)
    (first : ¬ knowsFacts ignorant)
    (second : ¬ upright compromised)
    (qualification : ∀ j, fit j → knowsFacts j ∧ upright j) :
    ¬ fit ignorant ∧ ¬ fit compromised := by
  exact ⟨fun h => first (qualification ignorant h).1, fun h => second (qualification compromised h).2⟩

/-- IV.19. The treatise transmitted as Augustine reconciles permissions and prohibitions by distinguishing circumstances, especially a local claim to an entitlement to sin. SCTA pl-l4d19c3-d1e155. -/
theorem peters_restoration_after_a_fall_does_not_make_restoration_a_right_in_every_case {Case : Type}
    (peter abusive : Case)
    (pardoned restored claimAsRight : Case → Prop)
    (examplePardon : pardoned peter ∧ restored peter)
    (grace : pardoned abusive)
    (abuse : claimAsRight abusive)
    (restriction : ∀ c, claimAsRight c → ¬ restored c) :
    (∃ c, pardoned c ∧ restored c) ∧ (∃ c, pardoned c ∧ ¬ restored c) ∧ ¬ (∀ c, pardoned c → restored c) := by
  have denied := restriction abusive abuse
  exact ⟨⟨peter, examplePardon⟩, ⟨abusive, grace, denied⟩, fun precedent => denied (precedent abusive grace)⟩

/-- IV.18. Lombard concludes that priests can remit in the senses already distinguished, while God alone of himself releases the debt of eternal death and cleanses inwardly. SCTA pl-l4d18c7-d1e137. -/
theorem a_priestly_declaration_of_remission_does_not_confer_the_power_of_inward_cleansing_by_oneself {Agent Person : Type}
    (god priest : Agent)
    (penitent : Person)
    (assigned judgedContrite declaredFree : Person → Prop)
    (relievesBySelf cleansesBySelf : Agent → Person → Prop)
    (persons : priest ≠ god)
    (satisfaction : assigned penitent)
    (discretion : ∀ p, assigned p → judgedContrite p)
    (office : ∀ p, judgedContrite p → declaredFree p)
    (reservation : ∀ a p, relievesBySelf a p ∨ cleansesBySelf a p → a = god)
    (divineWork : relievesBySelf god penitent ∧ cleansesBySelf god penitent) :
    (assigned penitent ∧ declaredFree penitent) ∧ (relievesBySelf god penitent ∧ cleansesBySelf god penitent) ∧ ¬ relievesBySelf priest penitent ∧ ¬ cleansesBySelf priest penitent := by
  have minister := binding_a_person_to_satisfaction_can_itself_declare_that_guilt_is_already_forgiven penitent assigned judgedContrite declaredFree satisfaction discretion office
  exact ⟨minister, divineWork, fun release => persons (reservation priest penitent (Or.inl release)), fun cleansing => persons (reservation priest penitent (Or.inr cleansing))⟩

/-- IV.18. Augustine pairs remission for participants in ecclesial charity with retention for the estranged. The parallel baptismal passage specifies that bodily acquaintance is inessential to either relation. SCTA pl-l4d18c5-d1e115, pl-l4d18c5-d1e118, pl-l4d18c5-d1e143. -/
theorem charity_and_estrangement_distinguish_the_cases_of_ecclesial_remission_and_retention {Person : Type}
    (converted estranged saint : Person)
    (joined knowsPhysically sharesCommunion : Person → Person → Prop)
    (remitted retained : Person → Prop)
    (conversion : joined converted saint)
    (unacquainted : ¬ knowsPhysically converted saint)
    (bond : ∀ a b, joined a b → sharesCommunion a b)
    (separated : ¬ sharesCommunion estranged saint)
    (remission : ∀ p, sharesCommunion p saint → remitted p)
    (retention : ∀ p, ¬ sharesCommunion p saint → retained p)
    (exclusive : ∀ p, retained p → ¬ remitted p) :
    (remitted converted ∧ ¬ knowsPhysically converted saint) ∧ (retained estranged ∧ ¬ remitted estranged) ∧ converted ≠ estranged ∧ ¬ (∀ p, remitted p → knowsPhysically p saint) := by
  have participation := spiritual_communion_in_charity_can_hold_in_the_absence_of_bodily_acquaintance converted saint joined knowsPhysically sharesCommunion conversion unacquainted bond
  have free := remission converted participation.1
  have held := retention estranged separated
  exact ⟨⟨free, unacquainted⟩, ⟨held, exclusive estranged held⟩, fun eq => separated (eq ▸ participation.1), fun localOnly => unacquainted (localOnly converted free)⟩

/-- IV.18. The evangelical commission to forgive and retain coexists with divine remission by principal agency. Assigning satisfaction supplies a real example of a priestly judgment under the commission. SCTA pl-l4d18c5-d1e115, pl-l4d18c5-d1e127, pl-l4d18c5-d1e164, pl-l4d18c6-d1e152. -/
theorem the_gospel_commission_gives_the_priest_two_real_ministerial_powers_while_god_cleanses_by_his_own_power {Agent Person : Type}
    (god priest : Agent)
    (penitent : Person)
    (assigned judgedContrite declaredFree : Person → Prop)
    (relievesBySelf cleansesBySelf : Agent → Person → Prop)
    (commissioned mayLoose mayBind : Agent → Prop)
    (different : priest ≠ god)
    (satisfaction : assigned penitent)
    (judgmentRule : ∀ p, assigned p → judgedContrite p)
    (office : ∀ p, judgedContrite p → declaredFree p)
    (reservation : ∀ a p, relievesBySelf a p ∨ cleansesBySelf a p → a = god)
    (divineWork : relievesBySelf god penitent ∧ cleansesBySelf god penitent)
    (grant : commissioned priest)
    (keys : ∀ a, commissioned a → mayLoose a ∧ mayBind a) :
    (mayLoose priest ∧ mayBind priest) ∧ (declaredFree penitent ∧ ¬ cleansesBySelf priest penitent) ∧ (relievesBySelf god penitent ∧ cleansesBySelf god penitent) ∧ ¬ (∀ a, mayLoose a → cleansesBySelf a penitent) := by
  have distinction := a_priestly_declaration_of_remission_does_not_confer_the_power_of_inward_cleansing_by_oneself god priest penitent assigned judgedContrite declaredFree relievesBySelf cleansesBySelf different satisfaction judgmentRule office reservation divineWork
  have power := keys priest grant
  exact ⟨power, ⟨distinction.1.2, distinction.2.2.2⟩, distinction.2.1, fun rule => distinction.2.2.2 (rule priest power.1)⟩

/-- IV.19. The Latin of Ambrosiaster question 11 begins with the blessing of Jacob. Isaac preferred to bless the elder while God, who knows hidden things, designated the younger. The comparison precedes the words on Numbers which Lombard includes. SCTA pl-l4d19c2-d1e115. -/
theorem isaacs_intention_to_bless_the_elder_does_not_determine_the_recipient_of_the_blessing {Person : Type}
    (isaac jacob esau : Person)
    (preferred granted : Person → Person)
    (deservesBlessing : Person → Prop)
    (elder : preferred isaac = esau)
    (younger : granted isaac = jacob)
    (brothers : jacob ≠ esau)
    (divineChoice : deservesBlessing jacob) :
    (deservesBlessing (granted isaac) ∧ preferred isaac ≠ granted isaac) ∧ ¬ (∀ m, granted m = preferred m) := by
  have different : preferred isaac ≠ granted isaac := fun equal => brothers (younger.symm.trans (equal.symm.trans elder))
  exact ⟨⟨younger.symm ▸ divineChoice, different⟩, fun all => different (all isaac).symm⟩

/-- IV.19. Ambrosiaster combines a bad high priest who prophesies with the separate rule that an unordained virtuous person cannot perform the blessing assigned to the sacerdotal office. SCTA pl-l4d19c2-d1e115. -/
theorem the_unworthy_prophet_and_the_virtuous_unordained_person_test_opposite_claims_about_personal_merit {Person : Type}
    (caiaphas layperson priest : Person)
    (highPriest prophesies good ordained commonBlessing officialBlessing : Person → Prop)
    (office : highPriest caiaphas)
    (utterance : prophesies caiaphas)
    (life : ¬ good caiaphas)
    (virtue : good layperson)
    (lay : ¬ ordained layperson)
    (shared : ∀ p, good p → commonBlessing p)
    (proper : ∀ p, officialBlessing p → ordained p)
    (ministry : officialBlessing priest) :
    ¬ (∀ p, highPriest p → prophesies p → good p) ∧ ¬ (∀ p, good p → officialBlessing p) ∧ (commonBlessing layperson ∧ ¬ officialBlessing layperson) := by
  have prophet := caiaphas_refutes_inference_from_gift_to_merit caiaphas prophesies good highPriest office utterance life
  have blessings := the_blessing_common_to_the_good_and_the_blessing_reserved_to_office_have_different_conditions layperson priest good ordained commonBlessing officialBlessing virtue lay shared proper ministry
  exact ⟨prophet, (fun all => blessings.1.2 (all layperson virtue)), blessings.1⟩

/-- IV.19. The authority denies that a ministers willing helps or harms the blessing, and explicitly distinguishes the standing of the one who asks. The two claims refer to different agents. SCTA pl-l4d19c2-d1e115. -/
theorem the_priests_will_and_the_disposition_of_the_person_seeking_blessing_are_distinct_conditions {Minister Recipient : Type}
    (ready other : Recipient)
    (ministersWill : Minister → Prop)
    (preparedForBlessing : Recipient → Prop)
    (receives : Minister → Recipient → Prop)
    (first : preparedForBlessing ready)
    (second : ¬ preparedForBlessing other)
    (underTheOffice : ∀ m r, receives m r ↔ preparedForBlessing r) :
    (∀ m n r, receives m r ↔ receives n r) ∧ (∀ m, receives m ready ∧ ¬ receives m other) ∧ (∀ m, ministersWill m → ¬ receives m other) := by
  have invariant : ∀ m n r, receives m r ↔ receives n r := fun m n r => (underTheOffice m r).trans (underTheOffice n r).symm
  have contrast : ∀ m, receives m ready ∧ ¬ receives m other := fun m => ⟨(underTheOffice m ready).2 first, fun outcome => second ((underTheOffice m other).1 outcome)⟩
  exact ⟨invariant, contrast, fun m _ => (contrast m).2⟩

/-- IV.19. Some priests lack the discernment that constitutes one key. This defeats universal possession of both keys but cannot settle the universal scope of binding and loosing, which the next dispute separately addresses. SCTA pl-l4d19c1-d1e121, pl-l4d19c1-d1e125, pl-l4d19c1-d1e128. -/
theorem lack_of_one_key_excludes_having_both_but_leaves_open_whether_every_priest_has_the_other_key {Person : Type}
    (scholar novice : Person)
    (knows ordained discernment : Person → Prop)
    (expert : knows scholar)
    (lay : ¬ ordained scholar)
    (priest : ordained novice)
    (ignorant : ¬ knows novice)
    (office : ∀ p, discernment p → ordained p)
    (skill : ∀ p, discernment p → knows p) :
    ¬ (∃ other : Person → Prop, ∀ p, ordained p → discernment p ∧ other p) ∧ (∃ other : Person → Prop, ∀ p, ordained p → other p) ∧ (∃ other : Person → Prop, ¬ (∀ p, ordained p → other p)) := by
  have cases := ordination_and_expertise_are_distinct_conditions_of_the_key_of_discernment scholar novice knows ordained discernment expert lay priest ignorant office skill
  refine ⟨fun ⟨_, grant⟩ => cases.2.2 ((grant novice cases.2.1).1), ⟨ordained, fun _ h => h⟩, ?_⟩
  exact ⟨discernment, fun grant => cases.2.2 (grant novice cases.2.1)⟩

/-- IV.19. Augustine’s gold plate signifies the perfectly true priest who does not need to offer for his own sins. Lombard quotes the claim before its final clause; his interlocutors apply the sign to the worthy exercise of Christian ministry. SCTA pl-l4d19c1-d1e143, pl-l4d19c1-d1e173. -/
theorem the_priest_who_wears_the_sign_and_needs_an_offering_for_himself_is_distinct_from_the_one_who_removes_sins_by_himself {Person : Type}
    (highPriest minister : Person)
    (removesBySelf needsOwnOffering holdsOffice : Person → Prop)
    (truePriest : removesBySelf highPriest)
    (needsNone : ∀ p, removesBySelf p → ¬ needsOwnOffering p)
    (office : holdsOffice minister)
    (ownFault : needsOwnOffering minister) :
    (removesBySelf highPriest ∧ ¬ needsOwnOffering highPriest) ∧ (holdsOffice minister ∧ ¬ removesBySelf minister) ∧ minister ≠ highPriest ∧ ¬ (∀ p, holdsOffice p → removesBySelf p) := by
  have limited := fun h => needsNone minister h ownFault
  exact ⟨⟨truePriest, needsNone highPriest truePriest⟩, ⟨office, limited⟩, fun same => limited (same.symm ▸ truePriest), fun all => limited (all minister office)⟩

/-- IV.19. The gloss joins a prediction about the recipient who separates from communion to a commission shared among the ministers. The qualification on receiving remission or entering heaven is not a restriction of judicial office to Peter. SCTA pl-l4d19c1-d1e176. -/
theorem sharing_peters_judicial_commission_and_needing_ecclesial_communion_distinguish_the_ministers_from_the_recipients {Person : Type}
    (peter other separated : Person)
    (named authority outside absolved admitted : Person → Prop)
    (address : named peter)
    (commission : authority peter)
    (others : authority other)
    (different : other ≠ peter)
    (secession : outside separated)
    (unity : ∀ p, outside p → ¬ absolved p ∧ ¬ admitted p) :
    (named peter ∧ authority peter) ∧ ¬ (∀ p, authority p → p = peter) ∧ (outside separated ∧ ¬ absolved separated ∧ ¬ admitted separated) := by
  have commissionScope := the_special_address_to_peter_can_signify_ecclesial_unity_while_other_apostles_share_judicial_power peter other named authority address commission others different
  exact ⟨commissionScope.1, commissionScope.2, secession, unity separated secession⟩

/-- IV.19. One reading of Malachi turns the blessing into a curse for the insincere minister. One and the same blessing can thus do good to a fit recipient, although its minister acts unworthily. SCTA pl-l4d19c1-d1e173, pl-l4d19c2-d1e149, pl-l4d19c3-d1e115, pl-l4d19c3-d1e164. -/
theorem a_ministers_fault_and_the_recipients_receiving_a_blessing_can_coincide_with_divine_disapproval_of_the_minister {Person Act : Type}
    (minister recipient : Person)
    (act : Act)
    (priest authority apostolic worthyUse : Person → Prop)
    (ministerOf recipientOf : Act → Person)
    (receivesGrace incursJudgment : Person → Act → Prop)
    (ordination : priest minister)
    (grant : ∀ p, priest p → authority p)
    (failure : ¬ apostolic minister)
    (worthy : ∀ p, worthyUse p → apostolic p)
    (gives : ministerOf act = minister)
    (asks : recipientOf act = recipient)
    (distinct : minister ≠ recipient)
    (reception : receivesGrace recipient act)
    (curse : ∀ x, ¬ worthyUse (ministerOf x) → incursJudgment (ministerOf x) x) :
    authority minister ∧ (incursJudgment minister act ∧ receivesGrace recipient act) ∧ ministerOf act ≠ recipientOf act ∧ ¬ (∀ x y, incursJudgment (ministerOf x) x → ¬ receivesGrace y x) := by
  have holder := an_unworthy_holder_of_office_can_possess_authority_without_exercising_it_worthily minister priest authority apostolic worthyUse ordination grant failure worthy
  have condemned : incursJudgment minister act := by
    have bad : ¬ worthyUse (ministerOf act) := gives.symm ▸ holder.2
    exact gives ▸ curse act bad
  refine ⟨holder.1, ⟨condemned, reception⟩, fun eq => distinct (gives.symm.trans (eq.trans asks)), ?_⟩
  intro excludes
  exact excludes act recipient (gives.symm ▸ condemned) reception

/-- IV.19. John’s test establishes that the first stone cannot be cast by a culpable accuser. The commentator takes the accusers to retain some offense and adds a ritual premise to identify its kind. The Gospel does not itself state the ritual premise. SCTA pl-l4d19c3-d1e140. -/
theorem the_accusers_remaining_fault_in_john_is_criminal_on_the_quoted_premise_that_the_ceremonies_have_removed_every_venial_one {Person Fault : Type}
    (accuser eligible : Person → Prop)
    (remains cleared : Person → Fault → Prop)
    (venial criminal : Fault → Prop)
    (remaining : ∀ p, accuser p → ∃ f, remains p f)
    (classes : ∀ f, venial f ∨ criminal f)
    (ceremonies : ∀ p f, accuser p → venial f → cleared p f)
    (effect : ∀ p f, cleared p f → ¬ remains p f)
    (qualification : ∀ p, eligible p → ¬ (∃ f, criminal f ∧ remains p f))
    (scene : ∀ p, eligible p → accuser p) :
    (∀ p f, accuser p → remains p f → criminal f ∧ ¬ venial f) ∧ (∀ p, accuser p → (∃ f, criminal f ∧ remains p f)) ∧ ¬ (∃ p, eligible p) := by
  have classify : ∀ p f, accuser p → remains p f → criminal f ∧ ¬ venial f := by
    intro p f member guilt
    have excluded : ¬ venial f := fun minor => effect p f (ceremonies p f member minor) guilt
    exact ⟨(classes f).resolve_left excluded,excluded⟩
  have serious : ∀ p, accuser p → ∃ f, criminal f ∧ remains p f := by
    intro p member
    obtain ⟨f,guilt⟩ := remaining p member
    exact ⟨f,(classify p f member guilt).1,guilt⟩
  have sceneResult := the_accusers_in_the_gospel_do_not_supply_a_qualified_agent_to_cast_the_first_stone accuser (fun p => ∃ f, criminal f ∧ remains p f) eligible serious qualification scene
  exact ⟨classify,serious,sceneResult.2⟩

/-- IV.19. The longer anonymous passage balances the refusal to promise immediate reinstatement against the permission to reinstate, subject in its final sentence to a Roman determination. Lombard stops at the permission in the absence of the local abuse. SCTA pl-l4d19c3-d1e155. -/
theorem the_permission_to_reinstate_and_the_local_bar_to_reinstatement_can_both_hold_under_the_quoted_reservation {Case : Type}
    (peter abusive ordinary : Case)
    (pardoned restored claimAsRight abuseAbsent permitted decree : Case → Prop)
    (precedent : pardoned peter ∧ restored peter)
    (forgiven : pardoned abusive)
    (presumption : claimAsRight abusive)
    (restriction : ∀ c, claimAsRight c → ¬ restored c)
    (localConditions : abuseAbsent ordinary ∧ ¬ decree ordinary)
    (ordinaryPermission : ∀ c, abuseAbsent c → ¬ decree c → permitted c) :
    (∃ c, pardoned c ∧ restored c) ∧ (∃ c, pardoned c ∧ ¬ restored c) ∧ permitted ordinary ∧ ¬ (∀ c, pardoned c → restored c) ∧ ¬ (∀ c, pardoned c → ¬ restored c) := by
  have cases := peters_restoration_after_a_fall_does_not_make_restoration_a_right_in_every_case peter abusive pardoned restored claimAsRight precedent forgiven presumption restriction
  exact ⟨cases.1,cases.2.1,ordinaryPermission ordinary localConditions.1 localConditions.2,cases.2.2,fun rejects => rejects peter precedent.1 precedent.2⟩

/-- IV.19. The anonymous authority compares those who stopped short of judgment in John 8 with a judge who actually binds another without having first judged himself. Lombard omits the express comparative epithet and retains its practical conclusion. SCTA pl-l4d19c3-d1e130, pl-l4d19c3-d1e140. -/
theorem the_contrast_with_the_accusers_who_withdrew_reaches_judges_who_proceed_while_leaving_their_own_fault_unexamined {Person : Type}
    (judge : Person)
    (accuser proceeds examinesOwn recognisesBarrier selfCondemns : Person → Prop)
    (withdraw : ∀ p, accuser p → recognisesBarrier p ∧ ¬ proceeds p)
    (binds : proceeds judge)
    (unexamined : ¬ examinesOwn judge)
    (principle : ∀ p, proceeds p → ¬ examinesOwn p → selfCondemns p) :
    selfCondemns judge ∧ ¬ accuser judge ∧ (∀ p, accuser p → recognisesBarrier p ∧ p ≠ judge) ∧ ¬ (∀ p, proceeds p → examinesOwn p) := by
  have separate : ∀ p, accuser p → p ≠ judge := fun p member same => (withdraw p member).2 (same.symm ▸ binds)
  exact ⟨principle judge binds unexamined,fun member => (withdraw judge member).2 binds,fun p member => ⟨(withdraw p member).1,separate p member⟩,fun all => unexamined (all judge binds)⟩

/-- IV.18. The final part of the paragraph assigns a further withdrawal of grace and protection and greater scope for the adversary to those deservedly struck. The subject of the formal comparison is the change in assistance, not an assertion that the censured person commits every permitted fault. SCTA pl-l4d18c6-d1e164. -/
theorem the_masters_three_losses_under_a_deserved_exclusion_distinguish_reduced_help_from_increased_permission_to_assail {Stage : Type}
    (before exclusion : Stage)
    (deserved lacksSuffrages : Stage → Prop)
    (help safeguard scopeOfAdversary : Stage → Nat)
    (fit : deserved exclusion)
    (ecclesial : ∀ s, deserved s → lacksSuffrages s)
    (firstLoss : ∀ s, lacksSuffrages s → help s < help before)
    (secondLoss : ∀ s, lacksSuffrages s → safeguard s < safeguard before)
    (thirdLoss : ∀ s, lacksSuffrages s → scopeOfAdversary before < scopeOfAdversary s) :
    (lacksSuffrages exclusion ∧ help exclusion < help before ∧ safeguard exclusion < safeguard before ∧ scopeOfAdversary before < scopeOfAdversary exclusion) ∧ before ≠ exclusion := by
  have interrupted := ecclesial exclusion fit
  have lessHelp := firstLoss exclusion interrupted
  have lessGuard := secondLoss exclusion interrupted
  have moreScope := thirdLoss exclusion interrupted
  refine ⟨⟨interrupted,lessHelp,lessGuard,moreScope⟩,?_⟩
  intro same
  subst exclusion
  exact (Nat.lt_irrefl _) lessHelp

/-- IV.18. The purpose of exposing the contumacious person to shame is that the person may repent and be saved. The Master explicitly permits reconciliation on actual repentance. Greater permission given to the adversary thus does not entail inevitable ruin for that person. SCTA pl-l4d18c6-d1e164. -/
theorem a_reconciled_person_supplies_a_limit_to_inferring_irrevocable_ruin_from_the_increased_exposure_to_temptation {Person Stage : Type}
    (penitent : Person)
    (censured restored : Stage)
    (exposed repents reunited : Person → Stage → Prop)
    (beyondReturn : Person → Prop)
    (penalty : exposed penitent censured)
    (turn : repents penitent restored)
    (readmit : ∀ p s, repents p s → reunited p s)
    (lost : ∀ p, beyondReturn p → ∀ s, ¬ reunited p s)
    (separated : ¬ reunited penitent censured) :
    (exposed penitent censured ∧ reunited penitent restored ∧ ¬ beyondReturn penitent) ∧ censured ≠ restored ∧ ¬ (∀ p s, exposed p s → beyondReturn p) := by
  have recovered := readmit penitent restored turn
  have openEnd : ¬ beyondReturn penitent := fun h => lost penitent h restored recovered
  exact ⟨⟨penalty,recovered,openEnd⟩,(fun same => separated (same ▸ recovered)),fun infer => openEnd (infer penitent censured penalty)⟩

/-- IV.18. Lombard qualifies the claim of no spiritual injury to an unjustly censured person by the possibility of contempt. Origen distinguishes an internal departure from outward expulsion. A later fault may be the person’s own without ratifying the earlier judicial error. SCTA pl-l4d18c7-d1e124, pl-l4d18c7-d1e128. -/
theorem a_new_fault_of_contempt_cannot_retroactively_make_an_unmerited_sentence_just_when_it_was_pronounced {Sentence Stage : Type}
    (proper mistaken : Sentence)
    (earlier later : Stage)
    (issued corresponds ratified : Sentence → Prop)
    (contempt culpable : Stage → Prop)
    (valid : issued proper)
    (fits : corresponds proper)
    (issue : issued mistaken)
    (error : ¬ corresponds mistaken)
    (promise : ∀ s, issued s → corresponds s → ratified s)
    (requiresFit : ∀ s, ratified s → corresponds s)
    (innocence : ¬ contempt earlier)
    (response : contempt later)
    (newFault : ∀ t, contempt t → culpable t) :
    (ratified proper ∧ ¬ ratified mistaken ∧ culpable later) ∧ earlier ≠ later ∧ ¬ (culpable later → ratified mistaken) := by
  have sentenceCheck := a_mistaken_sentence_cannot_supply_the_merit_required_for_heavenly_ratification proper mistaken issued corresponds ratified valid fits issue error promise requiresFit
  have guilt := newFault later response
  exact ⟨⟨sentenceCheck.1,sentenceCheck.2.1,guilt⟩,(fun same => innocence (same ▸ response)),fun backdate => sentenceCheck.2.1 (backdate guilt)⟩

end Lombard
