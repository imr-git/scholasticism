import Scholasticism.Aquinas.IntentionFaithAndTheMoralObjectOfMinistry

namespace Aquinas.TheNumberOfRitesAndTheDifferencesAmongTheirEnds

/-- III.65.1, arg. 1. Hebrews 10 names one offering. The objection infers one sacrament by treating identity of the effective source as sufficient for identity of every instrument. -/
theorem one_sacrificial_source_would_force_one_sacrament_only_if_distinct_instruments_could_not_share_a_source
    {R P : Type}
    (a b : R)
    (passion : P)
    (source : R → P)
    (first : source a = passion)
    (second : source b = passion)
    (injective : ∀ r s, source r = source s → r = s) :
    a = b := injective _ _ (first.trans second.symm)

/-- III.65.1, ad 1. The article compares the diverse sacraments with a principal agent’s several instruments for distinct tasks. III.64 had already separated multiplicity of instruments from multiplicity of principal agents. Apply that result to two rites deriving efficacy from one source. -/
theorem two_instruments_under_one_principal_supply_a_counterexample_to_counting_instruments_by_counting_principals
    {R P : Type}
    (first second : R)
    (god : P)
    (actsThrough : P → R → Prop)
    (instrumentOf : R → P → Prop)
    (one : actsThrough god first)
    (two : actsThrough god second)
    (agency : ∀ p r, actsThrough p r → instrumentOf r p)
    (functions : first ≠ second) :
    (instrumentOf first god ∧ instrumentOf second god) ∧ ¬ (∀ r s, instrumentOf r god → instrumentOf s god → r = s) := Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower.the_personal_minister_and_the_inanimate_sign_can_share_one_principal_without_becoming_one_instrument first second god actsThrough instrumentOf one two agency functions

/-- III.65.1, arg. 2. The objection assigns two broad objects, guilt and punishment. If each mapped to one fully adequate remedy, any remedial assignment determined by those heads alone would take at most two values. -/
theorem the_two_heads_of_guilt_and_punishment_bound_the_number_only_if_every_remedy_is_determined_by_its_general_head
    {D R : Type}
    (guilt penalty : D)
    (remedy : D → R)
    (cases : D → Prop)
    (division : ∀ d, cases d → d = guilt ∨ d = penalty) :
    ∀ d, cases d → remedy d = remedy guilt ∨ remedy d = remedy penalty := fun d h => (division d h).elim (fun eq => Or.inl (congrArg remedy eq)) (fun eq => Or.inr (congrArg remedy eq))

/-- III.65.1, ad 2. Aquinas distinguishes guilt and punishment by species, by personal state and by condition. Two defects under the same general head but answered by different remedies suffice to show why the coarser division cannot yield the number of rites. -/
theorem different_states_under_one_general_head_of_defect_can_require_different_remedial_offices
    {D H R : Type}
    (x y : D)
    (head : D → H)
    (remedy : D → R)
    (common : head x = head y)
    (particular : remedy x ≠ remedy y) :
    ¬ (∀ a b, head a = head b → remedy a = remedy b) := fun all => particular (all _ _ common)

/-- III.65.1, arg. 3. Dionysius distinguishes purification, illumination and perfection. Treating the rites as classified exclusively by these three, with one rite for each class, is the premise required for the proposed bound. -/
theorem counting_three_hierarchical_actions_bounds_the_rites_only_if_each_is_specified_by_a_single_action
    {R A : Type}
    (riteFor : A → R)
    (purify illumine perfect : A)
    (action : R → A)
    (division : ∀ r, action r = purify ∨ action r = illumine ∨ action r = perfect)
    (single : ∀ r, riteFor (action r) = r) :
    ∀ r, r = riteFor purify ∨ r = riteFor illumine ∨ r = riteFor perfect := by
  intro r
  rcases division r with p | i | e
  · exact Or.inl ((single r).symm.trans (congrArg riteFor p))
  · exact Or.inr (Or.inl ((single r).symm.trans (congrArg riteFor i)))
  · exact Or.inr (Or.inr ((single r).symm.trans (congrArg riteFor e)))

/-- III.65.1, ad 3. Aquinas adds agents and recipients to the three types of action. In particular purification and illumination occur in baptism and secondarily in the remedy after a lapse. Their shared action does not force the two rites into one. -/
theorem one_hierarchical_action_can_belong_to_distinct_rites_under_different_conditions_of_the_recipient
    {R : Type}
    (baptism penance : R)
    (purifies illumines repairsAfterLapse : R → Prop)
    (first : purifies baptism ∧ illumines baptism ∧ ¬ repairsAfterLapse baptism)
    (second : purifies penance ∧ illumines penance ∧ repairsAfterLapse penance) :
    (purifies baptism ∧ purifies penance) ∧ baptism ≠ penance := ⟨⟨first.1,second.1⟩,fun same => first.2.2 (same ▸ second.2.2)⟩

/-- III.65.1, arg. 4. Augustine compares the numbers across the testaments. The objection observes that confirmation and final anointing have no earlier counterpart. To exclude them it needs a rule assigning a predecessor of like office to each later rite. -/
theorem a_comparison_of_the_number_of_rites_would_exclude_a_new_type_only_if_each_new_type_had_an_earlier_counterpart
    {R : Type}
    (confirmation : R)
    (belongsLater hasPredecessor : R → Prop)
    (unmatched : ¬ hasPredecessor confirmation)
    (proposed : ∀ r, belongsLater r → hasPredecessor r) :
    ¬ belongsLater confirmation := fun h => unmatched (proposed _ h)

/-- III.65.1, ad 4. The earlier law counts many distinct offerings and ceremonies. A simple finite example shows why its larger total leaves room for a new office in the later order. The theological reasons for the particular unmatched rites concern the fullness of the Spirit and immediate preparation for glory. -/
theorem a_larger_earlier_number_of_rites_can_coexist_with_a_later_rite_with_no_matching_predecessor
    {R : Type}
    (confirmation : R)
    (earlierCount laterCount : Nat)
    (newRite hasOlderMatch : R → Prop)
    (fewer : laterCount < earlierCount)
    (later : newRite confirmation)
    (missing : ¬ hasOlderMatch confirmation) :
    laterCount < earlierCount ∧ ¬ (∀ r, newRite r → hasOlderMatch r) := ⟨fewer,fun all => missing (all _ later)⟩

/-- III.65.1, arg. 5. The objection notes that lust does not rank above all other vices. It requires a rule that a particular sacramental remedy is instituted only for a maximally grave vice. -/
theorem a_special_remedy_for_a_vice_would_require_a_maximum_of_gravity_if_remedies_were_assigned_by_gravity_alone
    {V : Type}
    (lust : V)
    (mostGrave hasSpecialRemedy : V → Prop)
    (rank : ¬ mostGrave lust)
    (exclusivity : ∀ v, hasSpecialRemedy v → mostGrave v) :
    ¬ hasSpecialRemedy lust := fun h => rank (exclusivity _ h)

/-- III.65.1, ad 5. Aquinas cites the relation to the transmission of nature and the vehemence with which desire can impede deliberation. The formal argument takes those stated considerations together and separates fittingness of a specific aid from ranking the vice as greatest. -/
theorem the_remedial_reason_ascribed_to_marriage_considers_more_than_the_relative_gravity_of_an_individual_vice
    {V : Type}
    (desire : V)
    (touchesPropagation impedesReason fittingAid greatest : V → Prop)
    (grounds : touchesPropagation desire ∧ impedesReason desire)
    (fitting : ∀ v, touchesPropagation v → impedesReason v → fittingAid v)
    (rank : ¬ greatest desire) :
    fittingAid desire ∧ ¬ (∀ v, fittingAid v → greatest v) := by
  have aid := fitting _ grounds.1 grounds.2
  exact ⟨aid,fun all => rank (all _ aid)⟩

/-- III.65.1, s. c. 1. The first contrary case is holy water and the consecration of the altar. Taking every sensible sign in a consecration as a sacrament would add them to the list. The reply distinguishes dispositions. -/
theorem counting_every_sensible_consecration_as_a_sacrament_would_include_preparatory_rites
    {R : Type}
    (altar : R)
    (sensibleConsecration counted : R → Prop)
    (practice : sensibleConsecration altar)
    (definitionGiven : ∀ r, sensibleConsecration r → counted r) :
    counted altar := definitionGiven _ practice

/-- III.65.1, ad 6. Holy water may remove an obstacle and consecration of a vessel prepares it for eucharistic use. The distinction between signifying preparation and signifying completed sanctification from III.60.2 applies to this proposed addition. -/
theorem the_preparatory_consecration_of_an_altar_can_serve_a_sacrament_while_failing_the_criterion_for_being_one
    {R : Type}
    (altar : R)
    (prepares indicatesCompletion sacrament : R → Prop)
    (reverence : prepares altar)
    (limited : ¬ indicatesCompletion altar)
    (criterion : ∀ r, sacrament r → indicatesCompletion r) :
    prepares altar ∧ ¬ sacrament altar := Aquinas.SignsOfSanctificationAndTheOrderOfTheirObjects.a_preparation_for_holiness_can_be_signified_without_the_completion_of_holiness_being_signified altar prepares indicatesCompletion sacrament reverence limited criterion

/-- III.65.1, s. c. 2. Hugh is cited as classifying sacrifices, offerings and tithes among earlier signs. The objector extends the sacramental status of the Church’s sacrifice to the other continuing practices. Persistence of the same signifying role is the missing condition. -/
theorem the_continuity_of_sacrifice_would_transfer_the_older_sacramental_status_of_tithes_only_under_a_rule_common_to_both
    {R : Type}
    (sacrifice tithe : R)
    (olderSacrament laterSacrament : R → Prop)
    (old : olderSacrament sacrifice ∧ olderSacrament tithe)
    (eucharist : laterSacrament sacrifice)
    (transfer : ∀ r s, olderSacrament r → olderSacrament s → laterSacrament r → laterSacrament s) :
    laterSacrament tithe := transfer _ _ old.1 old.2 eucharist

/-- III.65.1, ad 7. Aquinas distinguishes continuing material support from prospective figuration in the earlier orders. Thus the same kind of offering can retain a practical purpose on both sides while the rationale for its former classification is absent in the later case. -/
theorem material_support_of_ministers_and_the_poor_can_continue_when_an_earlier_figural_role_of_tithes_has_ended
    {S : Type}
    (earlier later : S)
    (supports figures : S → Prop)
    (old : supports earlier ∧ figures earlier)
    (newUse : supports later ∧ ¬ figures later) :
    (supports earlier ∧ supports later) ∧ ¬ (∀ s, supports s → figures s) := ⟨⟨old.1,newUse.1⟩,fun all => newUse.2 (all _ newUse.1)⟩

/-- III.65.1, s. c. 3. The third proposal for more than seven assigns baptism to original fault and penance to mortal fault. Requiring an analogous rite for venial fault adds a universal principle about the mapping of faults to sacraments. -/
theorem the_demand_for_an_additional_rite_for_venial_fault_needs_a_distinct_rite_for_each_class_of_fault
    {F R : Type}
    (venial : F)
    (fault : F → Prop)
    (dedicated : R → F → Prop)
    (kind : fault venial)
    (matching : ∀ f, fault f → ∃ r, dedicated r f) :
    ∃ r, dedicated r venial := matching _ kind

/-- III.65.1, ad 8. Aquinas holds that venial sin can be erased without an infusion of grace whereas a sacrament of the New Law confers grace. The opposed predicates give a remedial instance outside the class. He reserves a further account of extreme unction for its own treatment. -/
theorem remission_of_a_venial_fault_without_new_infusion_separates_its_remedy_from_the_effect_common_to_the_sacraments
    {R : Type}
    (remedy : R)
    (erasesVenial infuses sacrament : R → Prop)
    (instanceGiven : erasesVenial remedy ∧ ¬ infuses remedy)
    (sacramental : ∀ r, sacrament r → infuses r) :
    (erasesVenial remedy ∧ ¬ sacrament remedy) ∧ ¬ (∀ r, erasesVenial r → sacrament r) := by
  have outside : ¬ sacrament remedy := fun h => instanceGiven.2 (sacramental _ h)
  exact ⟨⟨instanceGiven.1,outside⟩,fun all => outside (all _ instanceGiven.1)⟩

/-- III.65.1, co.. The three ordinary personal perfections, two remedial personal offices, and two communal offices give seven cases. This theorem permits an arbitrary candidate rite. Conditional on the exhaustive office classification and uniqueness of the rite with each distinctive office, case analysis identifies it with one of the seven named rites. The correspondence between spiritual and bodily life is a theological premise. -/
theorem seven_distinctive_offices_exhaust_the_rites_under_the_one_rite_per_office_classification
    {R : Type}
    (baptism confirmation eucharist penance anointing orders marriage : R)
    (office : R → Aquinas.Tertia.SacramentalOffice)
    (office0 : office baptism = Aquinas.Tertia.SacramentalOffice.baptismOffice)
    (office1 : office confirmation = Aquinas.Tertia.SacramentalOffice.confirmationOffice)
    (office2 : office eucharist = Aquinas.Tertia.SacramentalOffice.eucharistOffice)
    (office3 : office penance = Aquinas.Tertia.SacramentalOffice.penanceOffice)
    (office4 : office anointing = Aquinas.Tertia.SacramentalOffice.anointingOffice)
    (office5 : office orders = Aquinas.Tertia.SacramentalOffice.orderOffice)
    (office6 : office marriage = Aquinas.Tertia.SacramentalOffice.marriageOffice)
    (uniqueness : ∀ x y, office x = office y → x = y) :
    ∀ r, r = baptism ∨ r = confirmation ∨ r = eucharist ∨ r = penance ∨ r = anointing ∨ r = orders ∨ r = marriage := by
  intro r
  cases h : office r with
  | baptismOffice => exact Or.inl (uniqueness r baptism (h.trans office0.symm))
  | confirmationOffice => exact Or.inr (Or.inl (uniqueness r confirmation (h.trans office1.symm)))
  | eucharistOffice => exact Or.inr (Or.inr (Or.inl (uniqueness r eucharist (h.trans office2.symm))))
  | penanceOffice => exact Or.inr (Or.inr (Or.inr (Or.inl (uniqueness r penance (h.trans office3.symm)))))
  | anointingOffice => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (uniqueness r anointing (h.trans office4.symm))))))
  | orderOffice => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (uniqueness r orders (h.trans office5.symm)))))))
  | marriageOffice => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (uniqueness r marriage (h.trans office6.symm)))))))


end Aquinas.TheNumberOfRitesAndTheDifferencesAmongTheirEnds
