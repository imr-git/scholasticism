import Scholasticism.Aquinas.Infinity
import Scholasticism.Aquinas.TertiaConfirmationAndEucharist
import Scholasticism.Lombard.RealPresenceAndConversionArguments

namespace Aquinas.Tertia

/-- ST III.75.1. The source of knowledge concerning real presence. -/
theorem identical_sensible_appearances_are_compatible_with_a_difference_in_what_faith_affirms
    (E F : Type)
    (before after : E)
    (sensibleProfile : E → F)
    (realPresence : E → Prop)
    (appearance : sensibleProfile before = sensibleProfile after)
    (beforeRite : ¬ realPresence before)
    (institution : realPresence after)
    : ¬ (∀ x y, sensibleProfile x = sensibleProfile y → (realPresence x ↔ realPresence y)) := fun h => beforeRite ((h before after appearance).mpr institution)

/-- ST III.75.2. The proposed alternatives for beginning to be present. -/
theorem new_presence_without_local_arrival_requires_conversion_under_the_given_alternatives
    (E : Type)
    (consecration : E)
    (beginsPresence localArrival conversion breadRemains : E → Prop)
    (newPresence : beginsPresence consecration)
    (alternatives : ∀ x, beginsPresence x → localArrival x ∨ conversion x)
    (noArrival : ¬ localArrival consecration)
    (change : ∀ x, conversion x → ¬ breadRemains x)
    : conversion consecration ∧ ¬ breadRemains consecration := by
  have converted : conversion consecration := (alternatives consecration newPresence).resolve_left noArrival
  exact ⟨converted, change consecration converted⟩

/-- ST III.75.3. Conversion and annihilation. -/
theorem conversion_into_a_positive_terminus_excludes_simple_annihilation
    (E : Type)
    (change : E)
    (convertsIntoBody simpleAnnihilation hasPositiveTerminus : E → Prop)
    (institution : convertsIntoBody change)
    (conversion : ∀ x, convertsIntoBody x → hasPositiveTerminus x)
    (annihilation : ∀ x, simpleAnnihilation x → ¬ hasPositiveTerminus x)
    : ¬ simpleAnnihilation change := fun h => annihilation change h (conversion change institution)

/-- ST III.75.4. The defining contrast of transubstantiation. -/
theorem conversion_of_the_whole_substance_excludes_a_merely_formal_alteration_with_common_matter
    (E : Type)
    (change : E)
    (wholeSubstanceConverted commonMaterialSubject merelyFormalChange : E → Prop)
    (conversion : wholeSubstanceConverted change)
    (totality : ∀ x, wholeSubstanceConverted x → ¬ commonMaterialSubject x)
    (formalChange : ∀ x, merelyFormalChange x → commonMaterialSubject x)
    : ¬ merelyFormalChange change := fun h => totality change conversion (formalChange change h)

/-- ST III.75.5. The remaining accidents. -/
theorem the_persistence_of_the_appearances_does_not_entail_persistence_of_bread
    (E : Type)
    (after : E)
    (breadAppearance breadSubstance : E → Prop)
    (sensible : breadAppearance after)
    (conversion : ¬ breadSubstance after)
    : ¬ (∀ x, breadAppearance x → breadSubstance x) := fun h => conversion (h after sensible)

/-- ST III.75.6. Substantial form and sensible qualities. -/
theorem persistence_of_the_breads_substantial_form_conflicts_with_total_conversion
    (E : Type)
    (rite : E)
    (substantialFormRemains somethingSubstantialRemains totalConversion : E → Prop)
    (conversion : totalConversion rite)
    (whole : ∀ x, totalConversion x → ¬ somethingSubstantialRemains x)
    (hylomorphism : ∀ x, substantialFormRemains x → somethingSubstantialRemains x)
    : ¬ substantialFormRemains rite := fun h => whole rite conversion (hylomorphism rite h)

/-- ST III.75.7. Why the conversion is instantaneous. -/
theorem a_successive_preparation_would_require_a_persisting_subject_of_preparation
    (E : Type)
    (conversion : E)
    (progressivePreparation commonSubject : E → Prop)
    (totalChange : ¬ commonSubject conversion)
    (succession : ∀ x, progressivePreparation x → commonSubject x)
    : ¬ progressivePreparation conversion := fun h => totalChange (succession conversion h)

/-- ST III.75.8. Which expressions fittingly name the conversion. -/
theorem the_same_appearances_can_connect_two_terms_without_a_substance_common_to_both
    (E F : Type)
    (old new : E)
    (before after : F)
    (under : E → F → Prop)
    (sameAppearances : F → F → Prop)
    (bread : under old before)
    (body : under new after)
    (persistence : sameAppearances before after)
    (conversion : old ≠ new)
    : (∃ x y, under old x ∧ under new y ∧ sameAppearances x y) ∧ old ≠ new := ⟨⟨before, after, bread, body, persistence⟩, conversion⟩

/-- A reality is present by concomitance when it is actually joined to a direct term of the sacramental sign. -/
def presentByConcomitance {Sign Reality : Type} (direct : Sign → Reality → Prop)
    (joined : Reality → Reality → Prop) (sign : Sign) (reality : Reality) : Prop :=
  ∃ directTerm, direct sign directTerm ∧ joined directTerm reality

/-- ST III.76.1. Direct sacramental signification and real concomitance. -/
theorem actual_union_with_the_direct_term_supplies_a_witness_for_concomitance
    (E F : Type)
    (sign : E)
    (body soul : F)
    (direct : E → F → Prop)
    (joined : F → F → Prop)
    (words : direct sign body)
    (livingBody : joined body soul)
    : presentByConcomitance direct joined sign soul := ⟨body, words, livingBody⟩

/-- ST III.76.2. The whole Christ under either species. -/
theorem mutual_union_supplies_concomitant_presence_under_both_species
    (E F : Type)
    (breadSign wineSign : E)
    (body blood : F)
    (direct : E → F → Prop)
    (joined : F → F → Prop)
    (bodyWords : direct breadSign body)
    (bloodWords : direct wineSign blood)
    (one : joined body blood)
    (converse : joined blood body)
    : presentByConcomitance direct joined breadSign blood ∧ presentByConcomitance direct joined wineSign body := ⟨⟨body, bodyWords, one⟩, ⟨blood, bloodWords, converse⟩⟩

/-- ST III.76.3. Presence in parts of the species. -/
theorem presence_in_each_portion_does_not_require_dividing_the_body_into_different_referents
    (E F : Type)
    (first second : E)
    (body : F)
    (presentUnder : F → E → Prop)
    (underEach : ∀ p, presentUnder body p)
    (distinctParts : first ≠ second)
    : ∃ x, presentUnder x first ∧ presentUnder x second ∧ first ≠ second := ⟨body, underEach first, underEach second, distinctParts⟩

/-- ST III.76.4. The dimensions of Christ’s body. -/
theorem real_union_with_the_body_accounts_for_presence_of_dimensive_quantity
    (E F : Type)
    (sign : E)
    (body quantity : F)
    (direct : E → F → Prop)
    (joined : F → F → Prop)
    (words : direct sign body)
    (dimensions : joined body quantity)
    : presentByConcomitance direct joined sign quantity := ⟨body, words, dimensions⟩

/-- ST III.76.5. Substantial presence and place. -/
theorem substantial_presence_under_anothers_dimensions_is_distinct_from_local_circumscription
    (E : Type)
    (body : E)
    (underForeignDimensions locallyCircumscribed throughOwnDimensions : E → Prop)
    (sacrament : underForeignDimensions body)
    (mode : ∀ x, underForeignDimensions x → ¬ throughOwnDimensions x)
    (localRule : ∀ x, locallyCircumscribed x → throughOwnDimensions x)
    : ¬ locallyCircumscribed body := fun h => mode body sacrament (localRule body h)

/-- ST III.76.6. Movement and cessation of presence. -/
theorem cessation_of_the_species_can_end_sacramental_presence_without_local_departure
    (E : Type)
    (event : E)
    (speciesCease sacramentalPresenceEnds localDeparture : E → Prop)
    (species : speciesCease event)
    (dependence : ∀ x, speciesCease x → sacramentalPresenceEnds x)
    (immobility : ¬ localDeparture event)
    : sacramentalPresenceEnds event ∧ ¬ localDeparture event := ⟨dependence event species, immobility⟩

/-- ST III.76.7. Bodily sight and intellectual knowledge. -/
theorem a_substance_under_alien_accidents_lies_beyond_the_proper_object_of_bodily_sight
    (E : Type)
    (object : E)
    (directlySightAvailable appearsThroughOwnQualities : E → Prop)
    (hidden : ¬ appearsThroughOwnQualities object)
    (sensoryRule : ∀ x, directlySightAvailable x → appearsThroughOwnQualities x)
    : ¬ directlySightAvailable object := fun h => hidden (sensoryRule object h)

/-- ST III.76.8. Exceptional appearances of flesh or blood. -/
theorem an_extraordinary_appearance_can_change_what_is_seen_while_the_sacramental_dimensions_remain
    (E : Type)
    (caseOfAppearance : E)
    (dimensionsRemain alteredVisibleForm sacramentalPresence : E → Prop)
    (base : dimensionsRemain caseOfAppearance)
    (appearance : alteredVisibleForm caseOfAppearance)
    (persistence : ∀ x, dimensionsRemain x → sacramentalPresence x)
    : alteredVisibleForm caseOfAppearance ∧ sacramentalPresence caseOfAppearance := ⟨appearance, persistence caseOfAppearance base⟩

/-- ST III.75.4 arg. 1 The objector applies the Aristotelian definition of motion to all changes. On the added supposition that any conversion must have a persistent subject, the absent common subject excludes conversion. -/
theorem the_argument_from_motion_excludes_total_conversion_only_by_extending_a_common_subject_to_every_change {Change : Type}
    (eucharist : Change)
    (conversion change subject : Change → Prop)
    (general : ∀ x, conversion x → change x)
    (extension : ∀ x, change x → subject x)
    (substance : ¬ subject eucharist) :
    ¬ conversion eucharist := by
  exact fun event => substance (extension eucharist (general eucharist event))

/-- ST III.75.4 arg. 2 Air becoming fire and food assimilated into a human supply the pattern for the target form beginning in prior matter; its unrestricted extension is required to exclude the Eucharistic case. -/
theorem the_examples_of_air_and_food_exclude_total_conversion_only_if_every_target_form_must_appear_in_the_source_matter {Change : Type}
    (air food sacred : Change)
    (converted formInPriorMatter : Change → Prop)
    (examples : converted air ∧ converted food)
    (transfer : ∀ x, converted x → formInPriorMatter x)
    (body : ¬ formInPriorMatter sacred) :
    (formInPriorMatter air ∧ formInPriorMatter food) ∧ ¬ converted sacred := by
  exact ⟨⟨transfer air examples.1, transfer food examples.2⟩, fun event => body (transfer sacred event)⟩

/-- ST III.75.4 arg. 3 The case of contrary forms is transferred to designated matter; the objector then denies that the entire bread substance can become the substance of Christ’s body. -/
theorem the_argument_from_white_and_black_needs_a_rule_for_every_agent_about_the_division_of_designated_matter {Pair : Type}
    (colors matter : Pair)
    (divided convertsAsSuch wholeConverts : Pair → Prop)
    (forms : divided colors)
    (materialDivision : divided matter)
    (extension : ∀ p, divided p → ¬ convertsAsSuch p)
    (whole : ∀ p, wholeConverts p → convertsAsSuch p) :
    ¬ convertsAsSuch colors ∧ ¬ wholeConverts matter := by
  exact ⟨extension colors forms, fun all => extension matter materialDivision (whole matter all)⟩

/-- ST III.75.4 s. c. The same homily transmitted as Eusebius describes the unseen giver’s agency and the visible gift. Its actual conversion excludes an absolute impossibility, even when the senses do not see the giver. -/
theorem the_homilys_unseen_giver_and_a_real_change_of_the_gift_exclude_the_claim_of_absolute_impossibility {Entity : Type}
    (priest gift : Entity)
    (hidden seen changed possible : Entity → Prop)
    (effects : Entity → Entity → Prop)
    (author : hidden priest)
    (appearance : seen gift)
    (agency : effects priest gift)
    (efficacy : ∀ x y, effects x y → changed y)
    (visibility : ∀ x, hidden x → ¬ seen x)
    (actuality : ∀ y, changed y → possible y) :
    (changed gift ∧ possible gift ∧ ¬ seen priest) ∧ ¬ (∀ y, seen y → ¬ possible y) := by
  have cited := Lombard.the_invisible_priest_can_effect_a_change_in_the_visible_gift_without_being_what_is_seen priest gift hidden seen changed effects author appearance agency efficacy visibility
  have can := actuality gift cited.1.1
  exact ⟨⟨cited.1.1, can, cited.1.2.1⟩, fun absolute => absolute gift appearance can⟩

/-- ST III.75.4 co. The article invokes the previously established new presence without local translation and the preexisting doctrine of unreceived divine actuality. The former gives conversion, the latter its reach to the entire substance. -/
theorem the_new_sacramental_presence_and_unbounded_divine_action_reach_a_change_of_the_whole_substance {Entity Event : Type}
    (god : Entity)
    (altar : Event)
    (receives : Entity → Entity → Prop)
    (limited reachesAll : Entity → Prop)
    (begins moves conversion remains divineWork whole commonSubject formal : Event → Prop)
    (limitation : ∀ a, limited a → (∃ x, receives x a))
    (subsists : ∀ x, ¬ receives x god)
    (actuality : ∀ a, ¬ limited a → reachesAll a)
    (presence : begins altar)
    (options : ∀ x, begins x → moves x ∨ conversion x)
    (location : ¬ moves altar)
    (terminus : ∀ x, conversion x → ¬ remains x)
    (institution : divineWork altar)
    (extent : ∀ x, reachesAll god → divineWork x → conversion x → whole x)
    (totality : ∀ x, whole x → ¬ commonSubject x)
    (formalRule : ∀ x, formal x → commonSubject x) :
    (¬ limited god ∧ reachesAll god) ∧ (conversion altar ∧ ¬ remains altar ∧ whole altar ∧ ¬ formal altar) := by
  have unbounded := Aquinas.Prima.subsisting_act_is_unbounded Entity god receives limited limitation subsists
  have all := actuality god unbounded
  have arrival := new_presence_without_local_arrival_requires_conversion_under_the_given_alternatives Event altar begins moves conversion remains presence options location terminus
  have total := extent altar all institution arrival.1
  have excludes := conversion_of_the_whole_substance_excludes_a_merely_formal_alteration_with_common_matter Event altar whole commonSubject formal total totality formalRule
  exact ⟨⟨unbounded, all⟩, arrival.1, arrival.2, total, excludes⟩

/-- ST III.75.4 co. Ambrose’s virgin-birth example excludes the restriction of every divine act to ordinary processes. Chrysostom’s reading of John 6 distinguishes spiritual interpretation from an argument from the earthly constraints of ordinary flesh. -/
theorem ambroses_virginal_birth_and_the_johannine_words_exclude_an_unrestricted_appeal_to_the_ordinary_course_of_nature {Event : Type}
    (nativity sacrament : Event)
    (divine ordinary spirituallyTaught governedByEarthlyRules : Event → Prop)
    (work : divine nativity)
    (birth : ¬ ordinary nativity)
    (word : spirituallyTaught sacrament)
    (spiritualReading : ∀ x, spirituallyTaught x → ¬ governedByEarthlyRules x) :
    ¬ (∀ x, divine x → ordinary x) ∧ ¬ governedByEarthlyRules sacrament := by
  exact ⟨Lombard.a_divine_act_beyond_the_ordinary_order_refutes_an_ordinary_limit_on_divine_power nativity divine ordinary work birth, spiritualReading sacrament word⟩

/-- ST III.75.4 co. Lombard rules out formal change by the observed continuities and leaves his classification open. Aquinas adds a positive criterion, conversion of each entire substance, to identify the substantial mode. -/
theorem lombards_sensory_exclusion_and_aquinass_positive_specification_of_the_mode_have_different_premises {Mode : Type}
    (actual formal substantial other : Mode)
    (sameSensible whole : Mode → Prop)
    (continuity : sameSensible actual)
    (formalChange : ¬ sameSensible formal)
    (alternatives : actual = formal ∨ actual = substantial ∨ actual = other)
    (institution : whole actual)
    (criterion : ∀ mode, whole mode → mode = substantial) :
    (actual ≠ formal ∧ (actual = substantial ∨ actual = other)) ∧ actual = substantial := by
  have limits := Lombard.the_continuity_of_appearance_taste_and_weight_excludes_formal_change_in_the_specified_sense_without_deciding_every_alternative actual formal substantial other sameSensible continuity formalChange alternatives
  exact ⟨⟨limits.1, limits.2.1⟩, criterion actual institution⟩

/-- ST III.75.4 ad 1 The order can be predicated of the two substances as terms of conversion, without one material subject first in potency and then in act under two forms. -/
theorem the_two_terms_of_a_conversion_can_support_its_order_without_supplying_one_continuing_material_subject {Event Term : Type}
    (sacred : Event)
    (source target : Term)
    (fromTerm intoTerm : Event → Term → Prop)
    (ordered : Term → Term → Prop)
    (whole commonMatter : Event → Prop)
    (ends : fromTerm sacred source ∧ intoTerm sacred target)
    (relation : ∀ x s t, fromTerm x s → intoTerm x t → ordered s t)
    (change : whole sacred)
    (totality : ∀ x, whole x → ¬ commonMatter x) :
    ordered source target ∧ ¬ commonMatter sacred ∧ ¬ (∀ x, fromTerm x source → intoTerm x target → commonMatter x) := by
  have order := relation sacred source target ends.1 ends.2
  have noSubject := totality sacred change
  exact ⟨order, noSubject, fun general => noSubject (general sacred ends.1 ends.2)⟩

/-- ST III.75.4 ad 2 Aquinas grants that the new form belongs to prior matter in the formal changes invoked by the objector. Conversion of the whole does not preserve matter in which the new form would be received. -/
theorem a_new_form_in_the_prior_matter_is_required_for_an_ordinary_formal_change_but_not_for_conversion_of_the_whole {Event : Type}
    (natural sacred : Event)
    (formal whole retainsMatter newFormInMatter : Event → Prop)
    (ordinary : formal natural)
    (material : ∀ x, formal x → newFormInMatter x)
    (reception : ∀ x, newFormInMatter x → retainsMatter x)
    (complete : whole sacred)
    (totality : ∀ x, whole x → ¬ retainsMatter x) :
    (newFormInMatter natural ∧ retainsMatter natural) ∧ ¬ newFormInMatter sacred ∧ ¬ formal sacred := by
  have naturalForm := material natural ordinary
  have missing : ¬ newFormInMatter sacred := fun introduced => totality sacred complete (reception sacred introduced)
  exact ⟨⟨naturalForm, reception natural naturalForm⟩, missing, fun naturalMode => missing (material sacred naturalMode)⟩

/-- ST III.75.4 ad 3 The distinct forms and parcels of matter remain within the shared scope of being. A finite agent acts under determination to a form, whereas the author of being can reach what is common to both terms. -/
theorem distinctness_of_designated_matter_limits_finite_conversion_without_putting_either_term_outside_being {Agent Term : Type}
    (natural creator : Agent)
    (source target : Term)
    (determinate allBeing : Agent → Prop)
    (existsAsBeing : Term → Prop)
    (canConvertWhole : Agent → Term → Term → Prop)
    (parts : source ≠ target ∧ existsAsBeing source ∧ existsAsBeing target)
    (finite : determinate natural)
    (limitRule : ∀ a s t, determinate a → s ≠ t → ¬ canConvertWhole a s t)
    (infinite : allBeing creator)
    (competence : ∀ a s t, allBeing a → existsAsBeing s → existsAsBeing t → canConvertWhole a s t) :
    (¬ canConvertWhole natural source target ∧ canConvertWhole creator source target) ∧ ¬ (∀ a, ¬ canConvertWhole a source target) := by
  have fromNature := limitRule natural source target finite parts.1
  have fromCreator := competence creator source target infinite parts.2.1 parts.2.2
  exact ⟨⟨fromNature, fromCreator⟩, fun never => never creator fromCreator⟩

/-- ST III.75.4 s. c. The sermon expressly asks the believer to compare regeneration. Inward change without an increase in visible stature rebuts the argument from lack of a visible difference; the Eucharistic identification requires its further testimony. -/
theorem regeneration_in_the_homily_refutes_a_general_rule_that_real_divine_effects_must_alter_visible_measure {Event : Type}
    (baptism sacrament : Event)
    (regenerated changedInside changedMeasure attested : Event → Prop)
    (renewal : regenerated baptism)
    (grace : ∀ x, regenerated x → changedInside x)
    (stature : ¬ changedMeasure baptism)
    (institution : attested sacrament)
    (voice : ∀ x, attested x → changedInside x) :
    (changedInside baptism ∧ ¬ changedMeasure baptism) ∧ ¬ (∀ x, changedInside x → changedMeasure x) ∧ changedInside sacrament := by
  have baptismal := grace baptism renewal
  exact ⟨⟨baptismal, stature⟩, (fun measurable => stature (measurable baptism baptismal)), voice sacrament institution⟩

/-- ST III.75.4 co. The created agent acts from a determinate actuality. Aquinas moves from this limitation to determination by a form and then restricts natural conversion to changes with a formal term. -/
theorem a_created_agents_determinate_act_restricts_the_term_of_its_action_to_a_formal_change {Agent Event : Type}
    (created determinate : Agent → Prop)
    (actsOn specified : Agent → Event → Prop)
    (formal whole : Event → Prop)
    (finite : ∀ a, created a → determinate a)
    (scope : ∀ a x, determinate a → actsOn a x → specified a x)
    (form : ∀ a x, specified a x → formal x)
    (exclusive : ∀ x, whole x → ¬ formal x) :
    (∀ a x, created a → actsOn a x → formal x) ∧ (∀ a x, created a → whole x → ¬ actsOn a x) := by
  have natural := fun a x (creature : created a) (work : actsOn a x) => form a x (scope a x (finite a creature) work)
  exact ⟨natural, fun a x creature total work => exclusive x total (natural a x creature work)⟩

end Aquinas.Tertia
