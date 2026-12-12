import Scholasticism.Aquinas.TheBeginningsOfPresenceAndTheLimitsOfAnnihilation

namespace Aquinas.AppearancesTheObjectOfSightAndTheSubstantialForm

/-- III.75.5, arg. 1. The objection treats the ordinary natural priority of substance as an unrestricted necessity for the accident. The reply distinguishes first and secondary causes. -/
theorem the_loss_of_the_prior_substance_excludes_the_later_accidents_if_the_dependency_is_unqualified
    {T : Type}
    (after : T)
    (originalSubstance accidents : T → Prop)
    (loss : ¬ originalSubstance after)
    (dependency : ∀ t, accidents t → originalSubstance t) :
    ¬ accidents after := fun h => loss (dependency _ h)

/-- III.75.5, ad 1. Aquinas invokes the greater dependence of the effect on the first cause. The operative premise is that this primary support suffices for the effect in the given case after removal of its usual secondary support. -/
theorem the_first_cause_can_sustain_the_effect_after_a_secondary_prerequisite_is_removed_on_the_premises_of_the_book_of_causes
    {T : Type}
    (stage : T)
    (primarySupport secondaryPresent effect : T → Prop)
    (sustaining : primarySupport stage)
    (ceased : ¬ secondaryPresent stage)
    (primaryRule : ∀ t, primarySupport t → effect t) :
    (effect stage ∧ ¬ secondaryPresent stage) ∧ ¬ (∀ t, effect t → secondaryPresent t) := by
  have remains := primaryRule _ sustaining
  exact ⟨⟨remains,ceased⟩,fun h => ceased (h _ remains)⟩

/-- III.75.5, arg. 2. The objection infers deception from unaltered appearances and the absence of bread. Its bridge makes the natural judgment about underlying substance universal. -/
theorem ordinary_inference_from_appearances_would_be_deceptive_here_if_every_appearance_entitled_the_same_substance_judgment
    {T : Type}
    (after : T)
    (looksBread reallyBread correctlyInferred : T → Prop)
    (appearance : looksBread after)
    (change : ¬ reallyBread after)
    (license : ∀ t, correctlyInferred t → looksBread t → reallyBread t) :
    ¬ correctlyInferred after := fun h => change (license _ h appearance)

/-- III.75.5, ad 2. Aquinas assigns the sensible accidents to sense and substance to intellect. On the given institution, intellectual assent about the latter need not annul the true sensory report about the former. -/
theorem veridical_sensation_of_the_accidents_and_a_different_faith_judgment_about_substance_can_both_be_true
    {C : Type}
    (color presence : C)
    (sensed affirmed trueOf : C → Prop)
    (sight : sensed color)
    (secularTruth : ∀ c, sensed c → trueOf c)
    (faith : affirmed presence)
    (faithTruth : ∀ c, affirmed c → trueOf c)
    (boundary : ¬ sensed presence) :
    (trueOf color ∧ trueOf presence) ∧ color ≠ presence ∧ ¬ (∀ c, trueOf c → sensed c) := by
  have actual := faithTruth _ faith
  exact ⟨⟨secularTruth _ sight,actual⟩,fun h => boundary (h ▸ sight),fun h => boundary (h _ actual)⟩

/-- III.75.5, arg. 3. The objection appeals to reason beginning from sense. It adds a much stronger claim that sense itself determines the final substantial description of this gift. -/
theorem assuming_that_sense_decides_the_substance_would_put_the_faith_judgment_at_odds_with_that_assumption
    {G : Type}
    (altar : G)
    (sensoryBread substantialBread affirmedBody : G → Prop)
    (appearance : sensoryBread altar)
    (extension : ∀ g, sensoryBread g → substantialBread g)
    (exclusivity : ∀ g, affirmedBody g → ¬ substantialBread g) :
    ¬ affirmedBody altar := fun h => exclusivity _ h (extension _ appearance)

/-- III.75.5, ad 3. Aquinas expressly gives a reason in this reply. The identity of the sensible description before and after, established as compatible with a difference of presence in III.75.1, prevents a deduction of purely sensory identity of substance. -/
theorem a_faith_claim_about_a_substance_beyond_sense_cannot_be_refuted_merely_by_the_unchanged_sensible_profile
    {T S : Type}
    (before after : T)
    (sensibleProfile : T → S)
    (presence : T → Prop)
    (sameness : sensibleProfile before = sensibleProfile after)
    (prior : ¬ presence before)
    (institution : presence after) :
    ¬ (∀ x y, sensibleProfile x = sensibleProfile y → (presence x ↔ presence y)) := Aquinas.Tertia.identical_sensible_appearances_are_compatible_with_a_difference_in_what_faith_affirms T S before after sensibleProfile presence sameness prior institution

/-- III.75.5, arg. 4. The objector identifies what persists with the proper subject of conversion. With the additional exclusion of accidents from that role it infers their loss. -/
theorem making_every_persistent_feature_a_subject_of_change_would_force_the_accidents_to_be_such_a_subject
    {F : Type}
    (accidents : F)
    (persists isSubject : F → Prop)
    (identification : ∀ f, persists f → isSubject f)
    (exclusion : ¬ isSubject accidents) :
    ¬ persists accidents := fun h => exclusion (identification _ h)

/-- III.75.5, ad 4. Aquinas grants a likeness insofar as accidents remain, while denying that they are the proper subject of this conversion. The proof distinguishes the two predicates on that witness. -/
theorem a_feature_can_resemble_a_persisting_subject_while_the_conversion_lacks_a_proper_common_subject
    {F : Type}
    (accidents : F)
    (persists resemblesSubject isSubject : F → Prop)
    (continuity : persists accidents)
    (likeness : ∀ f, persists f → resemblesSubject f)
    (noSubject : ¬ isSubject accidents) :
    resemblesSubject accidents ∧ ¬ (∀ f, resemblesSubject f → isSubject f) := by
  have likeSubject := likeness _ continuity
  exact ⟨likeSubject,fun h => noSubject (h _ likeSubject)⟩

/-- III.75.5, s. c.. Aquinas attributes the quotation to Augustine in Prosper. Lanfranc’s reply applies Augustine’s general language about visible signs to the particular flesh and blood. Lombard IV.10 registers the additional identifying premise. -/
theorem the_unseen_reality_honored_through_a_visible_sign_requires_the_particular_eucharistic_identification
    {O : Type}
    (sign body other : O)
    (visible invisible honored : O → Prop)
    (signifies : O → O → Prop)
    (appearance : visible sign)
    (particular : signifies sign body ∧ invisible body)
    (norm : ∀ x y, visible x → signifies x y → invisible y → honored y)
    (counter : invisible other ∧ ¬ signifies sign other) :
    (honored body ∧ signifies sign body) ∧ ¬ (∀ y, invisible y → signifies sign y) := Lombard.the_honoring_of_an_unseen_reality_under_a_visible_sign_requires_a_further_premise_to_identify_it_as_the_body sign body other visible invisible honored signifies appearance particular norm counter

/-- III.75.5, co.. The Master’s IV.11 distinction covers the ordinary aversion and occasion for mockery. Aquinas adds the merit of faith in what is invisibly received as a third reason. -/
theorem the_same_sacramental_appearance_can_remove_two_visual_obstacles_while_leaving_an_object_for_faith
    {M : Type}
    (rite : M)
    (showsFlesh showsDrinking occasionsAversion occasionsRidicule receivedByFaith : M → Prop)
    (concealed : ¬ showsFlesh rite)
    (unseen : ¬ showsDrinking rite)
    (aversion : ∀ m, occasionsAversion m → showsFlesh m)
    (ridicule : ∀ m, occasionsRidicule m → showsDrinking m)
    (faith : receivedByFaith rite) :
    (¬ occasionsAversion rite ∧ ¬ occasionsRidicule rite) ∧ receivedByFaith rite := ⟨Lombard.one_mode_of_sacramental_presentation_can_avoid_both_the_sight_occasioning_revulsion_and_the_occasion_for_ridicule rite showsFlesh showsDrinking occasionsAversion occasionsRidicule concealed unseen aversion ridicule,faith⟩

/-- III.75.6, arg. 1. The inference takes the artificial origin of bread as sufficient to classify its form as accidental, and uses the previous article’s persistence result. -/
theorem if_every_form_attained_by_art_were_an_accident_the_bread_form_would_survive_with_the_accidents
    {F : Type}
    (breadForm : F)
    (madeByArt accidental persists : F → Prop)
    (craft : madeByArt breadForm)
    (classification : ∀ f, madeByArt f → accidental f)
    (continuity : ∀ f, accidental f → persists f) :
    persists breadForm := continuity _ (classification _ craft)

/-- III.75.6, ad 1. Aquinas attributes the substantial form of bread to natural principles at work through the baker’s art. Thus the relevant agency can genuinely be artificial in one respect while its product has a substantial form. -/
theorem art_can_order_natural_causes_without_making_the_form_they_produce_merely_accidental
    {F : Type}
    (breadForm : F)
    (preparedByArt throughNature substantial accidental : F → Prop)
    (craft : preparedByArt breadForm)
    (nature : throughNature breadForm)
    (productivity : ∀ f, throughNature f → substantial f)
    (difference : ∀ f, substantial f → ¬ accidental f) :
    (preparedByArt breadForm ∧ substantial breadForm) ∧ ¬ (∀ f, preparedByArt f → accidental f) := by
  have kind := productivity _ nature
  exact ⟨⟨craft,kind⟩,fun h => difference _ kind (h _ craft)⟩

/-- III.75.6, arg. 2. The objector treats conversion of bread’s substantial form into the soul as the only alternative to persistence. It thus links the bodily terminus with a particular principle of animation. -/
theorem the_argument_from_the_soul_requires_exhausting_the_ways_the_bread_form_could_cease
    (persists becomesSoul : Prop)
    (exclusiveDivision : persists ∨ becomesSoul)
    (exclusion : ¬ becomesSoul) :
    persists := exclusiveDivision.resolve_right exclusion

/-- III.75.6, ad 2. Aquinas says the soul gives the body its whole order of being, including bodily and living being. The relation of the change to bodily being can hold without a change into the soul as this principle of life. -/
theorem giving_bodily_being_and_giving_this_life_are_distinct_descriptions_even_where_one_soul_gives_both
    {R : Type}
    (bodily living : R)
    (givenBySoul reachedAsSuch : R → Prop)
    (oneForm : givenBySoul bodily ∧ givenBySoul living)
    (termGiven : reachedAsSuch bodily)
    (limitGiven : ¬ reachedAsSuch living) :
    (givenBySoul bodily ∧ givenBySoul living) ∧ bodily ≠ living ∧ ¬ (∀ r, givenBySoul r → reachedAsSuch r) := ⟨oneForm,fun h => limitGiven (h ▸ termGiven),fun h => limitGiven (h _ oneForm.2)⟩

/-- III.75.6, arg. 3. The objection treats continuing nutrition as diagnostic of the natural principle through which bread ordinarily nourishes. -/
theorem continuing_nourishment_would_require_the_old_substantial_form_if_the_operation_had_no_other_possible_source
    {S : Type}
    (after : S)
    (nutritive hasBreadForm : S → Prop)
    (operation : nutritive after)
    (exclusiveSource : ∀ s, nutritive s → hasBreadForm s) :
    hasBreadForm after := exclusiveSource _ operation

/-- III.75.6, ad 3. Sensible alteration follows the remaining accidents. Aquinas assigns other works of bread, including its nutritive capacity, to a power bestowed upon them. He develops that proposal in III.77. -/
theorem a_miraculously_conferred_operation_can_remain_after_its_ordinary_material_or_formal_principle_has_ceased
    {E : Type}
    (species : E)
    (conferred nourishes hasBreadForm : E → Prop)
    (bestowal : conferred species)
    (giftRule : ∀ e, conferred e → nourishes e)
    (change : ¬ hasBreadForm species) :
    nourishes species ∧ ¬ (∀ e, nourishes e → hasBreadForm e) := by
  have work := giftRule _ bestowal
  exact ⟨work,fun h => change (h _ work)⟩

/-- III.75.6, s. c.. The substantial form belongs to what the account calls the bread substance. The inference requires that total conversion exclude the persistence of each constituent in its former role. -/
theorem conversion_of_every_constituent_of_the_former_substance_excludes_the_persistence_of_its_substantial_form
    {F : Type}
    (form : F)
    (constituent persistsAsBefore : F → Prop)
    (part : constituent form)
    (totality : ∀ f, constituent f → ¬ persistsAsBefore f) :
    ¬ persistsAsBefore form := totality _ part

/-- III.75.6, co.. The reply distinguishes a form remaining in its own matter, in other matter, or apart. Each alternative has its own metaphysical cost. In particular Aquinas treats a genuinely separate form as actually intelligible and intellectual. -/
theorem a_remaining_bread_form_can_be_excluded_by_examining_its_own_matter_alien_matter_and_separate_existence
    (persists inOwn inOther apart breadRemains intellectual : Prop)
    (trichotomy : persists → inOwn ∨ inOther ∨ apart)
    (reconstitutes : inOwn → breadRemains)
    (change : ¬ breadRemains)
    (proportion : ¬ inOther)
    (separation : apart → intellectual)
    (kindGiven : ¬ intellectual) :
    ¬ persists := fun h => (trichotomy h).elim (fun a => change (reconstitutes a)) (fun t => t.elim proportion (fun a => kindGiven (separation a)))

end Aquinas.AppearancesTheObjectOfSightAndTheSubstantialForm
