import Scholasticism.Aquinas.FaithInItsSubjects
import Scholasticism.Aquinas.PlaceMovementAndTheCessationOfARelation

namespace Aquinas.SeeingTheGiftAndJudgingExtraordinaryAppearances

/-- III.76.7, arg. 1. The objection imagines the species as a veil between an observer and a body otherwise acting upon its surroundings to make itself visible. It claims that a glorified eye could overcome that obstacle. -/
theorem removing_a_veil_would_enable_direct_sight_only_if_occlusion_were_the_whole_obstacle
    {O : Type}
    (glorified : O)
    (clearsVeil directlySees : O → Prop)
    (vision : clearsVeil glorified)
    (soleObstacle : ∀ e, clearsVeil e → directlySees e) :
    directlySees glorified := soleObstacle _ vision

/-- III.76.7, ad 1. According to Aquinas, the body’s own accidents do not act directly on the surrounding medium under this mode of presence. That condition limits bodily access even apart from the proposed veil. -/
theorem the_absence_of_a_direct_optical_relation_through_christs_own_qualities_survives_a_hypothetical_removal_of_occlusion
    {R : Type}
    (body : R)
    (opticallyAvailable actsThroughOwnQualities : R → Prop)
    (alienSpecies : ¬ actsThroughOwnQualities body)
    (mediumRule : ∀ r, opticallyAvailable r → actsThroughOwnQualities r) :
    ¬ opticallyAvailable body := Aquinas.Tertia.a_substance_under_alien_accidents_lies_beyond_the_proper_object_of_bodily_sight R body opticallyAvailable actsThroughOwnQualities alienSpecies mediumRule

/-- III.76.7, arg. 2. Philippians 3 supplies conformity of the saints’ bodies to Christ. The objector needs that conformity to extend to this particular act of his own eye. -/
theorem the_appeal_to_glorified_conformity_transfers_christs_self_sight_only_if_that_feature_is_common_to_all_glorified_eyes
    {O : Type}
    (christ saint : O)
    (glorified seesUnder : O → Prop)
    (common : glorified christ ∧ glorified saint)
    (selfSight : seesUnder christ)
    (transfer : ∀ x y, glorified x → glorified y → seesUnder x → seesUnder y) :
    seesUnder saint := transfer _ _ common.1 common.2 selfSight

/-- III.76.7, ad 2. Aquinas says Christ’s own bodily eye sees himself, whereas the mode of being under this sign belongs to intellectual apprehension. The relation of his own eye to the gift also differs from the other glorified eyes. -/
theorem seeing_ones_own_body_is_distinct_from_seeing_the_manner_in_which_it_is_sacramentally_present
    {O : Type}
    (christ saint : O)
    (seesPerson seesMode itselfPresent : O → Prop)
    (selfSight : seesPerson christ)
    (intellectualLimit : ¬ seesMode christ)
    (ownEye : itselfPresent christ)
    (otherEye : ¬ itselfPresent saint) :
    (seesPerson christ ∧ ¬ seesMode christ) ∧ christ ≠ saint ∧ ¬ (∀ e, seesPerson e → seesMode e) := ⟨⟨selfSight,intellectualLimit⟩,fun h => otherEye (h ▸ ownEye),fun h => intellectualLimit (h _ selfSight)⟩

/-- III.76.7, arg. 3. The objection combines Luke 20 on the risen and the angels with signs of angelic or demonic recognition. It then transfers that recognition to a bodily faculty. -/
theorem equality_with_angels_would_extend_to_bodily_vision_only_if_their_knowledge_were_itself_bodily
    {A : Type}
    (angel risen : A)
    (recognizes seesBodily : A → Prop)
    (signs : recognizes angel)
    (senses : ∀ a, recognizes a → seesBodily a)
    (equalityRule : seesBodily angel → seesBodily risen) :
    seesBodily risen := equalityRule (senses _ signs)

/-- III.76.7, ad 3. On Aquinas’s account angels lack bodily eyes. Intellect is the relevant faculty whether he speaks of a good or bad angel. -/
theorem knowledge_attributed_to_an_angel_does_not_supply_an_example_of_a_bodily_eye_seeing_the_sacramental_mode
    {A : Type}
    (angel : A)
    (recognizes bodilyEye seesBodily : A → Prop)
    (recognition : recognizes angel)
    (nature : ¬ bodilyEye angel)
    (instrument : ∀ a, seesBodily a → bodilyEye a) :
    recognizes angel ∧ ¬ (∀ a, recognizes a → seesBodily a) := ⟨recognition,fun h => nature (instrument _ (h _ recognition))⟩

/-- III.76.7, s. c.. Aquinas reads Isaiah 33 of sight of Christ in his own beauty. With the assumption that the same eye does not see the same thing at that time in two distinct forms, the second form is excluded. -/
theorem seeing_the_king_in_his_beauty_excludes_a_simultaneous_second_visible_form_on_the_counterauthoritys_criterion
    {F : Type}
    (proper sacramental : F)
    (seenBySameEye : F → Prop)
    (vision : seenBySameEye proper)
    (uniqueness : ∀ x y, seenBySameEye x → seenBySameEye y → x = y)
    (forms : proper ≠ sacramental) :
    ¬ seenBySameEye sacramental := fun h => forms (uniqueness _ _ vision h)

/-- III.76.7, co.. Aquinas differentiates God’s knowledge, the blessed intellect’s participation, the wayfarer’s faith, and demonic assent from the force of signs. II–II.5.2 gives the specific distinction needed for the last case, also illustrated by James 2:19. -/
theorem intellectual_assent_produced_by_signs_can_differ_from_the_willing_faith_and_the_beatific_vision_of_the_just
    {P : Type}
    (demon : P)
    (seesSigns assents lovesTruth praisedFaith : P → Prop)
    (evidence : seesSigns demon)
    (inference : ∀ p, seesSigns p → assents p)
    (aversion : ¬ lovesTruth demon)
    (will : ∀ p, praisedFaith p → lovesTruth p) :
    assents demon ∧ ¬ praisedFaith demon := Aquinas.FaithInItsSubjects.recognition_of_signs_differs_from_willing_faith seesSigns assents lovesTruth praisedFaith demon evidence inference aversion will

/-- III.76.8, arg. 1. The objection reasons from appearance of a child or flesh to cessation of the previous species, then applies the rule concerning loss of the sacrament. The first inference is contested. -/
theorem loss_of_the_ordinary_visual_appearance_would_end_presence_only_if_it_were_loss_of_the_constitutive_species
    {E : Type}
    (event : E)
    (changedLook speciesCease giftPresent : E → Prop)
    (appearance : changedLook event)
    (lossRule : ∀ e, changedLook e → speciesCease e)
    (dependence : ∀ e, speciesCease e → ¬ giftPresent e) :
    ¬ giftPresent event := dependence _ (lossRule _ appearance)

/-- III.76.8, ad 1. Aquinas distinguishes no change in the sign itself from a change touching visible qualities while the primary dimensions remain. The earlier result yields the combination of altered appearance and continuing presence in the second case. -/
theorem remaining_dimensions_can_sustain_presence_even_where_some_visible_features_have_changed
    {E : Type}
    (event : E)
    (dimensions altered present : E → Prop)
    (foundation : dimensions event)
    (difference : altered event)
    (continuance : ∀ e, dimensions e → present e) :
    altered event ∧ present event := Aquinas.Tertia.an_extraordinary_appearance_can_change_what_is_seen_while_the_sacramental_dimensions_remain E event dimensions altered present foundation difference continuance

/-- III.76.8, arg. 2. The objector contrasts the risen form with a child or a small piece of flesh and then excludes the ordinary eucharistic form. The conclusion depends on exhausting the alternatives. -/
theorem excluding_both_available_appearances_would_exclude_presence_if_the_two_were_the_only_possible_ways_of_appearing
    (properForm familiarSign realPresence : Prop)
    (classification : realPresence → properForm ∨ familiarSign)
    (first : ¬ properForm)
    (second : ¬ familiarSign) :
    ¬ realPresence := fun h => (classification h).elim first second

/-- III.76.8, ad 2. Aquinas gives two possible seats of the altered appearance. Either leaves room for the distinction between a newly formed appearance and the proper visible form of the risen Christ. -/
theorem the_observer_or_the_remaining_dimensions_can_account_for_an_extraordinary_appearance_without_its_being_christs_own_form
    {E : Type}
    (event : E)
    (observerChanged objectiveChange ownForm : E → Prop)
    (casesGiven : observerChanged event ∨ objectiveChange event)
    (first : ∀ e, observerChanged e → ¬ ownForm e)
    (second : ∀ e, objectiveChange e → ¬ ownForm e) :
    ¬ ownForm event := casesGiven.elim (first _) (second _)

/-- III.76.8, arg. 3. The objection treats the new appearance as requiring a new consecration of its own. The reply denies that the principal dimensions were replaced. -/
theorem requiring_a_new_consecration_of_every_new_appearance_would_exclude_presence_under_that_appearance
    {F : Type}
    (newLook : F)
    (independentlyConsecrated giftPresentUnder : F → Prop)
    (notRepeated : ¬ independentlyConsecrated newLook)
    (newAct : ∀ f, giftPresentUnder f → independentlyConsecrated f) :
    ¬ giftPresentUnder newLook := fun h => notRepeated (newAct _ h)

/-- III.76.8, ad 3. The reply retains the dimensions under which the prior act was complete. A change in other accidents therefore need not imply that a second dimensional base was newly consecrated. -/
theorem altered_color_and_one_continuing_dimensional_base_allow_a_continuous_consecrated_sign
    {T Q C : Type}
    (before after : T)
    (dimensions : T → Q)
    (color : T → C)
    (consecratedBase : Q → Prop)
    (stability : dimensions before = dimensions after)
    (look : color before ≠ color after)
    (original : consecratedBase (dimensions before)) :
    consecratedBase (dimensions after) ∧ color before ≠ color after := ⟨stability ▸ original,look⟩

/-- III.76.8, s. c.. The counterauthority adduces continuing reverence, with divine worship owed to Christ. An inference from the practice requires the theological premise that the practice is appropriate to its object. -/
theorem the_argument_from_continued_adoration_depends_on_the_propriety_of_that_adoration
    {E : Type}
    (appearance : E)
    (exhibited appropriate christPresent : E → Prop)
    (practice : exhibited appearance)
    (warrant : appropriate appearance)
    (objectRule : ∀ e, exhibited e → appropriate e → christPresent e) :
    christPresent appearance := objectRule _ practice warrant

/-- III.76.8, co.. Augustine’s Emmaus account in III.55.4 distinguishes the intended true signification of an enacted appearance from an unintended literal proposition. Aquinas here applies the same distinction to an appearance signifying real presence. -/
theorem an_enacted_appearance_can_signify_the_truth_of_presence_without_asserting_identity_with_the_form_seen
    {F C : Type}
    (figure : F)
    (present picturedIdentity : C)
    (intended : F → C)
    (asserted : F → C → Prop)
    (meaning : intended figure = present)
    (semantics : ∀ f c, asserted f c ↔ intended f = c)
    (distinction : present ≠ picturedIdentity) :
    asserted figure present ∧ ¬ asserted figure picturedIdentity := Aquinas.EnactedFiguresAndTheSignsOfRising.the_action_on_the_emmaus_road_can_signify_the_disciples_estrangement_without_asserting_a_false_identity figure present picturedIdentity intended asserted meaning semantics distinction

end Aquinas.SeeingTheGiftAndJudgingExtraordinaryAppearances
