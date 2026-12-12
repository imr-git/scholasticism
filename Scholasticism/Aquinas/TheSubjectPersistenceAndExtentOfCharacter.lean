import Scholasticism.Aquinas.FromTheIncarnateWordToTheSacramentalRite
import Scholasticism.Aquinas.TheMarkOfWorshipAndItsFoundationInAPower

namespace Aquinas.TheSubjectPersistenceAndExtentOfCharacter

/-- III.63.4, arg. 1. Character is called a disposition to grace. The objection transfers the seat of grace to the mark under a rule requiring common subjects for every such relation. -/
theorem a_disposition_would_be_in_the_essence_with_grace_if_every_disposition_had_the_subject_of_its_remote_end
    {E S : Type}
    (mark grace : E)
    (essence : S)
    (disposesTo : E → E → Prop)
    (seated : E → S → Prop)
    (direction : disposesTo mark grace)
    (gift : seated grace essence)
    (transfer : ∀ x y s, disposesTo x y → seated y s → seated x s) :
    seated mark essence := transfer _ _ _ direction gift

/-- III.63.4, ad 1. John 4 calls for worship in spirit and truth. The gift enabling worthy exercise is a further end. The article’s account of faculties attributes the mark to the subject fitted for that immediate act. This leaves intact the help necessary for worthy performance. -/
theorem the_proximate_object_of_an_operative_designation_determines_its_subject_even_where_grace_enables_worthy_exercise
    {E F : Type}
    (mark : E)
    (faculty : F)
    (ordersToOperation dependsOnGrace : E → Prop)
    (fitted : F → Prop)
    (seated : E → F → Prop)
    (operation : ordersToOperation mark)
    (capacity : fitted faculty)
    (ontology : ∀ x f, ordersToOperation x → fitted f → seated x f)
    (worthiness : dependsOnGrace mark) :
    seated mark faculty ∧ dependsOnGrace mark := ⟨Aquinas.Tertia.an_operative_designation_belongs_to_the_power_from_which_the_act_proceeds E F mark faculty ordersToOperation fitted seated operation capacity ontology,worthiness⟩

/-- III.63.4, arg. 2. The objection grants the earlier conclusion that character is itself a power. It would rule out inherence in a faculty if every quality located there were either a habit or disposition in the sense just excluded. -/
theorem restricting_what_a_faculty_can_receive_to_habits_and_dispositions_would_exclude_the_character_on_the_previous_classification
    {E : Type}
    (mark : E)
    (inFaculty habit disposition : E → Prop)
    (restriction : ∀ x, inFaculty x → habit x ∨ disposition x)
    (classification : ¬ habit mark ∧ ¬ disposition mark) :
    ¬ inFaculty mark := fun h => (restriction _ h).elim classification.1 classification.2

/-- III.63.4, ad 2. The reply grants that the essence is the subject of the natural powers arising from it. Character comes from without and perfects a faculty already present. The two orders of perfection are thus consistent. -/
theorem a_spiritual_capacity_received_from_outside_need_not_be_a_natural_power_proceeding_from_essence
    {E : Type}
    (mark : E)
    (givenFromWithout intrinsicPower perfectsFaculty : E → Prop)
    (gift : givenFromWithout mark)
    (distinction : ∀ x, givenFromWithout x → ¬ intrinsicPower x)
    (operation : perfectsFaculty mark) :
    (¬ intrinsicPower mark ∧ perfectsFaculty mark) ∧ ¬ (∀ x, perfectsFaculty x → intrinsicPower x) := ⟨⟨distinction _ gift,operation⟩,fun all => distinction _ gift (all _ operation)⟩

/-- III.63.4, arg. 3. The objection appeals to a division of rational powers and the numerical unity of an accident’s subject. If both single seats are denied in an exhaustive division, no faculty remains. The reply challenges the exclusion of cognition. -/
theorem ruling_out_both_cognitive_and_appetitive_seats_eliminates_the_faculties_only_on_the_given_division
    {E : Type}
    (mark : E)
    (inFaculty inCognition inAppetite : E → Prop)
    (division : ∀ x, inFaculty x → inCognition x ∨ inAppetite x)
    (exclusions : ¬ inCognition mark ∧ ¬ inAppetite mark) :
    ¬ inFaculty mark := fun h => (division _ h).elim exclusions.1 exclusions.2

/-- III.63.4, ad 3. Exterior worship professes faith. Aquinas places faith in a cognitive power and assigns to it the mark that directly orders these acts. The intermediate term matters since an outward bodily act need not itself be purely speculative. -/
theorem the_profession_of_faith_in_worship_supplies_the_cognitive_relation_of_the_mark
    {E : Type}
    (mark : E)
    (directsWorship ordersToProfession inCognition : E → Prop)
    (office : directsWorship mark)
    (signs : ∀ x, directsWorship x → ordersToProfession x)
    (faculty : ∀ x, ordersToProfession x → inCognition x) :
    ordersToProfession mark ∧ inCognition mark := ⟨signs _ office,faculty _ (signs _ office)⟩

/-- III.63.4, s. c.. The counterargument applies the earlier definition in terms of the image of the Trinity. It depends on the premise that it is through its powers that the rational soul bears that image. -/
theorem the_definition_using_the_image_locates_the_mark_in_the_powers_under_the_given_account_of_that_image
    {E : Type}
    (mark : E)
    (accordingToImage inPowers : E → Prop)
    (definitionGiven : accordingToImage mark)
    (image : ∀ x, accordingToImage x → inPowers x) :
    inPowers mark := image _ definitionGiven

/-- III.63.5, arg. 1. The objection ranks grace higher as end and supposes that a more perfect accident must adhere at least as firmly. Only with this bridge would the loss of grace imply the loss of a lesser perfection. -/
theorem inferring_loss_of_character_from_loss_of_grace_requires_persistence_to_track_the_rank_of_perfection
    {E : Type}
    (mark grace : E)
    (lessPerfect : E → E → Prop)
    (losable : E → Prop)
    (endRank : lessPerfect mark grace)
    (loss : losable grace)
    (persistenceRule : ∀ x y, lessPerfect x y → losable y → losable x) :
    losable mark := persistenceRule _ _ endRank loss

/-- III.63.5, ad 1. The reply grounds perseverance of instrumental character in the principal agent. Grace as a complete form can be lost through mutable choice in this life. The article’s determination joins the permanence of Christ’s priesthood to the persistence of the intellectual subject. -/
theorem the_characters_derivation_from_the_eternal_priesthood_assigns_persistence_by_a_different_rule_from_grace
    {E : Type}
    (mark gift : E)
    (fromEternalPriesthood subjectPersists indelible : E → Prop)
    (priesthood : fromEternalPriesthood mark)
    (subject : subjectPersists mark)
    (ruleOfConsequence : ∀ x, fromEternalPriesthood x → subjectPersists x → indelible x)
    (wayfarer : ¬ indelible gift) :
    indelible mark ∧ mark ≠ gift := by
  have remains := Aquinas.Tertia.a_permanent_priesthood_and_an_incorruptible_subject_ground_indelibility E mark fromEternalPriesthood subjectPersists indelible priesthood subject ruleOfConsequence
  exact ⟨remains,fun same => wayfarer (same ▸ remains)⟩

/-- III.63.5, arg. 2. The objection moves from a change of worship to a change of sacramental designation. Its inference requires that every bearer continue personally to profess the worship to which the bearer was deputed. -/
theorem apostasy_would_erase_a_mark_if_its_presence_required_continued_profession_of_the_assigned_worship
    {P : Type}
    (apostate : P)
    (professes marked : P → Prop)
    (departure : ¬ professes apostate)
    (necessary : ∀ p, marked p → professes p) :
    ¬ marked apostate := fun h => departure (necessary _ h)

/-- III.63.5, ad 2. Augustine points to the practice of receiving those who have left through penance without rebaptism. Lombard IV.6 c.2 expressly invokes the preserved character of Christ when drawing the same distinction for baptism outside ecclesial unity. The application concerns the procedure on return. Aquinas adds the principal cause as the ground of permanence. -/
theorem the_unchanged_baptism_of_a_returning_recipient_is_compatible_with_the_need_for_reconciliation
    {P : Type}
    (returning : P)
    (christForm valid separated reconcile baptizeAgain : P → Prop)
    (form : christForm returning)
    (departure : separated returning)
    (effectiveness : ∀ p, christForm p → valid p)
    (oneBaptism : ∀ p, valid p → ¬ baptizeAgain p)
    (penance : ∀ p, separated p → reconcile p) :
    valid returning ∧ reconcile returning ∧ ¬ baptizeAgain returning := Lombard.a_valid_rite_precludes_rebaptism_even_where_reconciliation_is_still_required returning christForm valid separated reconcile baptizeAgain form departure effectiveness oneBaptism penance

/-- III.63.5, arg. 3. Matthew 22 supplies a comparison with marriage and generation after the resurrection. The argument assumes that the end for which the sacramental character remains is exhausted by exterior worship in the present life. -/
theorem cessation_of_exterior_worship_would_remove_the_mark_if_its_only_end_were_the_continuation_of_such_acts
    {S : Type}
    (glory : S)
    (exteriorCult markRemains : S → Prop)
    (endState : ¬ exteriorCult glory)
    (soleEnd : ∀ s, markRemains s → exteriorCult s) :
    ¬ markRemains glory := fun h => endState (soleEnd _ h)

/-- III.63.5, ad 3. Aquinas distinguishes cessation of exterior rites from what they were for. At the end a persistent designation can be to the glory of those who used it well and to the shame of those who did not. These qualifications prevent an inference of uniform reward merely from the common mark. -/
theorem a_common_end_of_exterior_acts_can_persist_after_the_acts_cease_and_have_different_consequences_for_their_bearers
    {P : Type}
    (good bad : P)
    (marked faithful honor shame : P → Prop)
    (first : marked good ∧ faithful good)
    (second : marked bad ∧ ¬ faithful bad)
    (goodEnd : ∀ p, marked p → faithful p → honor p)
    (badEnd : ∀ p, marked p → ¬ faithful p → shame p) :
    honor good ∧ shame bad ∧ good ≠ bad := ⟨goodEnd _ first.1 first.2,badEnd _ second.1 second.2,fun same => second.2 (same ▸ first.2)⟩

/-- III.63.5, s. c.. Augustine’s comparison contrasts recognition after pardon with a new inscription. In the same discussion he argues from return to church administration in baptism and orders. Lombard IV.25 c.1 preserves the case of a returning minister, whose office may still be withheld. The distinction is an application of the persistence being argued. -/
theorem augustines_recognition_of_an_existing_mark_supports_nonrepetition_on_reconciliation
    {P : Type}
    (minister : P)
    (remainsOrdained mayExercise needsReordination : P → Prop)
    (continuity : remainsOrdained minister)
    (discipline : ¬ mayExercise minister)
    (integrity : ∀ p, remainsOrdained p → ¬ needsReordination p) :
    ¬ needsReordination minister ∧ ¬ (∀ p, remainsOrdained p → mayExercise p) := Lombard.retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return minister remainsOrdained mayExercise needsReordination continuity discipline integrity

/-- III.63.6, arg. 1. The objection extends participation in priesthood to all the sacraments, then reverses the predication of participation of a character. A universal inference requires this converse to hold for every way of participating. -/
theorem participation_in_an_effect_of_christs_priesthood_implies_character_only_under_an_unrestricted_converse
    {R : Type}
    (affordsParticipation imprints : R → Prop)
    (gifts : ∀ r, affordsParticipation r)
    (identification : ∀ r, affordsParticipation r → imprints r) :
    ∀ r, imprints r := fun r => identification r (gifts r)

/-- III.63.6, ad 1. Every sacrament gives some effect of Christ’s priesthood. Penance restores the former standing without a new appointment for worship. The example prevents reversal of the statement that a sacrament imprinting character gives a participation. -/
theorem a_penance_that_restores_the_prior_state_distinguishes_receiving_a_priestly_effect_from_being_deputed_anew
    {R : Type}
    (penance : R)
    (providesEffect appoints imprints : R → Prop)
    (restoration : providesEffect penance)
    (noNewOffice : ¬ appoints penance)
    (need : ∀ r, imprints r → appoints r) :
    (providesEffect penance ∧ ¬ imprints penance) ∧ ¬ (∀ r, providesEffect r → imprints r) := by
  have absent : ¬ imprints penance := fun h => noNewOffice (need _ h)
  exact ⟨⟨restoration,absent⟩,fun universal => absent (universal _ restoration)⟩

/-- III.63.6, arg. 2. The objection analogizes an inanimate object’s consecration to the character in a soul. Assigning the same meaning to every sacramental sanctification then yields a universal claim. -/
theorem a_single_sense_of_consecration_would_extend_character_to_every_rite_that_sanctifies
    {R : Type}
    (sanctifies consecrates imprints : R → Prop)
    (common : ∀ r, sanctifies r)
    (singleSense : ∀ r, sanctifies r → consecrates r)
    (analogy : ∀ r, consecrates r → imprints r) :
    ∀ r, imprints r := fun r => analogy r (singleSense r (common r))

/-- III.63.6, ad 2. Sanctification by purification from sin is common. Consecration by deputation has a narrower extension. Reuse the prologue’s result for baptism, confirmation, orders and penance to display both the shared marks of the first three and a counterinstance for a universal inference from grace. -/
theorem the_prologues_distinction_of_principal_and_secondary_effects_excludes_a_character_from_every_reception_of_grace
    {R : Type}
    (baptism confirmation orders penance : R)
    (deputes marks givesGrace : R → Prop)
    (entrance : deputes baptism)
    (strength : deputes confirmation)
    (ministry : deputes orders)
    (office : ∀ r, deputes r → marks r)
    (restoration : givesGrace penance)
    (noNewOffice : ¬ marks penance) :
    (marks baptism ∧ marks confirmation ∧ marks orders) ∧ ¬ (∀ r, givesGrace r → marks r) := Aquinas.FromTheIncarnateWordToTheSacramentalRite.a_sacrament_can_have_grace_as_its_principal_effect_without_imprinting_a_character baptism confirmation orders penance deputes marks givesGrace entrance strength ministry office restoration noNewOffice

/-- III.63.6, arg. 3. The objection uses the threefold classification as sign only, reality and sign, and reality only. To make the existence of some middle item entail the existence of a character, every relevant middle item would have to be one. -/
theorem an_intermediate_reality_in_each_rite_would_establish_character_everywhere_if_every_intermediate_were_a_character
    {R E : Type}
    (middle bearsCharacter : R → E → Prop)
    (triplet : ∀ r, ∃ e, middle r e)
    (identityRule : ∀ r e, middle r e → bearsCharacter r e) :
    ∀ r, ∃ e, bearsCharacter r e := by
  intro r
  obtain ⟨item,h⟩ := triplet r
  exact ⟨item,identityRule _ _ h⟩

/-- III.63.6, ad 3. The reply distinguishes predicating the middle term of character from the converse. The Eucharist, to which Aquinas turns later, gives the specific alternative: as Lombard IV.8 c.7 explains, the body is signified by the species and signifies ecclesial unity. Given that this Eucharistic reality is not a character, the converse fails. -/
theorem calling_character_both_reality_and_sign_does_not_make_every_such_intermediate_a_character
    {E : Type}
    (species body unity : E)
    (pointsTo : E → E → Prop)
    (isCharacter : E → Prop)
    (visible : pointsTo species body)
    (ecclesial : pointsTo body unity)
    (distinction : ¬ isCharacter body) :
    (∃ r, pointsTo species r ∧ pointsTo r unity) ∧ ¬ (∀ r, pointsTo species r → pointsTo r unity → isCharacter r) := ⟨Lombard.the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity species body unity pointsTo visible ecclesial,fun all => distinction (all _ visible ecclesial)⟩

/-- III.63.6, s. c.. The article argues from indelibility to the absence of repetition. A rite that can be repeated, such as penance, therefore refutes the claim that all the sacraments imprint character. -/
theorem the_repeatability_of_penance_provides_a_counterexample_to_universal_character
    {R : Type}
    (penance : R)
    (repeats character : R → Prop)
    (practice : repeats penance)
    (indelible : ∀ r, character r → ¬ repeats r) :
    ¬ character penance ∧ ¬ (∀ r, character r) := ⟨fun h => indelible _ h practice,fun universal => indelible _ (universal _) practice⟩

end Aquinas.TheSubjectPersistenceAndExtentOfCharacter
