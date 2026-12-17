import Scholasticism.Aquinas.TheInstitutorAtTheSupperAndTheTwoOccasionsOfJudassBread

namespace Aquinas.PassibilityTheModeOfPresenceAndTheTriduum

/-- III.81.3, arg. 1. The objection joins the transfiguration gloss to the gloss on the griddle offering in Leviticus. Its argument shifts from fitness for eating to the physical state of the body given. -/
theorem the_gloss_on_the_cross_would_entail_impassibility_at_the_supper_only_if_fitness_for_eating_required_the_postpassion_state
    {B : Type}
    (gift : B)
    (fitForMeal postPassion impassible : B → Prop)
    (supper : fitForMeal gift)
    (exclusivity : ∀ b, fitForMeal b → postPassion b)
    (glory : ∀ b, postPassion b → impassible b) :
    impassible gift := glory _ (exclusivity _ supper)

/-- III.81.3, ad 1. Aquinas distinguishes the mode in which the gift is given from a predicate of the body. He interprets the Levitical gloss by the Passion represented. -/
theorem the_passion_can_make_the_flesh_fit_as_the_object_of_a_memorial_without_specifying_an_impassible_state_of_the_body_at_institution
    {B : Type}
    (gift : B)
    (representsPassion fitForMeal intrinsicallyImpassible : B → Prop)
    (representation : representsPassion gift)
    (meaning : ∀ b, representsPassion b → fitForMeal b)
    (actualState : ¬ intrinsicallyImpassible gift) :
    fitForMeal gift ∧ ¬ (∀ b, fitForMeal b → intrinsicallyImpassible b) := by
  have fit := meaning _ representation
  exact ⟨fit,fun h => actualState (h _ fit)⟩

/-- III.81.3, arg. 2. The objection takes the contact reached in eating to be the contact under which a passible body is affected. The reply distinguishes the dimensions reached. -/
theorem inferring_injury_to_the_passible_body_from_eating_requires_contact_in_the_mode_proper_to_that_body
    {E : Type}
    (meal : E)
    (reachesSpecies reachesBody affects : E → Prop)
    (contact : reachesSpecies meal)
    (bridge : ∀ e, reachesSpecies e → reachesBody e)
    (physical : ∀ e, reachesBody e → affects e) :
    affects meal := physical _ (bridge _ contact)

/-- III.81.3, ad 2. Aquinas’s reply identifies the suppressed qualification of the physical inference. The contact is mediated by the dimensions of the species. -/
theorem contact_in_eating_that_terminates_at_the_species_does_not_immediately_act_on_christs_own_dimensions
    {E : Type}
    (meal : E)
    (reachesSpecies reachesBody affects : E → Prop)
    (contact : reachesSpecies meal)
    (limit : ¬ reachesBody meal)
    (condition : ∀ e, affects e → reachesBody e) :
    reachesSpecies meal ∧ ¬ affects meal := Aquinas.Tertia.external_contact_with_the_eucharistic_species_does_not_imply_contact_with_christs_own_dimensions E meal reachesSpecies reachesBody affects contact limit condition

/-- III.81.3, arg. 3. The objection compares the priest’s words now with Christ’s at the supper. Treating present impassibility as a term produced by the words yields its conclusion. -/
theorem the_equal_power_of_consecration_fixes_the_bodys_accidental_state_at_both_times_only_if_that_state_follows_directly_from_the_words
    {T : Type}
    (supper present : T)
    (equalPower : T → T → Prop)
    (impassible : T → Prop)
    (power : equalPower present supper)
    (risenState : impassible present)
    (transfer : ∀ t u, equalPower t u → impassible t → impassible u) :
    impassible supper := transfer _ _ power risenState

/-- III.81.3, ad 3. Aquinas distinguishes the substance reached by consecration from its actual accidents, which follow by concomitance. The temporal variation is consequently compatible with one efficacy. -/
theorem equal_power_of_the_words_can_make_the_same_body_present_while_different_accidental_conditions_follow_the_body_at_different_times
    {T B : Type}
    (supper risen : T)
    (body : B)
    (direct : T → B)
    (intrinsicallyImpassible presentImpassible : T → Prop)
    (sameBody : direct supper = body ∧ direct risen = body)
    (history : ¬ intrinsicallyImpassible supper ∧ intrinsicallyImpassible risen)
    (follows : ∀ t, presentImpassible t ↔ intrinsicallyImpassible t) :
    direct supper = direct risen ∧ ¬ presentImpassible supper ∧ presentImpassible risen := ⟨sameBody.1.trans sameBody.2.symm,fun h => history.1 ((follows _).mp h),(follows _).mpr history.2⟩

/-- III.81.3, s. c.. Aquinas draws on the possibility Innocent grants. Supposing the body given to be precisely the one possessed in its then state, its mortality is predicable of the body received. -/
theorem the_identification_of_the_body_given_with_the_body_then_possessed_transfers_its_passibility_to_the_gift
    {B : Type}
    (given possessed : B)
    (mortal passible : B → Prop)
    (identity : given = possessed)
    (condition : mortal possessed ∧ passible possessed) :
    mortal given ∧ passible given := identity ▸ condition

/-- III.81.3, co.. Aquinas rejects impassibility as an intrinsic condition of the body at the supper. The identity of the referent is compatible with differing spatial relations in proper appearance and sacramental presence. -/
theorem one_passible_body_can_have_two_modes_of_spatial_relation_and_only_one_need_permit_direct_local_injury
    {M B : Type}
    (ordinary sacramental : M)
    (christ : B)
    (referent : M → B)
    (passible : B → Prop)
    (sensitiveContact : M → Prop)
    (identity : referent ordinary = christ ∧ referent sacramental = christ)
    (condition : passible christ)
    (modes : sensitiveContact ordinary ∧ ¬ sensitiveContact sacramental) :
    (passible (referent ordinary) ∧ passible (referent sacramental)) ∧ ¬ (∀ m, passible (referent m) → sensitiveContact m) := by
  have first := identity.1.symm ▸ condition
  have second := identity.2.symm ▸ condition
  exact ⟨⟨first,second⟩,fun h => modes.2 (h _ second)⟩

/-- III.81.4, arg. 1. The objector transfers the Passion as cause of death to a requirement that the causal contact occur through the sign itself. -/
theorem the_exclusion_of_local_suffering_under_the_species_would_exclude_death_there_only_if_the_local_agency_and_intrinsic_outcome_had_to_coincide
    {M : Type}
    (sacramental : M)
    (causalContact deathPredicable : M → Prop)
    (mediation : ¬ causalContact sacramental)
    (locality : ∀ m, deathPredicable m → causalContact m) :
    ¬ deathPredicable sacramental := fun h => mediation (locality _ h)

/-- III.81.4, ad 1. Aquinas distinguishes having an injury inflicted through the species from the body dying. The intrinsic outcome has the same subject in the two manners of presence. -/
theorem the_impossibility_of_local_causal_contact_leaves_open_death_as_a_predicate_of_the_one_body_under_the_sign
    {M B : Type}
    (sacramental : M)
    (body : B)
    (referent : M → B)
    (dies : B → Prop)
    (contacted : M → Prop)
    (identity : referent sacramental = body)
    (mortality : dies body)
    (mediation : ¬ contacted sacramental) :
    dies (referent sacramental) ∧ ¬ contacted sacramental := ⟨identity.symm ▸ mortality,mediation⟩

/-- III.81.4, arg. 2. The objection invokes the usual presence of blood with the body. Applied without a time index, it conflicts with the account of death under consideration. -/
theorem the_objection_from_blood_and_body_requires_that_their_joint_presence_hold_even_at_the_time_of_actual_separation
    {T : Type}
    (passion : T)
    (together death : T → Prop)
    (ordinaryRule : ∀ t, together t)
    (separation : ∀ t, death t → ¬ together t) :
    ¬ death passion := fun h => separation _ h (ordinaryRule _)

/-- III.81.4, ad 2. Aquinas holds fixed the immediate terms of the two consecrations and varies the actual union on which their reciprocal presence depends. The statement is counterfactual for a consecration during the separation. -/
theorem the_continuing_direct_terms_of_bread_and_wine_are_compatible_with_the_loss_of_cross_presence_when_body_and_blood_are_separate
    {T : Type}
    (separation risen : T)
    (breadBody wineBlood joined breadBlood wineBody : T → Prop)
    (direct : breadBody separation ∧ wineBlood separation)
    (history : ¬ joined separation ∧ joined risen)
    (first : ∀ t, breadBlood t ↔ joined t)
    (second : ∀ t, wineBody t ↔ joined t) :
    (breadBody separation ∧ wineBlood separation ∧ ¬ breadBlood separation ∧ ¬ wineBody separation) ∧ (breadBlood risen ∧ wineBody risen) := ⟨⟨direct.1,direct.2,fun h => history.1 ((first _).mp h),fun h => history.1 ((second _).mp h)⟩,⟨(first _).mpr history.2,(second _).mpr history.2⟩⟩

/-- III.81.4, arg. 3. The objector invokes the soul’s presence with the body and death as their separation. The reply qualifies the scope of the presence premise. -/
theorem presence_of_the_soul_would_exclude_death_if_the_soul_were_unconditionally_present_with_the_body
    {T : Type}
    (deathTime : T)
    (soulPresent separated : T → Prop)
    (unrestricted : ∀ t, soulPresent t)
    (incompatibility : ∀ t, separated t → ¬ soulPresent t) :
    ¬ separated deathTime := fun h => incompatibility _ h (unrestricted _)

/-- III.81.4, ad 3. The qualification is the state of the reality. III.76.1 distinguishes personal assumption of each part from the soul’s actual union with the flesh. It follows that the soul is present concomitantly in the risen state and absent in the hypothesized triduum case. -/
theorem the_souls_absence_by_concomitance_during_the_triduum_is_compatible_with_the_divine_word_retaining_both_assumed_parts
    {T P : Type}
    (risen triduum : T)
    (soul flesh : P)
    (held : T → P → Prop)
    (informs presentWithBody : T → Prop)
    (assumption : held risen soul ∧ held risen flesh)
    (retained : ∀ p, held risen p → held triduum p)
    (living : informs risen)
    (death : ¬ informs triduum)
    (modeRule : ∀ t, presentWithBody t ↔ informs t) :
    (held triduum soul ∧ held triduum flesh) ∧ ¬ presentWithBody triduum ∧ presentWithBody risen := Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul.the_retention_of_both_parts_by_the_word_during_death_does_not_entail_the_souls_presence_through_its_union_with_the_body risen triduum soul flesh held informs presentWithBody assumption retained living death modeRule

/-- III.81.4, s. c.. The identification of the one Christ in the two cases supports transfer of the intrinsic predicate of dying. It makes no corresponding assertion about the external contact in each location. -/
theorem the_counterauthority_transfers_death_by_identity_of_the_subject_of_the_two_modes_of_presence
    {B : Type}
    (onCross underSign : B)
    (dies : B → Prop)
    (same : onCross = underSign)
    (event : dies onCross) :
    dies underSign := same ▸ event

/-- III.81.4, co.. The reserved sacrament is a counterfactual. Life, death and animation are predicated of the person in either respect. An act such as public mockery has an additional relation to external agents that is not carried over merely by personal identity. -/
theorem intrinsic_death_of_the_referent_and_extrinsic_acts_located_at_the_cross_can_have_different_attribution_conditions
    {M B : Type}
    (cross sign : M)
    (christ : B)
    (person : M → B)
    (dead : B → Prop)
    (mockedHere : M → Prop)
    (subject : person cross = christ ∧ person sign = christ)
    (history : dead christ)
    (externalAction : mockedHere cross ∧ ¬ mockedHere sign) :
    (dead (person cross) ∧ dead (person sign)) ∧ ¬ (∀ a b, person a = person b → mockedHere a → mockedHere b) := ⟨⟨subject.1.symm ▸ history,subject.2.symm ▸ history⟩,fun h => externalAction.2 (h _ _ (subject.1.trans subject.2.symm) externalAction.1)⟩

end Aquinas.PassibilityTheModeOfPresenceAndTheTriduum
