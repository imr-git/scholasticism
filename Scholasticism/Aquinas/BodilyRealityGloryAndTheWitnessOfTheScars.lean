import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
import Scholasticism.Aquinas.TheSensesOfRisingItsDateAndItsAgent

namespace Aquinas.BodilyRealityGloryAndTheWitnessOfTheScars

/-- III.54.1, arg. 1. John 20 is read with a universal principle of bodily exclusion. Under that unqualified rule the reported entry would exclude bodily reality. The reply asks which agent accounts for the event. -/
theorem entry_with_the_doors_closed_would_exclude_a_body_on_an_unexceptional_rule_for_spatial_occupancy
    {P : Type}
    (christ : P)
    (closedEntry realBody : P → Prop)
    (john : closedEntry christ)
    (physics : ∀ p, realBody p → ¬ closedEntry p) :
    ¬ realBody christ := fun h => physics _ h john

/-- III.54.1, ad 1. Thomas reports a theory attributing entry through closed doors to a property of glory and reserves its general assessment. The explanation he uses here adduces united divinity. A particular event can be attributed to divine power while its attribution to an intrinsic bodily capacity remains undecided. -/
theorem a_divinely_effected_event_need_not_be_an_intrinsic_capacity_of_all_glorified_bodies
    {E : Type}
    (entry : E)
    (actual byDivinity : E → Prop)
    (john : actual entry)
    (explanation : ∀ e, actual e → byDivinity e) :
    byDivinity entry ∧ (∃ capacities : E → Prop, ¬ capacities entry ∧ byDivinity entry) ∧ (∃ capacities : E → Prop, capacities entry ∧ byDivinity entry) := by
  have effect := explanation _ john
  exact ⟨effect,⟨fun _ => False,id,effect⟩,⟨fun _ => True,True.intro,effect⟩⟩

/-- III.54.1, arg. 2. The objector takes the Emmaus disciples’ loss of sight in Luke as incompatible with a real surviving body. Its causal premise leaves no place for voluntary withdrawal from sight. -/
theorem disappearance_would_entail_destruction_if_a_real_body_could_never_cease_to_be_visible_in_any_other_way
    {P : Type}
    (christ : P)
    (disappeared survives realBody : P → Prop)
    (luke : disappeared christ)
    (life : survives christ)
    (exclusive : ∀ p, realBody p → disappeared p → ¬ survives p) :
    ¬ realBody christ := fun h => exclusive _ h luke life

/-- III.54.1, ad 2. Thomas uses spiritual for bodily powers subject to spirit, then distinguishes the disappearance from corruption. Lombard IV.44 c.3, following Augustine, distinguishes such a body from an incorporeal spirit. Applied here it leaves the body real at the time it ceases to appear. -/
theorem a_body_subject_to_spirit_can_cease_to_be_seen_without_becoming_an_incorporeal_spirit
    {E : Type}
    (risen : E)
    (body incorporeal freed spiritual noLongerSeen : E → Prop)
    (corporeal : body risen)
    (glorious : freed risen)
    (description : ∀ e, body e → freed e → spiritual e)
    (exclusion : ∀ e, body e → ¬ incorporeal e)
    (luke : noLongerSeen risen) :
    (spiritual risen ∧ ¬ incorporeal risen) ∧ noLongerSeen risen := by
  have master := Lombard.calling_a_risen_body_spiritual_does_not_reclassify_it_as_an_incorporeal_spirit risen body incorporeal freed spiritual corporeal glorious description exclusion
  exact ⟨⟨master.1,master.2.1⟩,luke⟩

/-- III.54.1, arg. 3. Mark 16 speaks of another form. If the same real body always produced the same appearance, a difference in appearance would count against an identification of the body. -/
theorem a_change_of_apparent_figure_would_entail_a_different_body_under_a_one_to_one_appearance_rule
    {T A : Type}
    (before after : T)
    (appearance : T → A)
    (sameBody : T → T → Prop)
    (mark : appearance before ≠ appearance after)
    (rule : ∀ x y, sameBody x y → appearance x = appearance y) :
    ¬ sameBody before after := fun h => mark (rule _ _ h)

/-- III.54.1, ad 3. The reply distinguishes the face’s features from the appearance presented under a mode of glory. A constant subject observed under two appearances refutes the universal inference from a difference in appearance to a new subject. -/
theorem fixed_bodily_features_are_compatible_with_a_different_appearance_to_observers
    {T B A : Type}
    (earlier later : T)
    (body : T → B)
    (appearance : T → A)
    (features : body earlier = body later)
    (sight : appearance earlier ≠ appearance later) :
    (body earlier = body later ∧ appearance earlier ≠ appearance later) ∧ ¬ (∀ a b, body a = body b → appearance a = appearance b) := ⟨⟨features,sight⟩,fun all => sight (all _ _ features)⟩

/-- III.54.1, s. c.. Luke 24 contrasts the disciples’ initial inference with the displayed flesh and bones. On the text’s criterion, the observed characteristic excludes the proposed phantom or spirit alone. -/
theorem flesh_and_bones_in_luke_exclude_the_disciples_initial_spirit_only_interpretation
    {P : Type}
    (risen : P)
    (fleshAndBones spiritAlone : P → Prop)
    (luke : fleshAndBones risen)
    (distinction : ∀ p, spiritAlone p → ¬ fleshAndBones p) :
    ¬ spiritAlone risen := fun h => distinction _ h luke

/-- III.54.2, arg. 1. The objection reads Matthew 13 on the luminosity of the just, then takes the familiar color perceived by the disciples to exclude glory. This requires permanent manifestation of brightness to those seeing it. -/
theorem a_glorious_body_would_be_excluded_if_all_its_appearances_had_to_be_visibly_radiant
    {P : Type}
    (risen : P)
    (visiblyRadiant glorious : P → Prop)
    (ordinary : ¬ visiblyRadiant risen)
    (manifest : ∀ p, glorious p → visiblyRadiant p) :
    ¬ glorious risen := fun h => ordinary (manifest _ h)

/-- III.54.2, ad 1. The reply treats the visible display as subject to Christ’s will. Hence a person can have the gift of glory while appearing to a witness in a familiar way. The witness’s perception does not measure the permanent gift exhaustively. -/
theorem an_ordinary_colored_appearance_can_occur_when_the_attribute_of_brightness_is_not_manifested
    {P : Type}
    (risen : P)
    (hasGlory familiar manifestsBrightness : P → Prop)
    (glory : hasGlory risen)
    (sign : familiar risen ∧ ¬ manifestsBrightness risen) :
    (hasGlory risen ∧ familiar risen) ∧ ¬ (∀ p, hasGlory p → manifestsBrightness p) := ⟨⟨glory,sign.1⟩,fun all => sign.2 (all _ glory)⟩

/-- III.54.2, arg. 2. The objector reads Gregory’s observation about tangibility without a qualification regarding ordinary nature. Coupled with Luke’s evidence for tangibility and the incorruption required for glory it would exclude glory. -/
theorem the_maxim_that_every_tangible_body_is_corruptible_would_conflict_with_glory
    {P : Type}
    (risen : P)
    (tangible corruptible glorious : P → Prop)
    (luke : tangible risen)
    (ordinary : ∀ p, tangible p → corruptible p)
    (incorruption : ∀ p, glorious p → ¬ corruptible p) :
    ¬ glorious risen := fun h => incorruption _ h (ordinary _ luke)

/-- III.54.2, ad 2. The reply uses Augustine Letter 118 to Dioscorus about the vitality of incorruption. The article’s argument about undelayed overflow gives bodily glory, and the particular case of a body that can be touched refutes the proposed incompatibility. -/
theorem augustines_overflow_from_the_soul_can_explain_incorruptibility_while_tangibility_is_retained
    {P : Type}
    (christ : P)
    (soulGlory unhindered bodyGlory tangible : P → Prop)
    (beatitude : soulGlory christ)
    (rising : unhindered christ)
    (rule : ∀ p, soulGlory p → unhindered p → bodyGlory p)
    (luke : tangible christ) :
    (bodyGlory christ ∧ tangible christ) ∧ ¬ (∀ p, tangible p → ¬ bodyGlory p) := by
  have glory := Aquinas.Tertia.the_unimpeded_glory_of_the_soul_reaches_the_resumed_body P christ soulGlory unhindered bodyGlory beatitude rising rule
  exact ⟨⟨glory,luke⟩,fun all => all _ luke glory⟩

/-- III.54.2, arg. 3. The objection reads eating in Luke and John as evidence that the animal body still requires sustenance. Its inference from action to need is the contested premise. -/
theorem eating_would_exclude_a_spiritual_body_if_every_use_of_food_expressed_necessity
    {P : Type}
    (christ : P)
    (eats needsFood spiritual : P → Prop)
    (gospels : eats christ)
    (inference : ∀ p, eats p → needsFood p)
    (freedom : ∀ p, spiritual p → ¬ needsFood p) :
    ¬ spiritual christ := fun h => freedom _ h (inference _ gospels)

/-- III.54.2, ad 3. Augustine City of God XIII.22 treats Christ’s eating as an exercise of power. Bede compares thirsty earth with a sunbeam taking up water. The argument is the distinction between a capacity shown in action and a need served by it. -/
theorem an_act_of_eating_can_manifest_bodily_power_without_implying_a_need_for_food
    {P : Type}
    (christ : P)
    (ate neededFood couldEat : P → Prop)
    (luke : ate christ)
    (power : ∀ p, ate p → couldEat p)
    (noNeed : ¬ neededFood christ) :
    (couldEat christ ∧ ¬ neededFood christ) ∧ ¬ (∀ p, ate p → neededFood p) := ⟨⟨power _ luke,noNeed⟩,fun all => noNeed (all _ luke)⟩

/-- III.54.2, s. c.. Philippians 3:21 compares future transformation with the body of Christ’s glory. Taking the possessive referent as Christ gives a glorious body in the exemplar relation. -/
theorem philippians_identifies_the_glorious_body_of_christ_as_the_pattern_of_conformity
    {P : Type}
    (people christ : P)
    (conformedTo : P → P → Prop)
    (glorious : P → Prop)
    (paul : conformedTo people christ ∧ glorious christ) :
    ∃ p, conformedTo people p ∧ glorious p := ⟨christ,paul⟩

/-- III.54.3, arg. 1. The objection reads 1 Corinthians 15:50 as excluding the composition of a human body from the kingdom. Combined with the claim of Christ’s presence there this would deny that composition. -/
theorem the_exclusion_of_flesh_and_blood_would_exclude_bodily_integrity_under_a_material_only_reading
    {P : Type}
    (risen : P)
    (fleshAndBlood inKingdom : P → Prop)
    (heaven : inKingdom risen)
    (reading : ∀ p, fleshAndBlood p → ¬ inKingdom p) :
    ¬ fleshAndBlood risen := fun h => reading _ h heaven

/-- III.54.3, ad 1. Gregory takes one reading as bodily fault and Augustine takes another as bodily corruption. Luke’s flesh and bones can remain while corruption is excluded. The Pauline continuation about corruption supplies the contextual qualification. -/
theorem the_next_clause_of_first_corinthians_supports_a_distinction_between_bodily_substance_and_corruption
    {P : Type}
    (risen : P)
    (bodily corrupt inKingdom : P → Prop)
    (luke : bodily risen)
    (glory : inKingdom risen)
    (paul : ∀ p, inKingdom p → ¬ corrupt p) :
    (bodily risen ∧ ¬ corrupt risen) ∧ ¬ (∀ p, bodily p → corrupt p) := by
  have preserved := paul _ glory
  exact ⟨⟨luke,preserved⟩,fun all => preserved (all _ luke)⟩

/-- III.54.3, arg. 2. The objection appeals to ancient humoral physiology. The inference requires more than the presence of a bodily constituent. It requires its usual changeability to be inseparable from its presence in this case. -/
theorem retaining_a_constituent_would_require_corruptibility_if_its_usual_conditions_were_inseparable_from_it
    {P : Type}
    (body : P)
    (hasHumors corruptible : P → Prop)
    (incorrupt : ¬ corruptible body)
    (ordinary : ∀ p, hasHumors p → corruptible p) :
    ¬ hasHumors body := fun h => incorrupt (ordinary _ h)

/-- III.54.3, ad 2. Augustine to Consentius pairs features retained with conditions removed. Taking continued motion and absence of weariness as an example gives a body for which movement does not entail fatigue. -/
theorem retaining_shape_and_motion_does_not_logically_require_retaining_fatigue_and_corruption
    {P : Type}
    (risen : P)
    (shape moves fatigued : P → Prop)
    (integrity : shape risen ∧ moves risen)
    (glory : ¬ fatigued risen) :
    (shape risen ∧ moves risen) ∧ ¬ (∀ p, moves p → fatigued p) := ⟨integrity,fun all => glory (all _ integrity.2)⟩

/-- III.54.3, arg. 3. A relic claim would challenge integrity only if the material belonged to the original body and was absent from the restored body. The two conditions together would supply a counterinstance to total restoration. -/
theorem the_relic_objection_requires_both_provenance_from_the_suffering_body_and_exclusion_from_the_risen_body
    {M : Type}
    (token : M)
    (belongs restored : M → Prop)
    (provenance : belongs token)
    (separate : ¬ restored token) :
    ¬ (∀ m, belongs m → restored m) := fun all => separate (all _ provenance)

/-- III.54.3, ad 3. Aquinas applies total restoration to constituents of the human body. Where a proposed relic is not so restored, that premise precludes its identification as such a constituent. He reports a different origin involving an image. The deduction concerns compatibility and does not certify this attribution. -/
theorem the_integrity_claim_does_not_authenticate_the_reported_provenance_of_a_relic
    {M : Type}
    (token : M)
    (belongs restored : M → Prop)
    (completion : ∀ m, belongs m → restored m)
    (separate : ¬ restored token) :
    ¬ belongs token := fun h => separate (Aquinas.Tertia.bodily_integrity_requires_the_members_belonging_to_true_human_nature M token belongs restored h completion)

/-- III.54.3, s. c.. Luke 24:39 explicitly names flesh and bones in the risen body. Treating them as distinct constituents supplies the existential part of the evidence for bodily integrity. -/
theorem lukes_attributes_of_flesh_and_bones_supply_two_distinct_constituents_in_the_claim_of_integrity
    {M : Type}
    (flesh bones : M)
    (present : M → Prop)
    (luke : present flesh ∧ present bones)
    (distinct : flesh ≠ bones) :
    ∃ a b, a ≠ b ∧ present a ∧ present b := ⟨flesh,bones,distinct,luke.1,luke.2⟩

/-- III.54.4, arg. 1. The objection reads the promise of incorruptibility as excluding marks of injury because it classifies every scar as a defect. That classification would entail their absence. -/
theorem scars_would_conflict_with_incorruption_if_they_always_amounted_to_a_current_defect
    {P : Type}
    (risen : P)
    (scarred defective : P → Prop)
    (glory : ¬ defective risen)
    (classification : ∀ p, scarred p → defective p) :
    ¬ scarred risen := fun h => glory (classification _ h)

/-- III.54.4, ad 1. Thomas assigns the marks the dignity of signs of virtue. The article’s distinction concerning a healed body supplies a witness whose marks persist while injury no longer does. This excludes the proposed necessary equivalence. -/
theorem a_healed_mark_can_bear_witness_to_virtue_without_a_present_injury
    {P : Type}
    (christ : P)
    (scars witness injured : P → Prop)
    (marks : scars christ)
    (sign : ∀ p, scars p → witness p)
    (healing : ¬ injured christ) :
    (witness christ ∧ ¬ injured christ) ∧ ¬ (∀ p, scars p → injured p) := ⟨Aquinas.Tertia.the_presence_of_scars_can_ground_testimony_without_present_injury P christ scars witness injured marks sign healing,fun all => healing (all _ marks)⟩

/-- III.54.4, arg. 2. The objection treats bodily continuity as necessary to integrity and suggests that visible marks alone suffice for Thomas. The conclusion depends on extending the continuity test to glorified integrity. -/
theorem any_break_in_continuity_would_preclude_integrity_if_continuity_were_its_only_measure
    {P : Type}
    (risen : P)
    (discontinuity intact : P → Prop)
    (integrity : intact risen)
    (criterion : ∀ p, discontinuity p → ¬ intact p) :
    ¬ discontinuity risen := fun h => criterion _ h integrity

/-- III.54.4, ad 2. Aquinas follows Leo in holding that what Thomas saw sufficed for his faith and that touch was beneficial for later believers. In this account the two grounds have different beneficiaries. The Gospel supplies the invitation, and actual touch remains an interpretation. -/
theorem the_source_assigns_an_additional_testimonial_use_to_thomass_touch
    {P : Type}
    (thomas others : P)
    (benefitsSight benefitsTouch : P → Prop)
    (personal : benefitsSight thomas)
    (later : benefitsTouch others)
    (distinct : thomas ≠ others) :
    ∃ witness audience, witness ≠ audience ∧ benefitsSight witness ∧ benefitsTouch audience := ⟨thomas,others,distinct,personal,later⟩

/-- III.54.4, arg. 3. The objection cites Damascene on dispensation for the disciples’ assurance. If that end exhausted all reasons to keep the marks, then the end of that need would remove the reason for their persistence. -/
theorem ending_the_initial_confirmation_would_remove_the_scars_only_if_confirmation_were_their_sole_end
    {T : Type}
    (after : T)
    (neededForAssurance reasonForScars : T → Prop)
    (confirmed : ¬ neededForAssurance after)
    (exclusive : ∀ t, reasonForScars t → neededForAssurance t) :
    ¬ reasonForScars after := fun h => confirmed (exclusive _ h)

/-- III.54.4, ad 3. Thomas adds reasons beyond assurance of the disciples, including intercession, remembrance of mercy and judgment. A lasting sign can therefore retain an explanatory ground once the original occasion for conviction passes. -/
theorem a_lasting_end_can_ground_the_scars_after_a_temporary_purpose_has_been_fulfilled
    {T : Type}
    (later : T)
    (reassurance signOfMercy rationale : T → Prop)
    (past : ¬ reassurance later)
    (mercy : signOfMercy later)
    (enduring : ∀ t, signOfMercy t → rationale t) :
    (rationale later ∧ ¬ reassurance later) ∧ ¬ (∀ t, rationale t → reassurance t) := by
  have reason := enduring _ mercy
  exact ⟨⟨reason,past⟩,fun all => past (all _ reason)⟩

/-- III.54.4, s. c.. John 20:27 invites Thomas to inspect the hands and side. Given the reading that a sincere invitation to inspect these marks presupposes their presence at the time, the result is their availability for the witness. -/
theorem the_invitation_to_thomas_in_john_requires_identifiable_marks_at_the_appearance
    {T : Type}
    (appearance : T)
    (invited marksAvailable : T → Prop)
    (john : invited appearance)
    (sincere : ∀ t, invited t → marksAvailable t) :
    marksAvailable appearance := sincere _ john

end Aquinas.BodilyRealityGloryAndTheWitnessOfTheScars
