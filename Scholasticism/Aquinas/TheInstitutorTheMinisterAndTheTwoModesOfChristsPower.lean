import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments
import Scholasticism.Aquinas.BaptismalCausality
import Scholasticism.Aquinas.TheSubjectPersistenceAndExtentOfCharacter

namespace Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower

/-- III.64.1, arg. 1. Dionysius assigns cleansing and illumination to ministers. If using those names of a minister meant that the minister infused grace as principal, the apparently common assignment of the effect would follow. -/
theorem the_objection_identifies_the_dionysian_office_of_cleansing_with_causing_the_interior_effect
    {P : Type}
    (minister : P)
    (calledPurifying infuses : P → Prop)
    (hierarchy : calledPurifying minister)
    (univocal : ∀ x, calledPurifying x → infuses x) :
    infuses minister := univocal _ hierarchy

/-- III.64.1, ad 1. Aquinas interprets the deacon’s cleansing by removal or instruction that prepares a recipient, and the priest’s illumination by delivery of the sacraments of grace. These different ministerial acts can be assigned without making infusion of grace a human act. -/
theorem preparation_for_reception_and_administration_of_a_sign_assign_real_acts_to_a_deacon_and_priest
    {P : Type}
    (deacon priest : P)
    (prepares administers purifies illuminates : P → Prop)
    (teaching : prepares deacon)
    (service : administers priest)
    (first : ∀ p, prepares p → purifies p)
    (second : ∀ p, administers p → illuminates p) :
    purifies deacon ∧ illuminates priest := ⟨first _ teaching,second _ service⟩

/-- III.64.1, arg. 2. The objection uses John 9:31 on a righteous petitioner. It can infer differing sacramental effects from different personal merits only if sacramental efficacy is measured by that petitioner’s merit. -/
theorem a_difference_in_the_acceptability_of_two_personal_prayers_would_affect_the_rite_if_it_wholly_measured_its_effect
    {R M E : Type}
    (first second : R)
    (merit : R → M)
    (effect : R → E)
    (unequal : merit first ≠ merit second)
    (measure : ∀ x y, effect x = effect y → merit x = merit y) :
    effect first ≠ effect second := fun same => unequal (measure _ _ same)

/-- III.64.1, ad 2. Lombard IV.13 c.1 applies a common sanctifying principle to different ministers. Aquinas here also distinguishes the Church’s prayer and a personal prayer for an additional favor from the instituted effect derived from the Passion. The common-source deduction applies to the sacramental effect under comparison. -/
theorem equal_sacramental_effects_can_accompany_unequal_merit_of_the_ministers_whose_prayers_are_offered
    {A P Q M : Type}
    (a b : A)
    (spirit : P)
    (source minister : A → P)
    (merit : P → M)
    (sanctity : A → Q)
    (sacredPower : P → Q)
    (first : source a = spirit)
    (second : source b = spirit)
    (shared : ∀ x, sanctity x = sacredPower (source x))
    (unequal : merit (minister a) ≠ merit (minister b)) :
    sanctity a = sanctity b ∧ ¬ (∀ x y, sanctity x = sanctity y → merit (minister x) = merit (minister y)) := Lombard.unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit a b spirit source minister merit sanctity sacredPower first second shared unequal

/-- III.64.1, arg. 3. Augustine ascribes an inward effect to the washing. The objection ranks the human minister above the inanimate sign and assumes that causal capacity can be inferred from this order of dignity. -/
theorem greater_dignity_would_transfer_a_role_in_the_effect_if_that_role_were_monotone_in_dignity
    {E : Type}
    (water minister : E)
    (ranksAbove : E → E → Prop)
    (contributes : E → Prop)
    (washing : contributes water)
    (rank : ranksAbove minister water)
    (ruleOfRank : ∀ x y, ranksAbove x y → contributes y → contributes x) :
    contributes minister := ruleOfRank _ _ rank washing

/-- III.64.1, ad 3. The reply grants a true instrumental operation to both a created thing and a person as minister. The earlier division of principal and instruments supplies a formal distinction between having one principal and having only one instrument. -/
theorem the_personal_minister_and_the_inanimate_sign_can_share_one_principal_without_becoming_one_instrument
    {I P : Type}
    (minister rite : I)
    (god : P)
    (actsThrough : P → I → Prop)
    (instrumentOf : I → P → Prop)
    (personal : actsThrough god minister)
    (material : actsThrough god rite)
    (agency : ∀ a i, actsThrough a i → instrumentOf i a)
    (different : minister ≠ rite) :
    (instrumentOf minister god ∧ instrumentOf rite god) ∧ ¬ (∀ i j, instrumentOf i god → instrumentOf j god → i = j) := Aquinas.FromTheIncarnateWordToTheSacramentalRite.different_ministerial_instruments_can_depend_on_one_principal_authority minister rite god actsThrough instrumentOf personal material agency different

/-- III.64.1, s. c.. Romans 8 names God as the justifier. The determination expressly invokes the earlier account of grace. Its formal result in I–II.112.1 excludes a created principal by comparing an agent’s own power with the participation conferred. -/
theorem pauls_identification_of_the_justifier_excludes_a_created_principal_under_the_premise_that_grace_exceeds_created_power
    {P : Type}
    (god minister : P)
    (created sufficient principal : P → Prop)
    (division : ∀ a, a = god ∨ created a)
    (ownPower : ∀ a, principal a → sufficient a)
    (exceeds : ∀ a, created a → ¬ sufficient a)
    (creature : minister ≠ god) :
    ¬ principal minister := fun h => creature (Aquinas.principal_cause_of_grace_is_god division ownPower exceeds minister h)

/-- III.64.2, arg. 1. The objection invokes chrism in confirmation, oil in ordination and other words or observances. It relies on the principle that every divinely instituted essential must have been set down expressly in Scripture. -/
theorem identifying_divine_institution_with_explicit_scriptural_mention_would_exclude_an_unrecorded_practice
    {R : Type}
    (practice : R)
    (explicitInScripture instituted : R → Prop)
    (silence : ¬ explicitInScripture practice)
    (completeness : ∀ r, instituted r → explicitInScripture r) :
    ¬ instituted practice := fun h => silence (completeness _ h)

/-- III.64.2, ad 1. Aquinas recognizes nonessential observances established by human authority to arouse reverence. He also permits essentials transmitted from Christ by apostolic practice. An unwritten essential would block the proposed inference from silence alone. This argument does not identify every unwritten practice as essential. -/
theorem oral_apostolic_transmission_and_later_solemnities_answer_distinct_parts_of_the_scriptural_objection
    {R : Type}
    (essentialRite solemnity : R)
    (essential traditional expresslyWritten : R → Prop)
    (apostolic : essential essentialRite ∧ traditional essentialRite)
    (unwritten : ¬ expresslyWritten essentialRite)
    (human : ¬ essential solemnity) :
    (traditional essentialRite ∧ essentialRite ≠ solemnity) ∧ ¬ (∀ r, essential r → expresslyWritten r) := ⟨⟨apostolic.2,fun same => human (same ▸ apostolic.1)⟩,fun all => unwritten (all _ apostolic.1)⟩

/-- III.64.2, arg. 2. The objection combines natural signs, God’s approval of his creatures and Augustine’s contrast concerning how spirits can be drawn by signs. Its conclusion needs an identification of approval as a creature with appointment to a particular sacramental use. -/
theorem the_general_goodness_of_created_signs_would_obviate_institution_only_if_approval_fixed_the_same_use_for_all
    {E : Type}
    (first second : E)
    (approved appointed : E → Prop)
    (good : approved first ∧ approved second)
    (firstChoice : appointed first)
    (equality : ∀ x y, approved x → approved y → (appointed x ↔ appointed y)) :
    appointed second := (equality _ _ good.1 good.2).mp firstChoice

/-- III.64.2, ad 2. The same sensible mat­ter can suggest multiple spiritual likenesses. Hugh of Saint Victor assigns a determinate sacramental signification to institution. Two eligible options and one actual choice suffice to distinguish aptitude from the present ordinance. -/
theorem an_aptitude_to_signify_is_compatible_with_a_particular_divine_choice_among_suitable_materials
    {E : Type}
    (chosen other : E)
    (suitable appointed : E → Prop)
    (aptitude : suitable chosen ∧ suitable other)
    (ordinance : appointed chosen ∧ ¬ appointed other) :
    appointed chosen ∧ ¬ (∀ e, suitable e → appointed e) := ⟨ordinance.1,fun all => ordinance.2 (all _ aptitude.2)⟩

/-- III.64.2, arg. 3. Paul speaks in 2 Corinthians 2 of forgiveness in the person of Christ. The objection moves from a particular delegated act to the competence to institute a sacrament. It needs a premise extending the grant. -/
theorem acting_in_christs_person_would_imply_instituting_a_new_rite_only_if_the_delegation_extended_to_that_act
    {P : Type}
    (apostle : P)
    (forgivesAsDeputy mayInstitute : P → Prop)
    (paul : forgivesAsDeputy apostle)
    (transfer : ∀ p, forgivesAsDeputy p → mayInstitute p) :
    mayInstitute apostle := transfer _ paul

/-- III.64.2, ad 3. Aquinas distinguishes administration of the Church from constituting another faith, church or sacramental order. The charge to govern under the founding faith and sacraments consequently gives a model of office without the legislative power alleged. -/
theorem governance_of_a_founded_church_does_not_itself_entail_authority_to_replace_one_of_its_foundations
    {P : Type}
    (apostle : P)
    (governs mayReplaceFaith mayInstituteRite : P → Prop)
    (office : governs apostle)
    (givenFaith : ¬ mayReplaceFaith apostle)
    (analogy : ∀ p, mayInstituteRite p → mayReplaceFaith p) :
    governs apostle ∧ ¬ mayInstituteRite apostle := ⟨office,fun h => givenFaith (analogy _ h)⟩

/-- III.64.2, s. c.. The counterargument compares the power by which a rite operates to the force given a law by its legislator. Once the power is assigned to God, an alleged institutor distinct from God fails the corresponding criterion. -/
theorem the_author_of_the_power_provides_the_criterion_for_institution_of_an_efficacious_sign
    {E : Type}
    (god alleged : E)
    (institutes givesPower : E → Prop)
    (distinct : alleged ≠ god)
    (criterion : ∀ x, institutes x → givesPower x)
    (source : ∀ x, givesPower x → x = god) :
    ¬ institutes alleged := fun claim => distinct (Aquinas.Tertia.the_institutor_of_an_efficacious_sign_must_supply_its_instrumental_power E god alleged institutes givesPower claim criterion source)

/-- III.64.3, arg. 1. John 1 presents the descent and abiding of the Spirit as an identifying sign. From human reception of the visible descent and the rule identifying the one who baptizes in the Spirit, an existential conclusion about one and the same person follows. -/
theorem johns_visible_descent_identifies_one_person_as_the_giver_of_the_spirit_without_deciding_by_which_nature_he_gives
    {P : Type}
    (christ : P)
    (receivesVisibleSpirit baptizesInSpirit : P → Prop)
    (descent : receivesVisibleSpirit christ)
    (sign : ∀ p, receivesVisibleSpirit p → baptizesInSpirit p) :
    ∃ p, receivesVisibleSpirit p ∧ baptizesInSpirit p := ⟨christ,descent,sign _ descent⟩

/-- III.64.3, arg. 2. Matthew 9:6 attributes forgiveness on earth to the Son of Man. Remission is an inward effect. This secures an effect attributed to the person named under that title. Its causal mode still requires the determination. -/
theorem the_son_of_mans_forgiveness_falls_within_the_class_of_interior_sacramental_effects
    {P E : Type}
    (christ : P)
    (remission : E)
    (accomplishes : P → E → Prop)
    (inward : E → Prop)
    (matthew : accomplishes christ remission)
    (effect : inward remission) :
    ∃ e, inward e ∧ accomplishes christ e := ⟨remission,effect,matthew⟩

/-- III.64.3, arg. 3. The objection combines Christ’s institution with the preceding account of the principal origin of sacramental power. The inference settles the personal subject of the action. A further qualification would be needed to settle its mode according to nature. -/
theorem identifying_the_institutor_as_principal_locates_authority_in_the_one_person_who_institutes
    {P : Type}
    (christ : P)
    (institutes principalSubject : P → Prop)
    (history : institutes christ)
    (authority : ∀ p, institutes p → principalSubject p) :
    principalSubject christ := authority _ history

/-- III.64.3, arg. 4. The objector takes Luke 7:48 as an instance of remission outside ordinary sacramental administration. Aquinas calls the woman Magdalene. The Gospel passage describes the woman without naming her. The argument requires her remission and the absence of the exterior rite. -/
theorem the_remission_in_luke_seven_exhibits_a_sacramental_effect_given_without_the_exterior_rite
    {P : Type}
    (woman : P)
    (remitted receivedRite : P → Prop)
    (luke : remitted woman)
    (exceptional : ¬ receivedRite woman) :
    ¬ (∀ p, remitted p → receivedRite p) := fun universal => exceptional (universal _ luke)

/-- III.64.3, arg. 5. In 1 Corinthians 1:13 Paul asks whether he was crucified for his hearers or whether they were baptized in his name. These negative premises block assigning him the two Christological conditions just invoked, although he can administer the rite. -/
theorem pauls_questions_rule_out_the_apostles_name_and_cross_as_sources_of_the_baptism_he_ministers
    {P : Type}
    (paul : P)
    (administers crucifiedFor inWhoseName : P → Prop)
    (administration : administers paul)
    (testimony : ¬ crucifiedFor paul ∧ ¬ inWhoseName paul) :
    administers paul ∧ ¬ (crucifiedFor paul ∨ inWhoseName paul) := ⟨administration,fun h => h.elim testimony.1 testimony.2⟩

/-- III.64.3, s. c.. The Latin attributes the saying about hidden divine action to Augustine. Its wording agrees with Isidore, Etymologies VI.19.40, and occurs in a passage under Gregory’s name in Lombard IV.13 c.1. The counterauthority identifies the divine source. It excludes assigning divine principal power to human nature as such. -/
theorem the_divine_power_named_in_the_counterauthority_specifies_principal_agency_while_leaving_the_human_instrumental_attribution_open
    {N : Type}
    (human : N)
    (divineNature hasDivinePower : N → Prop)
    (distinction : ¬ divineNature human)
    (intrinsic : ∀ n, hasDivinePower n → divineNature n) :
    ¬ hasDivinePower human := fun h => distinction (intrinsic _ h)

/-- III.64.3, ad 1. The Latin gives one collective reply to all five objections and the argument on the other side. Principal authority is according to divinity. Human merit and joined instrumental operation concern the same Christ under a different respect. The joint predication makes the reconciliation explicit. -/
theorem the_single_reply_accepts_both_lines_of_argument_by_qualifying_the_modes_of_action
    {P N : Type}
    (christ : P)
    (humanity divinity : N)
    (principallyActs instrumentallyActs : P → N → Prop)
    (godhead : principallyActs christ divinity)
    (incarnate : instrumentallyActs christ humanity) :
    ∃ p, principallyActs p divinity ∧ instrumentallyActs p humanity := Aquinas.Tertia.the_same_person_has_principal_authority_and_instrumental_efficacy_in_different_respects P N christ humanity divinity principallyActs instrumentallyActs godhead incarnate

end Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower
