import Scholasticism.Aquinas.MoralLaw
import Scholasticism.Aquinas.OpeningTheKingdomAndReceivingBaptismWithoutInsincerity

namespace Aquinas.TheProfessionOfAbrahamAndTheInterpretationOfItsSign

/-- III.70.1, arg. 1. The first objection appeals to the likeness required in a figure. Its second premise denies all resemblance. The objection reaches beyond an evident difference of outward form only if its denial covers spiritual significance too. -/
theorem denying_every_relevant_resemblance_would_exclude_a_figural_relation_between_the_rites
    {R : Type}
    (old newRite : R)
    (figure resembles : R → R → Prop)
    (ruleOfFigures : ∀ x y, figure x y → resembles x y)
    (denial : ¬ resembles old newRite) :
    ¬ figure old newRite := fun h => denial (ruleOfFigures _ _ h)

/-- III.70.1, ad 1. Aquinas compares the bodily sign with the laying aside of the former manner of life. The two rites can accordingly differ externally while bearing a relevant resemblance in signification. -/
theorem the_figural_resemblance_can_concern_a_spiritual_effect_even_when_the_outward_forms_differ
    {R : Type}
    (old newRite : R)
    (outward bodilyFiguresSpiritual similarMeaning : R → R → Prop)
    (forms : ¬ outward old newRite)
    (relation : bodilyFiguresSpiritual old newRite)
    (typology : ∀ x y, bodilyFiguresSpiritual x y → similarMeaning x y) :
    similarMeaning old newRite ∧ ¬ (∀ x y, similarMeaning x y → outward x y) := ⟨typology _ _ relation,fun h => forms (h _ _ (typology _ _ relation))⟩

/-- III.70.1, arg. 2. The objection draws a conclusion from 1 Corinthians 10 naming the cloud and sea. A proposed figure omitted in that passage is excluded only by taking the list as exhaustive in the relevant respect. -/
theorem pauls_choice_of_the_sea_and_cloud_does_not_exclude_another_figure_unless_his_list_is_exhaustive
    {E : Type}
    (sign : E)
    (named figure : E → Prop)
    (omitted : ¬ named sign)
    (exhaustive : ∀ e, figure e → named e) :
    ¬ figure sign := fun h => omitted (exhaustive _ h)

/-- III.70.1, ad 2. Aquinas gives water and Spirit as two objects signified. The cloud and sea supply outward figures without constituting the institutional profession of faith he attributes to circumcision. It follows that having figural force does not entail bearing this office. -/
theorem the_cloud_and_sea_supply_a_figure_of_spirit_and_water_without_the_profession_characteristic_of_the_abrahamic_rite
    {E : Type}
    (cloud sea covenant : E)
    (figures professes : E → Prop)
    (signs : figures cloud ∧ figures sea)
    (absence : ¬ professes cloud)
    (institution : professes covenant) :
    (figures cloud ∧ figures sea ∧ professes covenant) ∧ ¬ (∀ x, figures x → professes x) := ⟨⟨signs.1,signs.2,institution⟩,fun h => absence (h _ signs.1)⟩

/-- III.70.1, arg. 3. The objection assumes the already acknowledged preparation by John would have no purpose in addition to circumcision. This requires identifying their contributions to the later rite. -/
theorem two_preparations_would_make_the_second_redundant_only_if_they_prepared_in_the_same_exhaustive_respect
    {R : Type}
    (circumcision john : R)
    (prepares redundant : R → Prop)
    (old : prepares circumcision)
    (precursor : prepares john)
    (exclusion : ∀ x y, prepares x → prepares y → x ≠ y → redundant y)
    (distinct : circumcision ≠ john) :
    redundant john := exclusion _ _ old precursor distinct

/-- III.70.1, ad 3. Aquinas assigns preparation in the practice of a baptismal act to John and a profession of the faith later confessed to circumcision. The distinction of instituted purposes from III.38.3 supplies an independent check on inferring identical effects from resemblance. -/
theorem preparation_by_profession_and_by_practice_supply_distinct_reasons_for_two_earlier_rites
    {R : Type}
    (old john : R)
    (remedial solelyPreparatory : R → Prop)
    (resembles : R → R → Prop)
    (law : remedial old)
    (precursor : solelyPreparatory john)
    (purpose : ∀ r, solelyPreparatory r → ¬ remedial r)
    (likeness : resembles john old) :
    (remedial old ∧ ¬ remedial john) ∧ ¬ (∀ r s, resembles r s → remedial s → remedial r) := Aquinas.PreparationRemissionAndTheDurationOfJohnsMinistry.distinguishing_the_instituted_ends_of_circumcision_and_johns_rite_blocks_an_inference_from_resemblance_to_a_common_effect old john remedial solelyPreparatory resembles law precursor purpose likeness

/-- III.70.1, s. c.. Colossians 2:11–12 connects a circumcision not made by hand with burial in baptism. Aquinas connects that interpretation to the faith of the fathers and the later profession. The rites can have a common object although their temporal relations to it differ. -/
theorem colossians_associates_the_earlier_sign_and_burial_in_baptism_with_a_common_christological_object
    {E : Type}
    (old later christ : E)
    (anticipates confesses : E → E → Prop)
    (prophetic : anticipates old christ)
    (profession : confesses later christ) :
    ∃ x, anticipates old x ∧ confesses later x := Aquinas.Tertia.a_prospective_sign_of_faith_and_a_later_sacrament_can_have_one_object E old later christ anticipates confesses prophetic profession

/-- III.70.2, arg. 1. The objector dates a particular sign from the universal need for the faith professed. This would follow if the need always implied the need for that determinate sign. -/
theorem a_permanent_need_for_faith_does_not_date_the_institution_of_one_determinate_public_sign_without_an_additional_premise
    {T : Type}
    (earlier : T)
    (faithRequired riteRequired : T → Prop)
    (need : faithRequired earlier)
    (transfer : ∀ t, faithRequired t → riteRequired t) :
    riteRequired earlier := transfer _ need

/-- III.70.2, ad 1. The reply allows expressions of faith chosen by earlier households and presents standardization in the time of Abraham as fitting a changed historical condition. The Master’s model of remission before the later ordinance supplies a witness against an unrestricted requirement of that rite. -/
theorem the_earlier_faith_can_be_professed_without_the_later_fixed_sign_on_aquinass_account_of_the_ages
    {P : Type}
    (earlier : P)
    (hasRemedy circumcised instituted : P → Prop)
    (faith : hasRemedy earlier)
    (history : ¬ instituted earlier)
    (laterInstitution : ∀ p, circumcised p → instituted p) :
    ∃ p, hasRemedy p ∧ ¬ circumcised p := Lombard.a_remedy_before_circumcision_exceeds_the_later_rite earlier hasRemedy circumcised instituted faith history laterInstitution

/-- III.70.2, arg. 2. The objection moves from Galatians 5 on the later obligation to observance to an origin in the Mosaic law. The argument would hold only if no earlier covenantal use of the sign were possible. -/
theorem the_obligation_to_observe_the_law_in_galatians_fixes_the_date_of_the_sign_only_if_its_earlier_uses_are_excluded
    {T : Type}
    (abraham : T)
    (lawDelivered signInstituted : T → Prop)
    (beforeMoses : ¬ lawDelivered abraham)
    (inseparable : ∀ t, signInstituted t → lawDelivered t) :
    ¬ signInstituted abraham := fun h => beforeMoses (inseparable _ h)

/-- III.70.2, ad 2. Aquinas explicitly recalls I–II.90 on the public good and Augustine on visible bonds of religious association. The civic premise supplies a community to which the law is addressed; the Augustinian argument then supplies the antecedent bond in that community. Paternal admonition before the law remains possible. -/
theorem the_common_end_of_public_law_and_augustines_visible_bonds_explain_a_sign_gathering_the_people_before_mosaic_legislation
    {L T : Type}
    (law : L)
    (stage : T)
    (precept sharedEnd publicGood : L → Prop)
    (promulgated gathered alreadyJoinedBySign : T → Prop)
    (ruleGiven : precept law)
    (relation : ∀ l, precept l → sharedEnd l)
    (endGood : ∀ l, sharedEnd l → publicGood l)
    (lawGiven : promulgated stage)
    (civilOrder : publicGood law → (∀ t, promulgated t → gathered t))
    (augustine : ∀ t, gathered t → alreadyJoinedBySign t) :
    publicGood law ∧ alreadyJoinedBySign stage := by
  have good := Aquinas.MoralLaw.particular_laws_receive_their_character_from_the_common_good precept sharedEnd publicGood law ruleGiven relation endGood
  have bond := Aquinas.TheNeedForSacramentalSignsInDifferentHumanStates.augustines_account_of_visible_signs_in_a_religious_community_yields_a_condition_on_membership gathered alreadyJoinedBySign promulgated (civilOrder good) augustine
  exact ⟨good,bond stage lawGiven⟩

/-- III.70.2, arg. 3. The objector appeals to Matthew 28. The later commission extends to all peoples. An equal range for the earlier sign requires the additional claim that every addressee of the fulfillment was an addressee of the figure. -/
theorem a_universal_mission_implies_a_universal_range_for_its_figure_only_on_a_scope_preservation_premise
    {P : Type}
    (newMission oldSign : P → Prop)
    (universal : ∀ p, newMission p)
    (sameRange : ∀ p, newMission p → oldSign p) :
    ∀ p, oldSign p := fun p => sameRange _ (universal p)

/-- III.70.2, ad 3. Aquinas connects the earlier sign to the particular people from whom Christ is to be born and the later commission to the universal salvific will in 1 Timothy 2. A people outside the former range and inside the latter witnesses the change. -/
theorem a_figure_assigned_to_the_people_of_the_promised_line_can_signify_a_fulfillment_offered_to_other_peoples
    {P : Type}
    (another : P)
    (ancestral assignedOld offeredNew : P → Prop)
    (outside : ¬ ancestral another)
    (scopeRule : ∀ p, assignedOld p → ancestral p)
    (universal : ∀ p, offeredNew p) :
    offeredNew another ∧ ¬ assignedOld another := ⟨universal _,fun h => outside (scopeRule _ h)⟩

/-- III.70.2, arg. 4. The objector cites the proclamation concerning male and female. Applying its universal range directly to the sign presupposes an equality of extent between outward figure and spiritual fulfillment. -/
theorem the_inclusion_of_both_sexes_in_christ_requires_identical_recipients_of_the_figure_only_if_the_figure_matches_the_fulfillment_in_every_respect
    {P : Type}
    (woman : P)
    (sharesSpiritual assignedFigure : P → Prop)
    (included : sharesSpiritual woman)
    (equalRanges : ∀ p, sharesSpiritual p → assignedFigure p) :
    assignedFigure woman := equalRanges _ included

/-- III.70.2, ad 4. Aquinas identifies the sign of Abraham’s faith with the promised descent of Christ and calls Christ a universal cause. In the Master’s comparison a woman’s own faith and the faith of parents for an earlier child provide two determinate examples outside personal circumcision. Aquinas’s further claim about paternal transmission belongs to his historical embryology. -/
theorem women_and_children_outside_the_earlier_personal_rite_show_that_its_range_does_not_exhaust_participation_in_the_remedy
    {P : Type}
    (child woman : P)
    (instituted circumcised ownFaith parentalFaith remedy : P → Prop)
    (early : ¬ instituted child ∧ parentalFaith child)
    (adult : ownFaith woman ∧ ¬ circumcised woman)
    (ancient : ∀ p, parentalFaith p → remedy p)
    (adultFaith : ∀ p, ownFaith p → remedy p)
    (ruleGiven : ∀ p, circumcised p → instituted p) :
    (parentalFaith child ∧ remedy child ∧ ¬ circumcised child) ∧ (ownFaith woman ∧ remedy woman ∧ ¬ circumcised woman) ∧ (∃ p, remedy p ∧ ¬ circumcised p) := Lombard.the_earlier_child_and_the_adult_woman_distinguish_parental_faith_and_ones_own_faith_from_personal_circumcision child woman instituted circumcised ownFaith parentalFaith remedy early adult ancient adultFaith ruleGiven

/-- III.70.2, s. c.. Genesis 17 identifies the institution. The determination also points to Abraham’s fidelity and the blessing promised to his descendants. Together with the stated rule of fittingness they ground the assignment of the sign to Abraham. -/
theorem the_revealed_institution_and_the_identification_of_abraham_as_recipient_supply_distinct_premises_of_fittingness
    {P : Type}
    (abraham : P)
    (faith promise fitting : P → Prop)
    (modelFaith : faith abraham)
    (seed : promise abraham)
    (congruity : ∀ p, faith p → promise p → fitting p) :
    fitting abraham := Aquinas.Tertia.a_sign_of_faith_can_be_assigned_to_the_patron_of_the_promised_line P abraham faith promise fitting modelFaith seed congruity

/-- III.70.3, arg. 1. The objection treats the seat in which the activities of cognition are most manifest as decisive for the choice of a sign. Its conclusion requires setting the object promised and the condition to be remedied aside. -/
theorem the_objectors_placement_deduction_presupposes_that_a_sign_must_indicate_the_faculty_by_which_faith_is_exercised
    {S : Type}
    (mental generative : S)
    (fitting : S → Prop)
    (different : generative ≠ mental)
    (onlyFaculty : ∀ s, fitting s → s = mental) :
    ¬ fitting generative := fun h => different (onlyFaculty _ h)

/-- III.70.3, ad 1. Aquinas links the sign to Abraham’s belief in the promised descendant and to the fault it signifies a remedy for. He gives a third reason from concupiscence. The model distinguishes the first two grounds of interpretation without relying on a theory that the location must represent a cognitive power. -/
theorem the_promised_lineage_and_the_inherited_condition_give_two_grounds_for_the_meaning_of_the_covenantal_sign
    {S : Type}
    (sign : S)
    (recallsPromise representsInheritance aptForFaith aptForRemedy : S → Prop)
    (dataGiven : recallsPromise sign ∧ representsInheritance sign)
    (faith : ∀ s, recallsPromise s → aptForFaith s)
    (remedy : ∀ s, representsInheritance s → aptForRemedy s) :
    aptForFaith sign ∧ aptForRemedy sign := ⟨faith _ dataGiven.1,remedy _ dataGiven.2⟩

/-- III.70.3, arg. 2. The objection compares ordinary material usage with an attributed specification of the earlier sign. This formal reading concerns the claim of necessity and its relation to a convention. -/
theorem common_usage_decides_a_ritual_requirement_only_if_the_most_common_feature_is_required
    {F : Type}
    (cited ordinary : F)
    (required : F → Prop)
    (difference : cited ≠ ordinary)
    (convention : ∀ f, required f → f = ordinary) :
    ¬ required cited := fun h => difference (convention _ h)

/-- III.70.3, ad 2. Aquinas distinguishes a characteristic of the events in Exodus 4 and Joshua 5 from a binding specification in Genesis 17. A typological connection with Christ in 1 Corinthians 10 supplies a reason for retaining the narrative examples even when their feature is not required. The proof concerns textual force. -/
theorem a_feature_attested_in_scriptural_examples_cannot_be_inferred_to_be_a_universal_precept
    {F : Type}
    (feature : F)
    (attested typological commanded : F → Prop)
    (narratives : attested feature ∧ typological feature)
    (institution : ¬ commanded feature) :
    (attested feature ∧ typological feature) ∧ ¬ (∀ f, attested f → commanded f) := ⟨narratives,fun h => institution (h _ narratives.1)⟩

/-- III.70.3, arg. 3. The objection argues from baptism’s treatment of the original condition to the timing of circumcision. The alleged inference depends on common purpose fixing the entire calendrical rule. The reply distinguishes duty on a day from validity afterward. -/
theorem the_same_remedial_purpose_would_transfer_a_later_calendrical_rule_only_if_purpose_fixed_timing
    {R : Type}
    (old baptism : R)
    (commonPurpose : R → R → Prop)
    (fixedDay : R → Prop)
    (remedy : commonPurpose old baptism)
    (variation : ¬ fixedDay baptism)
    (timingRule : ∀ x y, commonPurpose x y → fixedDay x → fixedDay y) :
    ¬ fixedDay old := fun h => variation (timingRule _ _ remedy h)

/-- III.70.3, ad 3. Aquinas separates the command concerning the day from sacramental necessity. A recognized later fulfillment witnesses the distinction. He additionally prefers Hugh’s reading against the conjecture of early administration in an emergency. The proof concerns the historic legal and textual distinction. -/
theorem the_eighth_day_can_be_obligatory_under_the_precept_without_its_observance_being_necessary_to_later_validity
    {E : Type}
    (delayed : E)
    (timely valid missed : E → Prop)
    (late : missed delayed ∧ valid delayed)
    (timing : ∀ e, missed e → ¬ timely e) :
    (valid delayed ∧ ¬ timely delayed) ∧ ¬ (∀ e, valid e → timely e) := ⟨⟨late.2,timing _ late.1⟩,fun h => timing _ late.1 (h _ late.2)⟩

/-- III.70.3, s. c.. The counterauthority invokes the gloss on Romans 4:11. The determination identifies the sign as an institution of divine wisdom and takes the fitness of signs chosen by wisdom as a further principle. The individual replies test the scope of the description. -/
theorem the_gloss_describes_an_established_rite_while_its_fittingness_depends_upon_institution_by_wisdom
    {E : Type}
    (rite : E)
    (instituted chosen fitting : E → Prop)
    (revelation : instituted rite)
    (signOffice : chosen rite)
    (principle : ∀ r, instituted r → chosen r → fitting r) :
    fitting rite := Aquinas.Tertia.the_general_argument_for_the_rites_fittingness_depends_on_divine_institution E rite instituted chosen fitting revelation signOffice principle

/-- III.70.3, ad 3. The interpretation of the eighth day turns on the distinction between a present spiritual healing and a future common resurrection. Lombard IV.1 c.9 gives both objects of the same sign. Aquinas also refers to the historical precept and its symbolism in his third reply. -/
theorem the_same_abrahamic_sign_can_refer_to_the_current_removal_of_guilt_and_future_restoration_from_bodily_penalties
    {S R : Type}
    (rite : S)
    (present future : R)
    (signifies : S → R → Prop)
    (nowGiven : R → Prop)
    (spiritual : signifies rite present)
    (bodily : signifies rite future)
    (today : nowGiven present)
    (awaits : ¬ nowGiven future) :
    ∃ x y, x ≠ y ∧ signifies rite x ∧ signifies rite y := Lombard.one_circumcision_can_figure_present_spiritual_and_future_bodily_healing rite present future signifies nowGiven spiritual bodily today awaits

end Aquinas.TheProfessionOfAbrahamAndTheInterpretationOfItsSign
