import Scholasticism.Lombard.ConsentErrorAndNuptialGoodsArguments
import Scholasticism.Aquinas.TheLanguageOfBirthAndTheSignOfTwoNatures

namespace Aquinas.JeromeOnBeforeUntilFirstbornAndBrethren

/-- III.28.3, arg. 1. Helvidius’s objection treats the expectation implicit in Matthew 1:18 as a guarantee. If every anticipated event were eventually realized, the expression would support that inference. -/
theorem the_inference_from_before_they_came_together_presupposes_fulfillment_of_the_anticipated_event
    {E : Type}
    (anticipated realized : E → Prop)
    (union : E)
    (narrative : anticipated union)
    (presupposition : ∀ e, anticipated e → realized e) :
    realized union := presupposition _ narrative

/-- III.28.3, ad 1. Jerome’s speaker set out before lunch in the harbor. Sailing interrupted the plan. A planned meal remains an intelligible term of comparison even where the event never occurs. -/
theorem jeromes_departure_from_port_defeats_the_claim_that_every_event_anticipated_by_before_must_occur
    {E : Type}
    (anticipated prevented realized : E → Prop)
    (meal : E)
    (intention : anticipated meal)
    (sailing : prevented meal)
    (obstacle : ∀ e, prevented e → ¬ realized e) :
    (anticipated meal ∧ ¬ realized meal) ∧ ¬ (∀ e, anticipated e → realized e) := by
  have absent := obstacle _ sailing
  exact ⟨⟨intention,absent⟩,fun all => absent (all _ intention)⟩

/-- III.28.3, arg. 2. Matthew calls Mary Joseph’s wife. The objector invokes the completion of marriage in bodily union as though it were a condition that every existing marriage must realize. The proof exhibits that added assumption. -/
theorem the_title_spouse_establishes_subsequent_union_only_if_every_valid_marriage_is_consummated
    {U : Type}
    (isSpouse married consummated : U → Prop)
    (household : U)
    (name : isSpouse household)
    (relation : ∀ u, isSpouse u → married u)
    (requirement : ∀ u, married u → consummated u) :
    consummated household := requirement _ (relation _ name)

/-- III.28.3, ad 2. Augustine takes the spousal title from the initial pledge. Aquinas cites Ambrose for the celebration as testimony to marriage. Lombard IV.30 c.2 distinguishes the full bodily figure from the holy marriage itself. Applied to a pledge establishing marriage, this separates the spousal title from a claim about consummation. -/
theorem the_marriage_attested_by_initial_troth_can_be_holy_and_valid_before_any_claim_about_full_bodily_signification
    {U : Type}
    (marian : U)
    (pledged married charity bodily fullFigure holy : U → Prop)
    (troth : pledged marian)
    (formation : ∀ u, pledged u → married u)
    (spiritual : charity marian)
    (virginity : ¬ bodily marian)
    (significance : ∀ u, fullFigure u → bodily u)
    (holiness : holy marian) :
    (married marian ∧ holy marian ∧ ¬ fullFigure marian) ∧ ¬ (∀ u, pledged u → bodily u) := by
  have marriage := formation _ troth
  have earlier := Lombard.ambroses_bodily_perfection_of_marriage_can_be_read_as_perfection_of_its_signification marian married charity bodily fullFigure holy marriage spiritual virginity significance holiness
  exact ⟨earlier.1,fun all => virginity (all _ troth)⟩

/-- III.28.3, arg. 3. The objection construes Matthew 1:25 as fixing both a period without relations and their occurrence afterward. Its step requires a rule of reversal in addition to the report about the earlier interval. -/
theorem a_boundary_in_the_report_implies_a_later_reversal_only_with_an_extra_rule_about_until
    {E : Type}
    (absenceUpTo changesAfter : E → Prop)
    (birth : E)
    (report : absenceUpTo birth)
    (reversal : ∀ e, absenceUpTo e → changesAfter e) :
    changesAfter birth := reversal _ report

/-- III.28.3, ad 3. Jerome invokes the Psalm about looking toward God until he shows mercy. The Psalm need not imply that the gaze turns away after mercy. The counterexample defeats a general inference from an interval to reversal and leaves each particular passage to interpretation. -/
theorem the_psalms_look_toward_god_after_mercy_refutes_a_universal_reversal_at_until
    {E : Type}
    (heldUpTo continuesAfter reversesAfter : E → Prop)
    (mercy : E)
    (psalm : heldUpTo mercy ∧ continuesAfter mercy)
    (incompatible : ∀ e, continuesAfter e → ¬ reversesAfter e) :
    (heldUpTo mercy ∧ ¬ reversesAfter mercy) ∧ ¬ (∀ e, heldUpTo e → reversesAfter e) := by
  have noTurn := incompatible _ psalm.2
  exact ⟨⟨psalm.1,noTurn⟩,fun all => noTurn (all _ psalm.1)⟩

/-- III.28.3, arg. 4. Romans 8 explicitly speaks of many brethren. The objection makes the accompanying circumstance a necessary condition for the Gospel designation. A case satisfying both expressions yields only an existential example. -/
theorem the_many_brethren_in_romans_supply_a_case_of_firstborn_with_brethren_but_no_universal_definition
    {P : Type}
    (firstborn brethren : P → Prop)
    (christ : P)
    (romans : firstborn christ ∧ brethren christ) :
    ∃ p, firstborn p ∧ brethren p := ⟨christ,romans⟩

/-- III.28.3, ad 4. Aquinas appeals to the time for redemption under the law. In a family with only its first child when redemption has fallen due, making a second birth a requirement would contradict the existing obligation. The inference concerns the meaning of the firstborn title at the time of the duty. -/
theorem the_redemption_already_due_for_the_firstborn_cannot_await_the_arrival_of_a_second_child
    {T : Type}
    (redeemable firstborn secondBorn : T → Prop)
    (atMonth : T)
    (law : redeemable atMonth)
    (application : ∀ t, redeemable t → firstborn t)
    (family : ¬ secondBorn atMonth) :
    (firstborn atMonth ∧ ¬ secondBorn atMonth) ∧ ¬ (∀ t, firstborn t → secondBorn t) := by
  have first := application _ law
  exact ⟨⟨first,family⟩,fun require => family (require _ first)⟩

/-- III.28.3, arg. 5. John 2 describes the brethren of Jesus. To infer a second child of Mary, the objection must make every such designation strict siblinghood through the same mother. -/
theorem johns_report_of_brethren_requires_a_narrow_rule_of_kinship_to_yield_another_son_of_mary
    {P : Type}
    (calledBrother sameMother : P → Prop)
    (kinsman : P)
    (john : calledBrother kinsman)
    (restricted : ∀ p, calledBrother p → sameMother p) :
    ∃ p, calledBrother p ∧ sameMother p := ⟨_,john,restricted _ john⟩

/-- III.28.3, ad 5. Jerome distinguishes brotherhood by nature, people, kinship, and affection. Aquinas construes these named brethren by kinship and adopts the cousin explanation. One cousin called brother without a common mother excludes the narrow lexical rule, independently of the separate question of Joseph’s other possible children. -/
theorem the_kinship_use_of_brother_explains_the_designation_without_requiring_a_second_son_of_the_same_mother
    {P : Type}
    (cousin calledBrother sameMother : P → Prop)
    (relative : P)
    (relationship : cousin relative ∧ ¬ sameMother relative)
    (usage : ∀ p, cousin p → calledBrother p) :
    calledBrother relative ∧ ¬ (∀ p, calledBrother p → sameMother p) := by
  have name := usage _ relationship.1
  exact ⟨name,fun universal => relationship.2 (universal _ name)⟩

/-- III.28.3, arg. 6. The objection compares Mary, mother of James and Joseph in Matthew, with Mary, mother of Jesus, in John. If they were the same individual, the maternal attribution would transfer. A shared name or setting alone supplies no such identity premise. -/
theorem a_second_mary_at_the_cross_blocks_identification_from_place_and_name_alone
    {P : Type}
    (motherOfJames atCross : P → Prop)
    (maryOfJames maryOfJesus : P)
    (matthew : motherOfJames maryOfJames)
    (witnesses : atCross maryOfJames ∧ atCross maryOfJesus) :
    (maryOfJames = maryOfJesus → motherOfJames maryOfJesus) ∧ atCross maryOfJesus := ⟨fun same => same ▸ matthew,witnesses.2⟩

/-- III.28.3, ad 6. Aquinas identifies the mother of James the Less as Alphaeus’s wife and notes the Gospel’s identifying title for the mother of Jesus. Distinct women can both stand within the passion narrative. If the mother of James is uniquely the former, the attribution does not transfer to the latter. -/
theorem distinguishing_the_wife_of_alphaeus_from_the_mother_of_jesus_prevents_transfer_of_the_maternal_identification
    {P : Type}
    (motherOfJames atCross : P → Prop)
    (wifeOfAlphaeus motherOfJesus : P)
    (matthew : motherOfJames wifeOfAlphaeus)
    (identification : ∀ p, motherOfJames p → p = wifeOfAlphaeus)
    (persons : motherOfJesus ≠ wifeOfAlphaeus)
    (presence : atCross motherOfJesus) :
    (motherOfJames wifeOfAlphaeus ∧ atCross motherOfJesus) ∧ ¬ motherOfJames motherOfJesus := ⟨⟨matthew,presence⟩,fun attr => persons (identification _ attr)⟩

/-- III.28.3, s. c.. A sermon attributed by Aquinas to Augustine reads Ezekiel 44’s closed gate as Mary. It interprets the lasting closure as lasting virginity, encompassing before, during, and after birth. The inference explicitly takes the typological identification and temporal range as hermeneutical premises. -/
theorem the_closed_gate_figure_supports_all_three_temporal_claims_only_under_the_received_typology
    {T : Type}
    (before during after : T)
    (closed virgin : T → Prop)
    (vision : ∀ t, closed t)
    (interpretation : ∀ t, closed t → virgin t) :
    virgin before ∧ virgin during ∧ virgin after := ⟨interpretation _ (vision _),interpretation _ (vision _),interpretation _ (vision _)⟩

end Aquinas.JeromeOnBeforeUntilFirstbornAndBrethren
