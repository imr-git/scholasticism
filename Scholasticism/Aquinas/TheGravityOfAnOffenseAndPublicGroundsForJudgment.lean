import Scholasticism.Aquinas.JusticeAndJudicialOffice
import Scholasticism.Aquinas.TheObjectReceivedAndTheProfessionMade

namespace Aquinas.TheGravityOfAnOffenseAndPublicGroundsForJudgment

/-- III.80.5, arg. 1. The gloss compares a communicant’s guilt concerning the body and blood with that of those responsible for Christ’s death. The disputed inference assumes equal gravity from the comparison. -/
theorem equating_pauline_guilt_with_the_gravest_offense_requires_reading_the_glosss_comparison_as_equality_of_gravity
    {F : Type}
    (unworthy passion : F)
    (like : F → F → Prop)
    (greatest : F → Prop)
    (gloss : like unworthy passion)
    (ranking : greatest passion)
    (equalWeight : ∀ a b, like a b → greatest b → greatest a) :
    greatest unworthy := equalWeight _ _ gloss ranking

/-- III.80.5, ad 1. The reply distinguishes sacramental and proper appearances as well as the agent’s end. The same person against whom one sins does not equalize these morally relevant predicates. -/
theorem a_common_reference_to_christs_body_does_not_transfer_the_intention_present_in_a_direct_offense_to_the_unworthy_communicant
    {F P : Type}
    (passion reception : F)
    (christ : P)
    (concerns : F → P → Prop)
    (intendsInjury : F → Prop)
    (common : concerns passion christ ∧ concerns reception christ)
    (intent : intendsInjury passion ∧ ¬ intendsInjury reception) :
    ¬ (∀ a b p, concerns a p → concerns b p → intendsInjury a → intendsInjury b) := fun h => intent.2 (h _ _ _ common.1 common.2 intent.1)

/-- III.80.5, arg. 2. The objection moves from its clerical example to Judas, then extends the verdict to any worse antecedent fault. Both transfer assumptions are needed. -/
theorem the_comparison_of_a_false_sign_of_affection_with_judass_kiss_does_not_yield_a_maximum_without_a_rule_for_transferring_rank
    {F : Type}
    (kiss unworthy other : F)
    (sameSign noLighter : F → F → Prop)
    (maximal : F → Prop)
    (image : sameSign unworthy kiss)
    (betrayal : maximal kiss)
    (transfer : ∀ a b, sameSign a b → maximal b → maximal a)
    (rank : noLighter other unworthy)
    (extensionRule : ∀ a b, noLighter a b → maximal b → maximal a) :
    maximal other := extensionRule _ _ rank (transfer _ _ image betrayal)

/-- III.80.5, ad 2. Aquinas distinguishes what most obstructs fervor under one respect from what principally opposes ecclesial union. The image of a false sign of love does not identify these orderings. -/
theorem loss_of_charitys_fervor_and_loss_of_the_unity_signified_by_the_meal_sustain_different_comparisons
    {F : Type}
    (first second : F)
    (hindersFervor hindersUnion : F → F → Prop)
    (oneRespect : hindersFervor first second)
    (principalRespect : ¬ hindersUnion first second) :
    ¬ (∀ a b, hindersFervor a b → hindersUnion a b) := fun h => principalRespect (h _ _ oneRespect)

/-- III.80.5, arg. 3. The objector moves from a comparison of impurities to a comparison of actions. The reply considers intention and the recipient’s capacity for grace. -/
theorem moving_from_a_ranking_of_spiritual_and_bodily_impurity_to_the_ranking_of_offenses_requires_a_transfer_between_the_two_relations
    {F A : Type}
    (spiritual bodily : F)
    (reception insult : A)
    (worseCondition : F → F → Prop)
    (condition : A → F)
    (worseAct : A → A → Prop)
    (comparison : worseCondition spiritual bodily)
    (spiritualCase : condition reception = spiritual)
    (bodilyCase : condition insult = bodily)
    (transfer : ∀ a b, worseCondition (condition a) (condition b) → worseAct a b) :
    worseAct reception insult := transfer _ _ (spiritualCase ▸ bodilyCase ▸ comparison)

/-- III.80.5, ad 3. The reply judges intentional insult under the specific aspect of contempt. Conscious failure to receive worthily does not establish that every such person aims at insulting Christ. -/
theorem a_person_capable_of_grace_and_an_irreverent_act_intended_as_an_insult_have_morally_different_attributes
    {F : Type}
    (deliberate unworthy : F)
    (wrong intendsInsult : F → Prop)
    (both : wrong deliberate ∧ wrong unworthy)
    (difference : intendsInsult deliberate ∧ ¬ intendsInsult unworthy) :
    (wrong deliberate ∧ intendsInsult deliberate) ∧ ¬ (∀ f, wrong f → intendsInsult f) := ⟨⟨both.1,difference.1⟩,fun h => difference.2 (h _ both.2)⟩

/-- III.80.5, s. c.. Aquinas cites Augustine on unbelief as the fault by which other sins are retained. To infer the ranking he needs a premise about directly opposing the means of remission. -/
theorem augustines_reading_of_the_sin_in_john_fifteen_supplies_a_candidate_above_unworthy_reception_in_the_counterargument
    {F : Type}
    (unbelief reception : F)
    (retains opposesRemission : F → Prop)
    (graver : F → F → Prop)
    (gloss : retains unbelief)
    (obstacle : ∀ f, retains f → opposesRemission f)
    (comparison : ∀ f, opposesRemission f → graver f reception) :
    ∃ f, graver f reception := ⟨unbelief,comparison _ (obstacle _ gloss)⟩

/-- III.80.5, co.. Aquinas orders the objects of offense as divinity, humanity, sacraments of the humanity and mere creatures. A second comparison by circumstance considers contempt, ignorance and weakness. The proof concerns the species ordering. -/
theorem the_ordering_of_sacramental_and_direct_offenses_allows_a_sacramental_offense_to_be_grave_without_holding_the_highest_rank
    {D : Type}
    (direct sacramental created : D)
    (graver : D → D → Prop)
    (directOrder : graver direct sacramental)
    (lesserOrder : graver sacramental created)
    (asymmetric : ∀ a b, graver a b → ¬ graver b a) :
    graver sacramental created ∧ ¬ (∀ d, d ≠ sacramental → graver sacramental d) := by
  have distinct : direct ≠ sacramental := fun h => asymmetric _ _ directOrder (h ▸ directOrder)
  exact ⟨lesserOrder,fun h => asymmetric _ _ directOrder (h _ distinct)⟩

/-- III.80.6, arg. 1. The objection identifies all sinners with the class to whom holy things are not to be given. The reply asks whether private knowledge suffices for public exclusion. -/
theorem matthews_prohibition_applies_to_every_sinner_requesting_reception_only_under_a_universal_reading_of_its_figured_class
    {P : Type}
    (person : P)
    (sinner inFigure mayGive : P → Prop)
    (fault : sinner person)
    (interpretation : ∀ p, sinner p → inFigure p)
    (prohibition : ∀ p, inFigure p → ¬ mayGive p) :
    ¬ mayGive person := prohibition _ (interpretation _ fault)

/-- III.80.6, ad 1. Aquinas reads the figure as public offenders and appeals to the limits of public punishment. The distinction between personal knowledge and publicly established fact in the judicial question applies here. -/
theorem a_minister_who_knows_a_fault_privately_cannot_infer_that_it_is_established_for_public_discipline
    {F : Type}
    (caseOfFault : F)
    (privatelyKnown publiclyEstablished refusal : F → Prop)
    (knowledge : privatelyKnown caseOfFault)
    (noPublicGround : ¬ publiclyEstablished caseOfFault)
    (requirement : ∀ f, refusal f → publiclyEstablished f) :
    ¬ (∀ f, privatelyKnown f → publiclyEstablished f) ∧ ¬ refusal caseOfFault := ⟨Aquinas.JusticeAndJudicialOffice.private_knowledge_and_evidence_available_to_a_public_office_can_differ privatelyKnown publiclyEstablished caseOfFault knowledge noPublicGround,fun h => noPublicGround (requirement _ h)⟩

/-- III.80.6, arg. 2. The objector ranks two evils facing a recipient and concludes the minister should impose the lesser. This assumes a permission to act which the comparison alone does not supply. -/
theorem the_lesser_evil_argument_requires_taking_what_is_less_harmful_to_the_recipient_as_a_sufficient_warrant_for_the_ministers_choice
    {A : Type}
    (exposure sinfulReception : A)
    (less : A → A → Prop)
    (shouldChoose : A → Prop)
    (ranking : less exposure sinfulReception)
    (policy : ∀ a b, less a b → shouldChoose a) :
    shouldChoose exposure := policy _ _ ranking

/-- III.80.6, ad 2. Aquinas distinguishes the agent who must decide whether to receive and the minister who must administer truthfully. A fraudulent substitute adds false signification and occasions misdirected worship. -/
theorem a_rule_against_doing_wrong_to_prevent_anothers_fault_blocks_the_transfer_from_a_comparison_of_harms_to_permission
    {A : Type}
    (simulation : A)
    (prevents violates mayDo : A → Prop)
    (motive : prevents simulation)
    (wrong : violates simulation)
    (norm : ∀ a, violates a → ¬ mayDo a) :
    (prevents simulation ∧ ¬ mayDo simulation) ∧ ¬ (∀ a, prevents a → mayDo a) := by
  have no := norm _ wrong
  exact ⟨⟨motive,no⟩,fun h => no (h _ motive)⟩

/-- III.80.6, arg. 3. The objection invokes an earlier disciplinary text and a warning against making hidden faults public. Its force depends on the continuing normative status of the cited practice. -/
theorem the_precedent_of_an_ordeal_could_yield_a_reason_to_withhold_the_meal_only_if_the_precedent_still_licensed_that_use
    {R : Type}
    (trial : R)
    (historical current mayEmploy : R → Prop)
    (precedent : historical trial)
    (continuing : ∀ r, historical r → current r)
    (force : ∀ r, current r → mayEmploy r) :
    mayEmploy trial := force _ (continuing _ precedent)

/-- III.80.6, ad 3. Aquinas cites Stephen’s rejection of coerced proof, distinguishes willing confession or corroborated witness, and rejects a sacramental ordeal as a temptation of God. The continued existence of an old text cannot revive its authority. -/
theorem an_abrogated_ordeal_cannot_supply_the_evidence_required_for_public_judgment
    {R : Type}
    (formerRule : R)
    (attested abrogated valid : R → Prop)
    (historical : attested formerRule)
    (repeal : abrogated formerRule)
    (effect : ∀ r, abrogated r → ¬ valid r) :
    (attested formerRule ∧ ¬ valid formerRule) ∧ ¬ (∀ r, attested r → valid r) := by
  have no := effect _ repeal
  exact ⟨⟨historical,no⟩,fun h => no (h _ historical)⟩

/-- III.80.6, s. c.. Aquinas’s counterauthority takes the fat of the earth in Psalm 21 as sinners. The statement supplies a limit to exclusion, whose scope the determination specifies. -/
theorem the_psalter_commentary_prohibiting_the_stewards_exclusion_of_the_rich_from_the_table_requires_an_interpretation_of_the_persons_under_that_name
    {P : Type}
    (person : P)
    (named protectedFromExclusion : P → Prop)
    (figure : named person)
    (commentary : ∀ p, named p → protectedFromExclusion p) :
    ∃ p, named p ∧ protectedFromExclusion p := ⟨person,figure,commentary _ figure⟩

/-- III.80.6, co.. Aquinas grounds an initial claim in baptism, requires manifest grounds for a public refusal, and restores access after reconciliation even in a formerly public case. Cyprian’s response concerns the person who persists. -/
theorem private_admonition_and_the_absence_of_public_grounds_for_refusal_can_coexist_with_the_rule_of_admission_after_reconciliation
    {P : Type}
    (concealed reconciled : P)
    (knows manifest mayWarn mayRefuse restored admitted : P → Prop)
    (privateFact : knows concealed)
    (hiddenFault : ¬ manifest concealed)
    (counsel : ∀ p, knows p → mayWarn p)
    (publicRule : ∀ p, mayRefuse p → manifest p)
    (reconciliation : restored reconciled)
    (reintegration : ∀ p, restored p → admitted p) :
    (mayWarn concealed ∧ ¬ mayRefuse concealed) ∧ admitted reconciled := ⟨Aquinas.Tertia.private_knowledge_of_a_fault_can_warrant_admonition_without_warranting_public_refusal P concealed knows manifest mayWarn mayRefuse privateFact hiddenFault counsel publicRule,reintegration _ reconciliation⟩

end Aquinas.TheGravityOfAnOffenseAndPublicGroundsForJudgment
