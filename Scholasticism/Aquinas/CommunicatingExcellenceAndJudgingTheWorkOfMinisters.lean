import Scholasticism.Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower

namespace Aquinas.CommunicatingExcellenceAndJudgingTheWorkOfMinisters

/-- III.64.4, arg. 1. The objector adapts a maxim from Augustine against Maximinus. Given the absence of envy and of actual delegation, incapacity follows if every possible gift withheld is withheld enviously. The reply challenges that explanation of withholding. -/
theorem the_argument_from_absence_of_envy_requires_every_unexercised_power_of_delegation_to_be_envious
    {G : Type}
    (excellence : G)
    (couldGive actuallyGave enviousWithholding : G → Prop)
    (undelivered : ¬ actuallyGave excellence)
    (charity : ¬ enviousWithholding excellence)
    (dilemma : ∀ g, couldGive g → ¬ actuallyGave g → enviousWithholding g) :
    ¬ couldGive excellence := fun h => charity (dilemma _ h undelivered)

/-- III.64.4, ad 1. Aquinas cites divisions over Paul, Apollos and Cephas in 1 Corinthians 1. If entrusting the excellence to several human names would encourage placing hope in those names and division, preserving unity supplies a charitable reason for leaving an available power unexercised. -/
theorem withholding_a_possible_delegation_for_ecclesial_unity_supplies_a_reason_consistent_with_charity
    {G : Type}
    (grant : G)
    (possible given dividedHope threatensUnity : G → Prop)
    (capacity : possible grant)
    (danger : dividedHope grant)
    (consequence : ∀ g, dividedHope g → threatensUnity g)
    (safeguard : ∀ g, threatensUnity g → ¬ given g) :
    (possible grant ∧ ¬ given grant) ∧ ¬ (∀ g, possible g → given g) := by
  have withheld := safeguard _ (consequence _ danger)
  exact ⟨⟨capacity,withheld⟩,fun all => withheld (all _ capacity)⟩

/-- III.64.4, arg. 2. The objector invokes Augustine on John 14:12, comparing the justification of a sinner with the creation of heaven and earth. The inference about delegation requires ability to accomplish the greater to entail ability to accomplish the lesser under the same mode of agency. -/
theorem the_comparison_between_justifying_and_creating_needs_a_bridge_from_greater_effect_to_equal_incommunicability
    {E : Type}
    (justify createWorld : E)
    (greater : E → E → Prop)
    (delegable : E → Prop)
    (rank : greater justify createWorld)
    (creation : ¬ delegable createWorld)
    (monotone : ∀ x y, greater x y → delegable x → delegable y) :
    ¬ delegable justify := fun h => creation (monotone _ _ rank h)

/-- III.64.4, ad 2. Aquinas distinguishes principal authority, unavailable to a creature, from excellence relative to other ministers. Lombard IV.5 c.3 also distinguishes created subordinate capacity from the uncreated source. The agreement on this distinction leaves their separate disagreement on a creature’s possible service in creation to I.45.5. -/
theorem a_created_subordinate_capacity_can_bear_a_relative_title_of_authority_without_becoming_the_divine_power
    {G : Type}
    (delegated divine : G)
    (created subordinate independent : G → Prop)
    (creaturely : created delegated)
    (office : subordinate delegated)
    (uncreated : ¬ created divine)
    (derivative : ∀ x, subordinate x → ¬ independent x) :
    delegated ≠ divine ∧ ¬ independent delegated := Lombard.a_created_ministerial_capacity_to_cleanse_does_not_require_identity_with_the_divine_power delegated divine created subordinate independent creaturely office uncreated derivative

/-- III.64.4, arg. 3. John 1:16 identifies Christ as the source from whose fullness we receive. If a transfer were understood as putting an independent head beside him, uniqueness and real distinction rule it out. The answer examines a different relation of subordination. -/
theorem there_cannot_be_two_independent_principal_heads_under_the_unity_assumed_in_the_objection
    {P : Type}
    (christ minister : P)
    (principalHead : P → Prop)
    (fullness : principalHead christ)
    (different : minister ≠ christ)
    (unity : ∀ a b, principalHead a → principalHead b → a = b) :
    ¬ principalHead minister := fun h => different (unity _ _ h fullness)

/-- III.64.4, ad 3. Aquinas says that even had excellence been given the personal recipient would hold a secondary relation. The scenario retains Christ’s primary place and rules out the objection’s inference to two independent heads. -/
theorem a_subordinate_head_would_leave_the_one_principal_head_unchanged_in_the_counterfactual
    {P : Type}
    (christ minister : P)
    (principalHead secondaryHead : P → Prop)
    (christHead : principalHead christ)
    (possibleGrant : secondaryHead minister)
    (dependence : ∀ p, secondaryHead p → ¬ principalHead p) :
    (principalHead christ ∧ secondaryHead minister) ∧ ¬ principalHead minister := ⟨⟨christHead,possibleGrant⟩,dependence _ possibleGrant⟩

/-- III.64.4, s. c.. Aquinas reads Augustine’s exposition of John 1:33. If John would already have known the power to be reserved had delegation been impossible, his earlier lack of that knowledge excludes that proposed impossibility. -/
theorem johns_learning_that_christ_retained_the_power_distinguishes_a_free_reservation_from_a_known_impossibility
    {P : Type}
    (power : P)
    (impossibleToDelegate knownReserved : P → Prop)
    (john : ¬ knownReserved power)
    (conditional : ∀ p, impossibleToDelegate p → knownReserved p) :
    ¬ impossibleToDelegate power := fun h => john (conditional _ h)

/-- III.64.5, arg. 1. The objection combines Sirach 34 on cleansing with the maxim about giving. An unclean minister cannot on this account supply an already possessed grace from personal resources. The reply questions extending that account to instrumental action. -/
theorem lack_of_grace_excludes_giving_grace_from_ones_own_store_under_the_maxim_that_one_gives_what_one_has
    {P : Type}
    (minister : P)
    (hasGrace givesFromOwn : P → Prop)
    (privation : ¬ hasGrace minister)
    (possession : ∀ p, givesFromOwn p → hasGrace p) :
    ¬ givesFromOwn minister := fun h => privation (possession _ h)

/-- III.64.5, ad 1. Aquinas explains efficacy by conformity to Christ as principal. Lombard IV.5 considers the same baptism from different human administrators under Augustine’s reading of John 1. Equal sources can determine equal sacramental quality while the personal ministers remain distinct. -/
theorem christ_as_principal_gives_the_same_rite_through_different_personal_ministers
    {A P Q : Type}
    (first second : A)
    (christ : P)
    (principal minister : A → P)
    (quality : A → Q)
    (sourceQuality : P → Q)
    (one : principal first = christ)
    (two : principal second = christ)
    (different : minister first ≠ minister second)
    (derivation : ∀ a, quality a = sourceQuality (principal a)) :
    quality first = quality second ∧ minister first ≠ minister second := Lombard.one_principal_gives_equal_sacramental_quality_through_unequal_ministers first second christ principal minister quality sourceQuality one two different derivation

/-- III.64.5, arg. 2. The objection reads remaining in love in 1 John 4 as a condition for all participation in Christ’s activity. The inference to loss of ministry requires a further rule identifying every instrumental use with the life of a member. -/
theorem loss_of_charity_would_end_all_ministerial_action_if_vital_union_were_required_for_every_such_action
    {P : Type}
    (minister : P)
    (charity livingMember actsInstrumentally : P → Prop)
    (absence : ¬ charity minister)
    (vital : ∀ p, livingMember p → charity p)
    (necessary : ∀ p, actsInstrumentally p → livingMember p) :
    ¬ actsInstrumentally minister := fun h => absence (vital _ (necessary _ h))

/-- III.64.5, ad 2. The hand and axe provide two ways an agent can work. Motion unites a separate instrument in action even though the instrument does not share the living connection of the hand. Analogously a lost living union through charity need not erase the derivative role. -/
theorem an_instrument_separate_from_the_artisans_living_body_can_still_be_united_to_the_artisan_in_operation
    {E : Type}
    (hand tool : E)
    (moved unitedInLife works : E → Prop)
    (organs : moved hand ∧ unitedInLife hand)
    (externalTool : moved tool ∧ ¬ unitedInLife tool)
    (operation : ∀ e, moved e → works e) :
    (works hand ∧ works tool) ∧ ¬ (∀ e, works e → unitedInLife e) := ⟨⟨operation _ organs.1,operation _ externalTool.1⟩,fun all => externalTool.2 (all _ (operation _ externalTool.1))⟩

/-- III.64.5, arg. 3. Leviticus 21 provides the priestly disqualification used by the objection. Its force against sacramental efficacy depends on classifying personal holiness with the matter and form whose absence invalidates the rite. -/
theorem treating_ministerial_goodness_as_an_essential_would_make_its_absence_equivalent_to_an_absent_essential_form
    {A : Type}
    (act : A)
    (administeredByHoly valid : A → Prop)
    (defect : ¬ administeredByHoly act)
    (essential : ∀ a, valid a → administeredByHoly a) :
    ¬ valid act := fun h => defect (essential _ h)

/-- III.64.5, ad 3. The article distinguishes a requirement of fittingness from what constitutes a sacrament. A valid administration by an unworthy person can still have the required matter and form, giving a counterexample to their asserted equivalence with the minister’s goodness. -/
theorem what_is_fitting_in_the_minister_can_fail_in_a_valid_rite_while_essential_matter_and_form_remain_required
    {A : Type}
    (act : A)
    (valid properFormAndMatter goodMinister : A → Prop)
    (rite : valid act)
    (necessity : ∀ a, valid a → properFormAndMatter a)
    (deficiency : ¬ goodMinister act) :
    properFormAndMatter act ∧ ¬ (∀ a, valid a → goodMinister a) := ⟨necessity _ rite,fun all => deficiency (all _ rite)⟩

/-- III.64.5, s. c.. Augustine’s exposition of John distinguishes the Lord’s retained power from ministry exercised by both good and bad. The article’s instrument argument gives one instance sufficient to disprove the alleged necessity of personal goodness for efficacy. -/
theorem an_unworthy_minister_can_truly_administer_what_christ_retains_as_principal
    {P : Type}
    (minister : P)
    (executes good valid : P → Prop)
    (rite : executes minister)
    (state : ¬ good minister)
    (derivative : ∀ p, executes p → valid p) :
    valid minister ∧ ¬ good minister := Aquinas.Tertia.instrumental_efficacy_does_not_require_the_ministers_personal_goodness P minister executes good valid rite state derivative

/-- III.64.6, arg. 1. Daniel commends almsgiving and Hebrews names beneficence a pleasing sacrifice. Their application to administering a consecrated rite requires equal conditions for two distinct forms of serving God. -/
theorem the_recommendation_of_almsgiving_to_a_sinner_extends_to_sacramental_service_only_if_the_kind_of_service_is_irrelevant
    {A : Type}
    (alms rite : A)
    (licitForSinner servesGod : A → Prop)
    (counsel : licitForSinner alms)
    (service : servesGod alms ∧ servesGod rite)
    (generalization : ∀ x y, servesGod x → servesGod y → licitForSinner x → licitForSinner y) :
    licitForSinner rite := generalization _ _ service.1 service.2 counsel

/-- III.64.6, ad 1. Almsgiving can prepare a sinner for holiness. The minister of a consecrated rite is already to be conformed to what is handled. A distinction among forms of service prevents extending this prior requirement to every charitable work. -/
theorem a_work_can_dispose_an_agent_to_holiness_without_already_being_a_consecrated_ministry
    {A : Type}
    (alms sacrament : A)
    (disposes alreadyConsecrated requiresPriorHoliness : A → Prop)
    (charity : disposes alms ∧ ¬ requiresPriorHoliness alms)
    (sacred : alreadyConsecrated sacrament)
    (fitting : ∀ a, alreadyConsecrated a → requiresPriorHoliness a) :
    (disposes alms ∧ requiresPriorHoliness sacrament) ∧ alms ≠ sacrament := ⟨⟨charity.1,fitting _ sacred⟩,fun same => charity.2 (same ▸ fitting _ sacred)⟩

/-- III.64.6, arg. 2. Romans 1 supplies the principle for consenting to a fault. It applies to the recipient only if receiving from a person as minister entails consent to the act under its culpable description. -/
theorem receiving_any_act_as_consent_to_the_ministers_personal_fault_would_transmit_culpability
    {P : Type}
    (recipient : P)
    (receives consents culpable : P → Prop)
    (reception : receives recipient)
    (complicity : ∀ p, receives p → consents p)
    (paul : ∀ p, consents p → culpable p) :
    culpable recipient := paul _ (complicity _ reception)

/-- III.64.6, ad 2. Aquinas makes the minister’s standing in ecclesiastical office relevant. Reception from a tolerated minister is taken under the Church’s public act. The ruling for receipt from someone removed or suspended supplies a different case in his analysis. -/
theorem receiving_from_a_minister_presented_by_the_church_distinguishes_reception_from_consent_to_a_private_fault
    {C : Type}
    (tolerated suspended : C)
    (acceptsAsMinister consentsFault : C → Prop)
    (first : acceptsAsMinister tolerated ∧ ¬ consentsFault tolerated)
    (second : consentsFault suspended) :
    (acceptsAsMinister tolerated ∧ tolerated ≠ suspended) ∧ ¬ (∀ c, acceptsAsMinister c → consentsFault c) := ⟨⟨first.1,fun same => first.2 (same ▸ second)⟩,fun all => first.2 (all _ first.1)⟩

/-- III.64.6, arg. 3. Under the objection’s stipulated state commission and omission are each treated as sinful. A dilemma over all possible actions arises only if those are exhaustive with the same unrepented disposition. The reply introduces another course. -/
theorem a_duty_to_administer_would_produce_the_proposed_dilemma_if_remaining_in_the_same_disposition_were_unavoidable
    {A : Type}
    (acts omits culpable : A → Prop)
    (exhaustive : ∀ a, acts a ∨ omits a)
    (commission : ∀ a, acts a → culpable a)
    (omission : ∀ a, omits a → culpable a) :
    ∀ a, culpable a := fun a => (exhaustive a).elim (commission a) (omission a)

/-- III.64.6, ad 3. The clerk can repent and then perform the duty lawfully. The reply also distinguishes emergency baptism permitted to a layperson, where the act relieves immediate need and does not claim a special clerical office. The formal witness here is the first answer to the dilemma. -/
theorem repentance_before_administration_supplies_a_course_omitted_by_the_dilemma_of_acting_or_refusing_in_sin
    {A : Type}
    (repentAndServe : A)
    (fulfillsDuty contrite culpable : A → Prop)
    (course : fulfillsDuty repentAndServe ∧ contrite repentAndServe)
    (licit : ∀ a, fulfillsDuty a → contrite a → ¬ culpable a) :
    (∃ a, fulfillsDuty a ∧ ¬ culpable a) ∧ ¬ (∀ a, culpable a) := by
  have clean := licit _ course.1 course.2
  exact ⟨⟨repentAndServe,course.1,clean⟩,fun all => clean (all _)⟩

/-- III.64.6, s. c.. Dionysius and his letter to Demophilus distinguish reverence due the sacred signs from the act of an unworthy minister. The paired determination assigns the fault to the minister and leaves the sacrament effective under its other requisite conditions. -/
theorem the_validity_of_an_act_can_coexist_with_irreverence_attributed_to_its_minister
    {P : Type}
    (minister : P)
    (actsUnworthily valid profanes : P → Prop)
    (act : actsUnworthily minister)
    (effect : valid minister)
    (disorder : ∀ p, actsUnworthily p → profanes p) :
    valid minister ∧ profanes minister := Aquinas.Tertia.a_valid_ministerial_act_can_still_be_gravely_unfitting_for_the_agent P minister actsUnworthily valid profanes act effect disorder

/-- III.64.7, arg. 1. The objection reasons from the presbyter and deacon to angelic and human ministers. The cross-order inference needs the premise that higher ministry includes each particular operation in the mode in which a lower minister performs it. -/
theorem hierarchical_superiority_would_confer_human_sacramental_office_only_if_it_preserved_every_inferior_mode_of_service
    {P : Type}
    (angel human : P)
    (higher : P → P → Prop)
    (administers : P → Prop)
    (rank : higher angel human)
    (ordinary : administers human)
    (lift : ∀ a b, higher a b → administers b → administers a) :
    administers angel := lift _ _ rank ordinary

/-- III.64.7, ad 1. The reply allows angels to purify, enlighten and perfect in a higher invisible manner. Human ministration through sensible sacraments has its own fitting mode. Sharing an end can thus leave the instruments distinct. -/
theorem sharing_the_work_of_illumination_does_not_identify_the_sensible_and_invisible_modes_of_ministry
    {P : Type}
    (angel human : P)
    (illumines sensibleMode : P → Prop)
    (higher : illumines angel ∧ ¬ sensibleMode angel)
    (humanRite : illumines human ∧ sensibleMode human) :
    (illumines angel ∧ illumines human) ∧ ¬ (∀ p, illumines p → sensibleMode p) := ⟨⟨higher.1,humanRite.1⟩,fun all => higher.2 (all _ higher.1)⟩

/-- III.64.7, arg. 2. Matthew 22 compares the glorified saints with angels. The objection adds indelibility of human character and assumes that sharing glory transfers the specific sacramental power attached to the human recipient. -/
theorem transfer_of_sacramental_capacity_from_glorified_humans_to_angels_requires_an_unrestricted_rule_of_likeness
    {P : Type}
    (saint angel : P)
    (sharesGlory : P → P → Prop)
    (hasCapacity : P → Prop)
    (heaven : sharesGlory saint angel)
    (character : hasCapacity saint)
    (transfer : ∀ a b, sharesGlory a b → hasCapacity a → hasCapacity b) :
    hasCapacity angel := transfer _ _ heaven character

/-- III.64.7, ad 2. Aquinas limits the Matthean comparison to participation in glory. It need not transfer identity of nature or the relation to human sacraments which depends on that nature. -/
theorem likeness_in_glory_can_leave_the_natural_condition_relevant_to_human_rites_distinct
    {P N G : Type}
    (human angel : P)
    (nature : P → N)
    (glory : P → G)
    (likeness : glory human = glory angel)
    (conditionOfNature : nature human ≠ nature angel) :
    ¬ (∀ a b, glory a = glory b → nature a = nature b) := fun all => conditionOfNature (all _ _ likeness)

/-- III.64.7, arg. 3. The objection invokes the language of the devil as head of evil people. Transfer of an act from a human member to that head requires an extra rule saying that this particular power follows from the head-member relation. -/
theorem a_role_of_an_evil_member_would_transfer_to_its_head_only_if_that_role_derived_from_its_very_membership
    {P : Type}
    (human head : P)
    (memberOf : P → P → Prop)
    (ministers : P → Prop)
    (membership : memberOf human head)
    (administration : ministers human)
    (transfer : ∀ x y, memberOf x y → ministers x → ministers y) :
    ministers head := transfer _ _ membership administration

/-- III.64.7, ad 3. The reply separates a minister’s fault from the source of capacity to act. Where that capacity is given through human office and the supposed head shares no such office, the coexistence of malice and ministry in the human gives no inference to the same capacity in their head. -/
theorem an_evil_human_minister_acts_under_christian_institution_and_acquires_no_ministerial_power_by_malice
    {P : Type}
    (minister head : P)
    (evil fromOffice ordinarilyMinisters : P → Prop)
    (caseGiven : evil minister ∧ fromOffice minister)
    (office : ∀ p, ordinarilyMinisters p → fromOffice p)
    (absent : ¬ fromOffice head)
    (malice : evil head) :
    (evil minister ∧ evil head) ∧ ¬ ordinarilyMinisters head := ⟨⟨caseGiven.1,malice⟩,fun claim => absent (office _ claim)⟩

/-- III.64.7, s. c.. The counterauthority says that a high priest is taken from among humans. Applying this office rule to angels excludes an ordinary appointment of that kind. The divine power to commission extraordinarily is separately preserved. -/
theorem hebrews_fives_description_of_the_human_high_priest_limits_the_ordinary_office_to_its_human_order
    {P : Type}
    (angel : P)
    (human ordinarilyAppointed : P → Prop)
    (nature : ¬ human angel)
    (hebrews : ∀ p, ordinarilyAppointed p → human p) :
    ¬ ordinarilyAppointed angel := fun h => nature (hebrews _ h)

end Aquinas.CommunicatingExcellenceAndJudgingTheWorkOfMinisters
