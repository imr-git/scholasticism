import Scholasticism.Aquinas.TheNeedForSacramentalSignsInDifferentHumanStates

namespace Aquinas.InstrumentalOperationAndThePresenceOfGrace

/-- III.62.1, arg. 1. The objection associates the sign with an effect. The exclusion of causality follows if anything so dependent ceases to be a cause in any respect. -/
theorem the_exclusion_of_causality_from_signs_requires_an_exclusive_division_of_effect_and_cause
    {R : Type}
    (rite : R)
    (sign dependent causes : R → Prop)
    (appearance : sign rite)
    (trace : ∀ x, sign x → dependent x)
    (exclusion : ∀ x, dependent x → ¬ causes x) :
    ¬ causes rite := exclusion _ (trace _ appearance)

/-- III.62.1, ad 1. Aquinas introduces two causal relations. The principal moves the instrument and operates through it on a further effect. A visible instrument can accordingly signify that hidden effect by the actual agency on which it depends. -/
theorem a_visible_instrument_moved_by_its_principal_can_be_both_an_effect_and_a_sign_of_the_further_hidden_effect
    {R : Type}
    (rite : R)
    (moved visible operates dependent signifies : R → Prop)
    (motion : moved rite)
    (seen : visible rite)
    (efficacy : ∀ r, moved r → operates r)
    (derived : ∀ r, moved r → dependent r)
    (manifestation : ∀ r, visible r → dependent r → signifies r) :
    (operates rite ∧ dependent rite ∧ signifies rite) ∧ ¬ (∀ r, signifies r → ¬ operates r) := by
  have op := efficacy _ motion
  have dep := derived _ motion
  have sign := manifestation _ seen dep
  exact ⟨⟨op,dep,sign⟩,fun disjoint => disjoint _ sign op⟩

/-- III.62.1, arg. 2. The soul is the spiritual subject of grace. The objection extends the priority of the agent over the patient to every bodily participant in the production of that effect. -/
theorem the_objection_excludes_a_bodily_instrument_if_the_rank_of_every_instrument_must_exceed_that_of_the_recipient
    {E : Type}
    (rite soul : E)
    (ranksAbove operatesOn : E → E → Prop)
    (rank : ¬ ranksAbove rite soul)
    (transfer : ∀ x y, operatesOn x y → ranksAbove x y) :
    ¬ operatesOn rite soul := fun h => rank (transfer _ _ h)

/-- III.62.1, ad 2. The axe contributes by cutting and the water by washing the body. In the instituted use the principal can act through this proper operation for a further effect. An ordinary washing supplies the distinction from an automatic effect of bodily contact alone. -/
theorem the_proper_operation_of_an_instrument_is_required_for_the_further_operation_under_the_principal
    {U : Type}
    (sacramental ordinary : U)
    (washesBody underDivineMotion cleansesSoul : U → Prop)
    (rite : washesBody sacramental ∧ underDivineMotion sacramental)
    (instrument : ∀ u, washesBody u → underDivineMotion u → cleansesSoul u)
    (commonWash : washesBody ordinary ∧ ¬ cleansesSoul ordinary) :
    cleansesSoul sacramental ∧ ¬ (∀ u, washesBody u → cleansesSoul u) := ⟨instrument _ rite.1 rite.2,fun bare => commonWash.2 (bare _ commonWash.1)⟩

/-- III.62.1, arg. 3. The objection cites the Lord as giver of grace and glory. Its legitimate deduction excludes a created word or thing as the principal giver. The further denial of instrumental agency requires identifying the modes. -/
theorem the_psalms_reservation_of_grace_to_god_excludes_creatures_as_principal_agents
    {E : Type}
    (god washing : E)
    (principal : E → Prop)
    (psalm : ∀ x, principal x → x = god)
    (creature : washing ≠ god) :
    ¬ principal washing := fun h => creature (psalm _ h)

/-- III.62.1, s. c.. Augustine on John 15:3 joins the touching of the body to the cleansing of the heart. Aquinas adds the theological premise that such cleansing requires grace. This inference identifies the recipient’s gift. The determination separately argues its causal mode. -/
theorem augustines_inward_washing_places_grace_in_the_effect_of_baptism_in_his_reading_of_john
    {P : Type}
    (recipient : P)
    (washedInBaptism heartCleansed receivesGrace : P → Prop)
    (rite : washedInBaptism recipient)
    (augustine : ∀ p, washedInBaptism p → heartCleansed p)
    (need : ∀ p, heartCleansed p → receivesGrace p) :
    heartCleansed recipient ∧ receivesGrace recipient := ⟨augustine _ rite,need _ (augustine _ rite)⟩

/-- III.62.2, arg. 1. The objection grants the perfection of the soul and its powers by grace, virtues and gifts. To exclude any further determination it must bring every sacramental end under this general ordination of acts. -/
theorem perfection_of_every_power_would_exhaust_the_work_of_grace_only_if_every_special_end_were_an_act_of_a_power
    {E : Type}
    (powerAct sacramentalEnd provided : E → Prop)
    (sufficiency : ∀ e, powerAct e → provided e)
    (exhaustive : ∀ e, sacramentalEnd e → powerAct e) :
    ∀ e, sacramentalEnd e → provided e := fun e h => sufficiency e (exhaustive e h)

/-- III.62.2, ad 1. Aquinas uses baptismal incorporation as a special effect required in Christian life. Given that this end lies beyond the acts ordered in general by virtues and gifts, their sufficiency in that order does not exhaust all the ends in question. -/
theorem incorporation_as_a_member_distinguishes_a_sacramental_end_from_the_general_ordering_of_acts
    {E : Type}
    (incorporation : E)
    (specialEnd powerAct ordered : E → Prop)
    (baptism : specialEnd incorporation)
    (scope : ¬ powerAct incorporation)
    (general : ∀ e, powerAct e → ordered e) :
    (∀ e, powerAct e → ordered e) ∧ ¬ (∀ e, specialEnd e → powerAct e) := ⟨general,fun all => scope (all _ baptism)⟩

/-- III.62.2, arg. 2. The objection grounds sufficiency in the correspondence of sins to opposing virtues. The argument gives a preventive resource for each sin under its premises. The reply calls attention to a distinct effect concerning an earlier act. -/
theorem opposition_to_every_sin_gives_a_corresponding_preventive_disposition_for_each_present_temptation
    {S V : Type}
    (opposes prevents : V → S → Prop)
    (contraries : ∀ s, ∃ v, opposes v s)
    (prophylaxis : ∀ v s, opposes v s → prevents v s) :
    ∀ s, ∃ v, prevents v s := by
  intro s
  obtain ⟨v,h⟩ := contraries s
  exact ⟨v,prophylaxis v s h⟩

/-- III.62.2, ad 2. The article distinguishes the time of the act from the duration of reatus. The occasion chosen has present prevention and an abiding liability for the past act. A rule addressing prevention alone therefore cannot settle every need for a remedy. -/
theorem the_cessation_of_an_earlier_act_and_prevention_of_a_new_act_leave_a_distinct_question_of_liability
    {P : Type}
    (recipient : P)
    (futureSinPrevented pastActContinues pastLiability : P → Prop)
    (virtue : futureSinPrevented recipient)
    (elapsed : ¬ pastActContinues recipient)
    (debt : pastLiability recipient) :
    (¬ pastActContinues recipient ∧ pastLiability recipient) ∧ ¬ (∀ p, futureSinPrevented p → ¬ pastLiability p) := ⟨⟨elapsed,debt⟩,fun all => all _ virtue debt⟩

/-- III.62.2, arg. 3. The objection draws on Metaphysics VIII concerning addition to forms and change of species. If sharing the word allowed two unrelated meanings, an instance of sacramental grace could fail to imply grace in the common theological sense. -/
theorem an_equivocal_use_of_grace_would_block_an_inference_from_one_meaning_to_the_other
    {E : Type}
    (exampleGift : E)
    (sacramental commonGrace : E → Prop)
    (word : sacramental exampleGift)
    (proposedDifference : ¬ commonGrace exampleGift) :
    ¬ (∀ e, sacramental e → commonGrace e) := fun all => proposedDifference (all _ word)

/-- III.62.2, ad 3. Aquinas uses human and animal to explain univocal generic predication. Model sacramental grace as grace determined by a certain end. The specification implies the common predicate while the common predicate alone need not imply that specification. -/
theorem specification_by_a_sacramental_end_preserves_predication_of_grace_in_the_common_sense
    {E : Type}
    (other : E)
    (sacramental commonGrace hasEnd : E → Prop)
    (species : ∀ e, sacramental e ↔ commonGrace e ∧ hasEnd e)
    (instanceGiven : commonGrace other ∧ ¬ hasEnd other) :
    (∀ e, sacramental e → commonGrace e) ∧ ¬ (∀ e, commonGrace e → sacramental e) := ⟨fun e h => ((species e).mp h).1,fun all => instanceGiven.2 (((species other).mp (all other instanceGiven.1)).2)⟩

/-- III.62.2, s. c.. The counterargument uses performance of the sacrament for someone already endowed with virtues and gifts. If this performance without a further benefit would be purposeless, its divine institution excludes the claim that it offers no such benefit. -/
theorem the_nonredundancy_of_an_instituted_rite_for_those_already_graced_requires_a_distinct_contribution
    {P : Type}
    (recipient : P)
    (endowed receivesRite fruitless addsHelp : P → Prop)
    (caseGiven : endowed recipient ∧ receivesRite recipient)
    (redundancy : ∀ p, endowed p → receivesRite p → ¬ addsHelp p → fruitless p)
    (purpose : ¬ fruitless recipient) :
    addsHelp recipient := Classical.byContradiction (fun absent => purpose (redundancy _ caseGiven.1 caseGiven.2 absent))

/-- III.62.3, arg. 1. The subject of grace is spiritual, and an accident is not a separately local substance in a movable vessel. The objection presupposes that inherence and spatial enclosure exhaust the meanings of being in something. -/
theorem the_elimination_of_subject_and_spatial_vessel_excludes_containment_only_under_a_twofold_exhaustive_division
    {R : Type}
    (rite : R)
    (contains inheres encloses : R → Prop)
    (division : ∀ r, contains r → inheres r ∨ encloses r)
    (immaterial : ¬ inheres rite)
    (noPlace : ¬ encloses rite) :
    ¬ contains rite := fun h => (division _ h).elim immaterial noPlace

/-- III.62.3, ad 1. Aquinas reads vas in Ezekiel 9 as an implement of an operation. Given the earlier distinction of sign and instrumental cause, a rite can exhibit both relations to grace even when its matter does not enclose grace spatially. -/
theorem the_instrumental_sense_of_vessel_survives_the_exclusion_of_spatial_enclosure
    {R E : Type}
    (rite : R)
    (grace : E)
    (signifies instrumental encloses : R → E → Prop)
    (sign : signifies rite grace)
    (operation : instrumental rite grace)
    (immaterial : ¬ encloses rite grace) :
    (∃ x, signifies x grace ∧ instrumental x grace) ∧ ¬ encloses rite grace := ⟨Aquinas.Tertia.the_same_rite_can_contain_grace_as_sign_and_as_instrument R E rite grace signifies instrumental sign operation,immaterial⟩

/-- III.62.3, arg. 2. On the objection’s model the same accident would leave its first subject for a distinct recipient. The rule assigning an accident a unique subject makes this proposed transfer impossible. -/
theorem an_inherent_accident_keeps_its_subject_if_transfer_is_understood_as_the_migration_of_the_same_accident
    {A S : Type}
    (gift : A)
    (element recipient : S)
    (inheres : A → S → Prop)
    (first : inheres gift element)
    (distinct : element ≠ recipient)
    (subject : ∀ a x y, inheres a x → inheres a y → x = y) :
    ¬ inheres gift recipient := fun h => distinct (subject _ _ _ first h)

/-- III.62.3, ad 2. The reply describes the route from principal through instrument to recipient, distinguishing the modes of presence. If the induced accident has one subject, the form received in the soul cannot have that same inherence in the instrument. -/
theorem production_of_a_form_in_a_subject_does_not_require_prior_inherence_of_the_numerically_same_form_in_the_instrument
    {A S : Type}
    (grace : A)
    (instrument recipient : S)
    (mediates inheres : A → S → Prop)
    (causal : mediates grace instrument)
    (reception : inheres grace recipient)
    (different : instrument ≠ recipient)
    (subject : ∀ a x y, inheres a x → inheres a y → x = y) :
    mediates grace instrument ∧ ¬ inheres grace instrument := ⟨causal,fun prior => different (subject _ _ _ prior reception)⟩

/-- III.62.3, arg. 3. The objection starts from the scholastic description of soul as containing and sustaining body. Assuming the relevant containment is asymmetric precludes the converse. An additional premise would be needed to rule out another sense of containment. -/
theorem the_souls_containment_of_the_body_does_not_at_once_license_the_converse_relation
    {E : Type}
    (soul body : E)
    (sustains : E → E → Prop)
    (animation : sustains soul body)
    (asymmetry : ∀ x y, sustains x y → ¬ sustains y x) :
    ¬ sustains body soul := asymmetry _ _ animation

/-- III.62.3, ad 3. The objection appeals to spiritual being present perfectly. Aquinas assigns the sacramental instrument a passing and incomplete power. The distinction limits how far the analogy of the soul in the body can be extended. -/
theorem a_complete_spiritual_form_and_a_transient_instrumental_power_do_not_satisfy_the_same_condition_for_containment
    {E : Type}
    (soul instrument : E)
    (perfectSpirit transientPower : E → Prop)
    (animation : perfectSpirit soul)
    (rite : transientPower instrument)
    (incomplete : ∀ e, transientPower e → ¬ perfectSpirit e) :
    ¬ perfectSpirit instrument ∧ soul ≠ instrument := ⟨incomplete _ rite,fun same => incomplete _ rite (same ▸ animation)⟩

/-- III.62.3, s. c.. Hugh of Saint Victor relates the signifying function to institution and containment to sanctification. A mere convention that signifies without sanctifying cannot by that fact alone satisfy his full description. -/
theorem hughs_definition_distinguishes_signification_by_institution_and_containment_through_sanctification
    {R : Type}
    (rite conventional : R)
    (instituted sanctified signifies containsGrace : R → Prop)
    (sacrament : instituted rite ∧ sanctified rite)
    (meaning : ∀ r, instituted r → signifies r)
    (gift : ∀ r, sanctified r → containsGrace r)
    (other : signifies conventional ∧ ¬ containsGrace conventional) :
    (signifies rite ∧ containsGrace rite) ∧ ¬ (∀ r, signifies r → containsGrace r) := ⟨⟨meaning _ sacrament.1,gift _ sacrament.2⟩,fun all => other.2 (all _ other.1)⟩

end Aquinas.InstrumentalOperationAndThePresenceOfGrace
