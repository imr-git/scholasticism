import Scholasticism.Lombard.FinalRepentanceAndVenialFaultsArguments
namespace Lombard

/-- IV.22.1. Equivalent liability after ingratitude fails to entail identity of the fault assessed. SCTA pl-l4d22c1-d1e200, pl-l4d22c1-d1e209, pl-l4d22c1-d1e218. -/
theorem a_later_equal_liability_does_not_by_itself_identify_the_fault_for_which_it_is_owed {Fault : Type}
    (old ingratitude : Fault)
    (liability : Fault → Nat)
    (distinction : old ≠ ingratitude)
    (sameMeasure : liability old = liability ingratitude) :
    ¬ (∀ x y, liability x = liability y → x = y) := by
  intro unique
  exact distinction (unique old ingratitude sameMeasure)

/-- IV.22.2. One school applies the Eucharistic intermediate of IV.8.7 to inward penance. SCTA pl-l4d22c2-d1e137. -/
theorem an_intermediate_reality_can_be_both_signified_and_a_sign_in_the_reported_account_of_penance {Reality : Type}
    (external internal pardon : Reality)
    (signifies : Reality → Reality → Prop)
    (manifestation : signifies external internal)
    (token : signifies internal pardon)
    (internalDifferent : internal ≠ pardon) :
    (∃ x, signifies external x ∧ signifies x pardon) ∧ internal ≠ pardon := by
  exact ⟨the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity external internal pardon signifies manifestation token, internalDifferent⟩

/-- IV.23.2–3. A qualified promise of bodily healing stands with an unconditional spiritual effect for the faithful recipient described. SCTA pl-l4d23c2-d1e140. -/
theorem a_promise_of_spiritual_relief_with_conditional_bodily_relief_does_not_imply_unqualified_recovery {Person : Type}
    (patient : Person)
    (faithful fitting bodily spiritual : Person → Prop)
    (reception : faithful patient)
    (unfitting : ¬ fitting patient)
    (soul : ∀ p, faithful p → spiritual p)
    (condition : ∀ p, bodily p → fitting p) :
    spiritual patient ∧ ¬ (∀ p, faithful p → bodily p) := by
  exact ⟨soul patient reception, fun all => unfitting (condition patient (all patient reception))⟩

/-- IV.23.4. Multiple administrations can draw on the same consecration of oil. SCTA pl-l4d23c4-d1e137, pl-l4d23c4-d1e149. -/
theorem renewed_anointing_with_previously_blessed_oil_is_distinct_from_repeating_its_blessing {Administration Blessing : Type}
    (first second : Administration)
    (oilBlessing : Administration → Blessing)
    (prior : Blessing)
    (repeated : first ≠ second)
    (firstOil : oilBlessing first = prior)
    (secondOil : oilBlessing second = prior) :
    first ≠ second ∧ oilBlessing first = oilBlessing second := by
  exact ⟨repeated, firstOil.trans secondOil.symm⟩

/-- IV.23. Why every blessed oil is not called chrism. SCTA pl-l4d23c2-d1e112. -/
theorem blessing_oil_for_anointing_does_not_alone_make_it_chrism {Oil : Type}
    (plain : Oil)
    (blessed containsBalsam chrism : Oil → Prop)
    (consecration : blessed plain)
    (composition : ¬ containsBalsam plain)
    (criterion : ∀ o, chrism o → containsBalsam o) :
    blessed plain ∧ ¬ chrism plain ∧ ¬ (∀ o, blessed o → chrism o) := by
  have other : ¬ chrism plain := fun h => composition (criterion plain h)
  exact ⟨consecration, other, fun all => other (all plain consecration)⟩

/-- IV.22. Ambrose, Gregory and Augustine appeal to the master recalling a debt after the servant denies mercy to another. SCTA pl-l4d22c1-d1e125, pl-l4d22c1-d1e142, pl-l4d22c1-d1e151, pl-l4d22c1-d1e188, pl-l4d22c1-d1e197. -/
theorem the_unmerciful_servant_is_an_argument_for_return_of_the_forgiven_debt_on_the_first_reading {Debt : Type}
    (servantsDebt : Debt)
    (formerlyRemitted recalled : Debt → Prop)
    (refusesMercy : Prop)
    (pardon : formerlyRemitted servantsDebt)
    (refusal : refusesMercy)
    (parable : ∀ d, formerlyRemitted d → refusesMercy → recalled d) :
    (∃ d, formerlyRemitted d ∧ recalled d) ∧ ¬ (∀ d, formerlyRemitted d → ¬ recalled d) := by
  have returned := parable servantsDebt pardon refusal
  exact ⟨⟨servantsDebt, pardon, returned⟩, fun permanent => permanent servantsDebt pardon returned⟩

/-- IV.22. Rabanus interprets the unqualified demand more widely than new acts after baptism alone. SCTA pl-l4d22c1-d1e134. -/
theorem rabanuss_reading_of_the_entire_debt_includes_the_original_debt_forgiven_at_baptism {Debt : Type}
    (original subsequent : Debt)
    (owedOriginally aroseAfterBaptism includedInWhole demanded : Debt → Prop)
    (origin : owedOriginally original)
    (prior : ¬ aroseAfterBaptism original)
    (later : aroseAfterBaptism subsequent)
    (oldIncluded : ∀ d, owedOriginally d → includedInWhole d)
    (newIncluded : ∀ d, aroseAfterBaptism d → includedInWhole d)
    (whole : ∀ d, includedInWhole d → demanded d) :
    (demanded original ∧ demanded subsequent) ∧ ¬ (∀ d, demanded d → aroseAfterBaptism d) := by
  have oldDebt := whole original (oldIncluded original origin)
  exact ⟨⟨oldDebt, whole subsequent (newIncluded subsequent later)⟩, fun only => prior (only original oldDebt)⟩

/-- IV.22. The cited warning gives two consequences to forgetting divine mercy and exacting vengeance. SCTA pl-l4d22c1-d1e151, pl-l4d22c1-d1e163. -/
theorem the_warning_about_vengeance_distinguishes_the_loss_of_future_mercy_from_recall_of_a_past_benefit {Person : Type}
    (avenger : Person)
    (forgetsGrace pursuesVengeance futureMercy pastDebtRecalled : Person → Prop)
    (forgetful : forgetsGrace avenger)
    (vengeful : pursuesVengeance avenger)
    (prospective : ∀ p, forgetsGrace p → pursuesVengeance p → ¬ futureMercy p)
    (retrospective : ∀ p, forgetsGrace p → pursuesVengeance p → pastDebtRecalled p) :
    ¬ futureMercy avenger ∧ pastDebtRecalled avenger := by
  exact ⟨prospective avenger forgetful vengeful, retrospective avenger forgetful vengeful⟩

/-- IV.22. The two judgments are distinguished by the author’s proposed reply about satisfaction and later ingratitude. SCTA pl-l4d22c1-d1e200, pl-l4d22c1-d1e209. -/
theorem the_first_schools_reply_to_the_double_punishment_objection_depends_on_perseverance_in_sufficient_satisfaction {Person : Type}
    (relapsed : Person)
    (perseveres fullySatisfied barredAsSecondJudgment : Person → Prop)
    (returnToFault : ¬ perseveres relapsed)
    (condition : ∀ p, fullySatisfied p → perseveres p)
    (scope : ∀ p, barredAsSecondJudgment p → fullySatisfied p) :
    ¬ fullySatisfied relapsed ∧ ¬ barredAsSecondJudgment relapsed := by
  have deficient : ¬ fullySatisfied relapsed := fun h => returnToFault (condition relapsed h)
  exact ⟨deficient, fun bar => deficient (scope relapsed bar)⟩

/-- IV.22. Lombard returns to the two readings already distinguished when explaining the loss of the fruits of prior penance. SCTA pl-l4d22c1-d1e118, pl-l4d22c1-d1e209, pl-l4d22c1-d1e218, pl-l4d22c1-d1e222. -/
theorem the_equivalence_of_current_liability_preserves_both_former_pardon_and_the_second_schools_denial_of_reimputation {Account : Type}
    (literal newDebt : Account)
    (formerlyForgiven oldReimputed newLiability nowLiable : Account → Prop)
    (old : oldReimputed literal)
    (first : formerlyForgiven literal)
    (absence : ¬ oldReimputed newDebt)
    (ingratitude : newLiability newDebt)
    (second : formerlyForgiven newDebt)
    (oldRule : ∀ a, oldReimputed a → nowLiable a)
    (newRule : ∀ a, newLiability a → nowLiable a) :
    (formerlyForgiven literal ∧ formerlyForgiven newDebt) ∧ (nowLiable literal ∧ nowLiable newDebt) ∧ literal ≠ newDebt := by
  have comparison := the_two_readings_of_lost_pardon_agree_on_present_liability_while_disagreeing_on_reimputation literal newDebt oldReimputed newLiability nowLiable formerlyForgiven old first absence ingratitude second oldRule newRule
  exact ⟨comparison.1, comparison.2.1, fun same => absence (same ▸ old)⟩

/-- IV.22. The citations from Bede warn about negligent exposure and a fall into vices after baptism. SCTA pl-l4d22c1-d1e169, pl-l4d22c1-d1e182. -/
theorem bedes_warning_about_the_empty_house_supplies_a_risk_of_moral_relapse_without_identifying_the_old_debt {Person : Type}
    (unguarded : Person)
    (baptized careless seized vulnerable fallen : Person → Prop)
    (washing : baptized unguarded)
    (neglect : careless unguarded)
    (capture : seized unguarded)
    (warning : ∀ p, careless p → vulnerable p)
    (afterward : ∀ p, baptized p → seized p → fallen p) :
    (vulnerable unguarded ∧ fallen unguarded) ∧ ¬ (∀ p, baptized p → ¬ fallen p) := by
  have fall := afterward unguarded washing capture
  exact ⟨⟨warning unguarded neglect, fall⟩, fun always => always unguarded washing fall⟩

/-- IV.22. In the first sacramental account the cause of the outward act is interior contrition. SCTA pl-l4d22c2-d1e118, pl-l4d22c2-d1e121. -/
theorem an_outward_sign_caused_by_inward_contrition_fails_the_unrestricted_efficacy_claim {Reality : Type}
    (outward inward : Reality)
    (signifies produces : Reality → Reality → Prop)
    (sign : signifies outward inward)
    (inwardCause : produces inward outward)
    (noConverse : ¬ produces outward inward) :
    (signifies outward inward ∧ produces inward outward) ∧ ¬ (∀ a b, signifies a b → produces a b) := by
  exact ⟨⟨sign, inwardCause⟩, fun every => noConverse (every outward inward sign)⟩

/-- IV.22. The first school invokes earlier institution for both penance and marriage in answering the objection. SCTA pl-l4d22c2-d1e121, pl-l4d22c2-d1e128. -/
theorem restricting_the_efficacy_maxim_to_newly_instituted_rites_excludes_penance_and_marriage_on_the_reported_chronology {Rite : Type}
    (penance marriage baptism : Rite)
    (older newInstitution effectsSignified : Rite → Prop)
    (penitentialOrigin : older penance)
    (nuptialOrigin : older marriage)
    (baptismalOrigin : newInstitution baptism)
    (chronology : ∀ r, older r → ¬ newInstitution r)
    (restriction : ∀ r, newInstitution r → effectsSignified r) :
    (¬ newInstitution penance ∧ ¬ newInstitution marriage) ∧ effectsSignified baptism := by
  exact ⟨⟨chronology penance penitentialOrigin, chronology marriage nuptialOrigin⟩, restriction baptism baptismalOrigin⟩

/-- IV.22. Lombard’s interlocutors invoke other efficacious sacraments in which the reality can precede reception. SCTA pl-l4d22c2-d1e131, pl-l4d22c2-d1e134. -/
theorem the_priority_of_a_signified_reality_in_time_is_compatible_with_the_recognized_efficacy_of_a_sacrament {Rite Occasion : Type}
    (other : Rite)
    (priorReception : Occasion)
    (efficacious : Rite → Prop)
    (realityPrecedes : Rite → Occasion → Prop)
    (acknowledged : efficacious other)
    (comparison : realityPrecedes other priorReception) :
    (∃ r o, efficacious r ∧ realityPrecedes r o) ∧ ¬ (∀ r o, realityPrecedes r o → ¬ efficacious r) := by
  exact ⟨⟨other, priorReception, acknowledged, comparison⟩, fun universal => universal other priorReception comparison acknowledged⟩

/-- IV.22. The second school both counts one sacrament and distinguishes the functions of the outward and inward acts. SCTA pl-l4d22c2-d1e137. -/
theorem two_parts_and_an_intermediate_sign_can_belong_to_one_sacrament_of_penance_on_the_eucharistic_model {Part Sacrament : Type}
    (outward inward remission : Part)
    (rite : Sacrament)
    (belongsTo : Part → Sacrament)
    (signifies effects : Part → Part → Prop)
    (exterior : belongsTo outward = rite)
    (interior : belongsTo inward = rite)
    (parts : outward ≠ inward)
    (contrition : signifies outward inward)
    (pardon : signifies inward remission)
    (alsoOutward : signifies outward remission)
    (efficacy : effects inward remission)
    (distinct : inward ≠ remission) :
    (outward ≠ inward ∧ belongsTo outward = belongsTo inward) ∧ (∃ x, signifies outward x ∧ signifies x remission) ∧ (signifies outward remission ∧ effects inward remission) := by
  have intermediate := an_intermediate_reality_can_be_both_signified_and_a_sign_in_the_reported_account_of_penance outward inward remission signifies contrition pardon distinct
  exact ⟨⟨parts, exterior.trans interior.symm⟩, intermediate.1, alsoOutward, efficacy⟩

/-- IV.23. Lombard reads James 5 as assigning two ends and qualifies the recovery of the sick person’s body. SCTA pl-l4d23c2-d1e140. -/
theorem james_supports_two_ends_of_anointing_with_bodily_relief_conditioned_on_expediency {Person : Type}
    (benefits both : Person)
    (receives healthExpedient soulRelieved bodyRelieved : Person → Prop)
    (first : receives benefits)
    (second : receives both)
    (fitting : healthExpedient both)
    (unfitting : ¬ healthExpedient benefits)
    (spiritual : ∀ p, receives p → soulRelieved p)
    (conditional : ∀ p, receives p → healthExpedient p → bodyRelieved p)
    (proviso : ∀ p, bodyRelieved p → healthExpedient p) :
    (soulRelieved both ∧ bodyRelieved both) ∧ (soulRelieved benefits ∧ ¬ bodyRelieved benefits) := by
  exact ⟨⟨spiritual both second, conditional both second fitting⟩, ⟨spiritual benefits first, fun cured => unfitting (proviso benefits cured)⟩⟩

/-- IV.23. The two inward benefits are distinguished from the visible application of oil. SCTA pl-l4d23c2-d1e155. -/
theorem the_inner_reality_of_anointing_includes_remission_and_growth_in_virtue_under_one_sign {Rite Benefit : Type}
    (oil : Rite)
    (inward : Benefit)
    (signifies : Rite → Benefit → Prop)
    (remits strengthens : Benefit → Prop)
    (innerAnointing : Benefit → Prop)
    (visible : signifies oil inward)
    (inner : innerAnointing inward)
    (effects : ∀ b, innerAnointing b → remits b ∧ strengthens b) :
    ∃ b, signifies oil b ∧ remits b ∧ strengthens b := by
  exact ⟨inward, visible, effects inward inner⟩

/-- IV.23. The earlier comparison with confirmation gives three nonrepeatable receptions, whereas repeated communion supplies a counterinstance to extending the rule to all rites. SCTA pl-l4d23c4-d1e118, pl-l4d23c4-d1e130. -/
theorem the_repeated_reception_of_the_altar_disproves_a_universal_extension_of_augustines_rule_on_baptism_and_orders {Rite : Type}
    (baptism orders confirmation altar : Rite)
    (consecratesOnce mayRepeat : Rite → Prop)
    (wash : consecratesOnce baptism)
    (office : consecratesOnce orders)
    (confirmed : consecratesOnce confirmation)
    (once : ∀ r, consecratesOnce r → ¬ mayRepeat r)
    (communion : mayRepeat altar) :
    (¬ mayRepeat baptism ∧ ¬ mayRepeat orders ∧ ¬ mayRepeat confirmation) ∧ (altar ≠ baptism ∧ ¬ (∀ r, ¬ mayRepeat r)) := by
  have restricted := the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground baptism orders confirmation consecratesOnce mayRepeat wash office confirmed once
  exact ⟨restricted, ⟨fun identical => restricted.1 (identical ▸ communion), fun all => all altar communion⟩⟩

/-- IV.23. The medical analogy and conjunction with repeated prayer give the premise for a possible repeated anointing. SCTA pl-l4d23c4-d1e134. -/
theorem lombards_case_for_renewing_anointing_appeals_to_recurrent_need_and_its_cooperation_with_prayer {Case : Type}
    (relapse recovery : Case)
    (renewedNeed prayerRepeated pairedRemedy repeatAnointing : Case → Prop)
    (illness : renewedNeed relapse)
    (resolved : ¬ renewedNeed recovery)
    (prayer : prayerRepeated relapse)
    (james : pairedRemedy relapse)
    (reason : ∀ c, renewedNeed c → prayerRepeated c → pairedRemedy c → repeatAnointing c)
    (medicinal : ∀ c, repeatAnointing c → renewedNeed c) :
    repeatAnointing relapse ∧ ¬ repeatAnointing recovery := by
  exact ⟨reason relapse illness prayer james, fun repeatCase => resolved (medicinal recovery repeatCase)⟩

/-- IV.23. A valid baptism can use previously unblessed water, whereas the school requires consecration of bread and episcopal sanctification of the oil for the sick. SCTA pl-l4d23c4-d1e137, pl-l4d23c4-d1e140, pl-l4d23c4-d1e143. -/
theorem water_usable_without_prior_blessing_breaks_the_analogy_to_consecrated_bread_and_oil {Celebration : Type}
    (washing : Celebration)
    (baptism eucharist anointing materialBlessed : Celebration → Prop)
    (valid : baptism washing)
    (ordinary : ¬ materialBlessed washing)
    (altar : ∀ c, eucharist c → materialBlessed c)
    (oil : ∀ c, anointing c → materialBlessed c) :
    ¬ (∀ c, baptism c → materialBlessed c) ∧ (¬ eucharist washing ∧ ¬ anointing washing) := by
  have water := a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism washing baptism materialBlessed valid ordinary
  exact ⟨water, ⟨fun meal => ordinary (altar washing meal), fun rite => ordinary (oil washing rite)⟩⟩

/-- IV.23. The Ambrosian example is a second application of the distinction between receiving and blessing. SCTA pl-l4d23c4-d1e143. -/
theorem the_example_of_a_subsequent_marriage_separates_repeated_contraction_from_the_once_conferred_nuptial_blessing {Union : Type}
    (first later : Union)
    (contracted blessesSpouse : Union → Prop)
    (firstMarriage : contracted first)
    (laterMarriage : contracted later)
    (initialBlessing : blessesSpouse first)
    (subsequent : ¬ blessesSpouse later) :
    first ≠ later ∧ (contracted first ∧ contracted later) ∧ ¬ (∀ u, contracted u → blessesSpouse u) := by
  exact ⟨fun eqn => subsequent (eqn ▸ initialBlessing), ⟨firstMarriage, laterMarriage⟩, fun every => subsequent (every later laterMarriage)⟩

/-- IV.23. The author resolves the maxim under each of the two referents. SCTA pl-l4d23c4-d1e137, pl-l4d23c4-d1e149. -/
theorem nonrepetition_of_the_consecration_and_repeatability_of_reception_give_different_extensions_to_the_same_maxim {Rite : Type}
    (baptism sick : Rite)
    (repeatReception repeatConsecration : Rite → Prop)
    (noReblessing : ∀ r, ¬ repeatConsecration r)
    (baptismal : ¬ repeatReception baptism)
    (practice : repeatReception sick) :
    (¬ repeatConsecration sick ∧ repeatReception sick) ∧ (¬ repeatReception baptism ∧ ¬ (∀ r, ¬ repeatReception r)) := by
  exact ⟨⟨noReblessing sick, practice⟩, ⟨baptismal, fun general => general sick practice⟩⟩

/-- IV.23. The objector invokes the single reception of known rites, without giving a rule that classifies anointing with them. Two assignments agreeing on the examples test the inference. SCTA pl-l4d23c4-d1e115. -/
theorem the_unrepeatability_of_baptism_and_orders_does_not_determine_whether_anointing_may_be_repeated {Rite : Type}
    (baptism orders anointing : Rite)
    (first : anointing ≠ baptism)
    (second : anointing ≠ orders) :
    ∃ (permittedA permittedB : Rite → Prop), (¬ permittedA baptism ∧ ¬ permittedB baptism) ∧ (¬ permittedA orders ∧ ¬ permittedB orders) ∧ permittedA anointing ∧ ¬ permittedB anointing := by
  refine ⟨fun r => r = anointing, fun _ => False, ?_⟩
  exact ⟨⟨fun h => first h.symm, fun h => h⟩, ⟨fun h => second h.symm, fun h => h⟩, rfl, fun h => h⟩

/-- IV.22. Both accounts of the saving role distinguished in IV.14 are compatible with the first school’s denial that the exterior sign produces its own interior referent. SCTA pl-l4d22c2-d1e115, pl-l4d22c2-d1e118, pl-l4d22c2-d1e121. -/
theorem the_first_account_of_penance_keeps_common_saving_reference_distinct_from_the_production_of_contrition_by_its_sign {Aspect : Type}
    (inward outward baptism : Aspect)
    (virtue sacramental saves justifies : Aspect → Prop)
    (signifies produces : Aspect → Aspect → Prop)
    (mental : virtue inward)
    (outwardSign : sacramental outward)
    (washing : sacramental baptism ∧ ¬ virtue baptism)
    (both : ∀ x, (x = inward ∨ x = outward) → saves x ∧ justifies x)
    (signification : signifies outward inward)
    (manifestation : produces inward outward)
    (noConverse : ¬ produces outward inward) :
    (saves inward ∧ saves outward) ∧ (signifies outward inward ∧ produces inward outward) ∧ ¬ (∀ a b, signifies a b → produces a b) := by
  have ends := a_virtuous_inward_act_and_an_outward_sacramental_sign_can_share_a_saving_end_in_distinct_respects inward outward baptism virtue sacramental saves justifies mental outwardSign washing both
  have order := an_outward_sign_caused_by_inward_contrition_fails_the_unrestricted_efficacy_claim outward inward signifies produces signification manifestation noConverse
  exact ⟨⟨ends.1.2.1, ends.2.1.2.1⟩, order⟩

/-- IV.23. Episcopal consecration concerns the preparation of the oil. James tells the sick person to call the presbyters to pray and anoint. The two offices do not require the same individual. SCTA pl-l4d23c1-d1e115, pl-l4d23c2-d1e140. -/
theorem consecrating_the_oil_and_anointing_the_sick_are_distinct_offices_in_the_account_supported_by_james {Minister Oil : Type}
    (bishop presbyter : Minister)
    (oil : Oil)
    (consecrates applies : Minister → Oil → Prop)
    (isBishop : Minister → Prop)
    (blessing : consecrates bishop oil)
    (episcopal : ∀ m substance, consecrates m substance → isBishop m)
    (administration : applies presbyter oil)
    (distinctOffice : ¬ isBishop presbyter) :
    (isBishop bishop ∧ bishop ≠ presbyter) ∧ (applies presbyter oil ∧ ¬ consecrates presbyter oil) ∧ ¬ (∀ m substance, applies m substance → consecrates m substance) := by
  have office := episcopal bishop oil blessing
  have separate : ¬ consecrates presbyter oil := fun h => distinctOffice (episcopal presbyter oil h)
  exact ⟨⟨office, fun same => distinctOffice (same ▸ office)⟩, ⟨administration, separate⟩, fun transfer => separate (transfer presbyter oil administration)⟩

/-- IV.23. The fuller two-part reading connects the oil with conscience and balsam with reputation. Hugh distinguishes inward peace with God from the outward example to a neighbor. Magister Sententiarum IV.23 c.2, independently paralleled in Hugh II.15.1. -/
theorem the_two_ingredients_of_chrism_can_signify_inward_conscience_and_good_repute_toward_ones_neighbor {Ingredient Good : Type}
    (oil balsam : Ingredient)
    (conscience reputation : Good)
    (meaning : Ingredient → Good)
    (inward outward : Good → Prop)
    (first : meaning oil = conscience)
    (second : meaning balsam = reputation)
    (internal : inward conscience)
    (publicGood : outward reputation)
    (different : conscience ≠ reputation) :
    (inward (meaning oil) ∧ outward (meaning balsam)) ∧ oil ≠ balsam ∧ ¬ (∀ x y, meaning x = meaning y) := by
  have distinct : meaning oil ≠ meaning balsam := fun eq => different (first.symm.trans (eq.trans second))
  exact ⟨⟨first.symm ▸ internal, second.symm ▸ publicGood⟩, (fun eq => distinct (congrArg meaning eq)), fun univ => distinct (univ oil balsam)⟩

/-- IV.23. The anointing attached to baptism and the oil of the sick belong to different uses in the enumeration. Their common material cannot identify the two actions. SCTA pl-l4d23c2-d1e118, pl-l4d23c2-d1e124. -/
theorem anointing_at_baptism_and_anointing_the_sick_are_distinguishable_even_where_both_employ_oil {Rite End : Type}
    (baptismal sick : Rite)
    (reception healing : End)
    (endOf : Rite → End)
    (usesOil : Rite → Prop)
    (shared : usesOil baptismal ∧ usesOil sick)
    (first : endOf baptismal = reception)
    (second : endOf sick = healing)
    (distinctEnds : reception ≠ healing) :
    (usesOil baptismal ∧ usesOil sick) ∧ baptismal ≠ sick ∧ ¬ (∀ x y, usesOil x → usesOil y → endOf x = endOf y) := by
  have unequal : endOf baptismal ≠ endOf sick := fun eq => distinctEnds (first.symm.trans (eq.trans second))
  exact ⟨shared, (fun eq => unequal (congrArg endOf eq)), fun infer => unequal (infer baptismal sick shared.1 shared.2)⟩

/-- IV.23. Lombard adduces James on prayer and anointing as the apostolic testimony for saying that the rite was instituted by the apostles. The cited instruction and the interpretation of its force are distinct premises. SCTA pl-l4d23c2-d1e134, pl-l4d23c2-d1e140. -/
theorem james_prescription_of_prayer_and_anointing_is_the_apostolic_testimony_on_which_lombard_assigns_the_rite_to_the_apostles {Witness Rite : Type}
    (james : Witness)
    (rite : Rite)
    (apostolic : Witness → Prop)
    (directsPrayer directsAnointing : Witness → Rite → Prop)
    (apostolicallyTaught attributedInstitution : Rite → Prop)
    (witness : apostolic james)
    (prayer : directsPrayer james rite)
    (anointing : directsAnointing james rite)
    (testimony : ∀ w r, apostolic w → directsPrayer w r → directsAnointing w r → apostolicallyTaught r)
    (reading : ∀ r, apostolicallyTaught r → attributedInstitution r) :
    (apostolicallyTaught rite ∧ attributedInstitution rite) ∧ (∃ w, apostolic w ∧ directsPrayer w rite ∧ directsAnointing w rite) := by
  have teaching := testimony james rite witness prayer anointing
  exact ⟨⟨teaching, reading rite teaching⟩, ⟨james, witness, prayer, anointing⟩⟩

/-- IV.23. Lombard predicates danger and culpability of omission through contempt or negligence. An omission without either ground does not satisfy this particular condition. SCTA pl-l4d23c2-d1e155. -/
theorem a_warning_about_omission_through_negligence_or_contempt_requires_the_specified_fault_in_the_omission {Case : Type}
    (negligent unavoidable : Case)
    (omits neglect contempt condemnedByWarning : Case → Prop)
    (one : omits negligent ∧ neglect negligent)
    (other : omits unavoidable ∧ ¬ neglect unavoidable ∧ ¬ contempt unavoidable)
    (scope : ∀ x, condemnedByWarning x ↔ omits x ∧ (contempt x ∨ neglect x)) :
    (condemnedByWarning negligent ∧ ¬ condemnedByWarning unavoidable) ∧ ¬ (∀ x, omits x → condemnedByWarning x) := by
  have warning := (scope negligent).2 ⟨one.1, Or.inr one.2⟩
  have uncharged : ¬ condemnedByWarning unavoidable := fun h => ((scope unavoidable).1 h).2.elim other.2.2 other.2.1
  exact ⟨⟨warning, uncharged⟩, fun all => uncharged (all unavoidable other.1)⟩

/-- IV.23. The same chrism is applied at the crown by a priest and at the forehead by a bishop. The second class of anointing is described separately, so a common mixture does not fix the kind of administration. SCTA pl-l4d23c2-d1e112, pl-l4d23c2-d1e118. -/
theorem the_same_chrism_can_be_applied_to_two_different_sites_while_other_blessed_oil_lacks_its_composition {Rite Oil Site : Type}
    (crownRite foreheadRite : Rite)
    (mixture plain : Oil)
    (crown forehead : Site)
    (oil : Rite → Oil)
    (site : Rite → Site)
    (blessed containsBalsam chrism : Oil → Prop)
    (first : oil crownRite = mixture ∧ site crownRite = crown)
    (second : oil foreheadRite = mixture ∧ site foreheadRite = forehead)
    (places : crown ≠ forehead)
    (consecration : blessed plain)
    (composition : ¬ containsBalsam plain)
    (criterion : ∀ substance, chrism substance → containsBalsam substance) :
    (oil crownRite = oil foreheadRite ∧ crownRite ≠ foreheadRite) ∧ (blessed plain ∧ ¬ chrism plain) ∧ ¬ (∀ substance, blessed substance → chrism substance) := by
  have roles : crownRite ≠ foreheadRite := fun h => places (first.2.symm.trans ((congrArg site h).trans second.2))
  have material := blessing_oil_for_anointing_does_not_alone_make_it_chrism plain blessed containsBalsam chrism consecration composition criterion
  exact ⟨⟨first.1.trans second.1.symm, roles⟩, ⟨material.1, material.2.1⟩, material.2.2⟩

/-- IV.22. The opening recalls the earlier penitent who intended confession. The duty that becomes exercisable at a later occasion makes contempt a new offense without cancelling the earlier fact of pardon. SCTA pl-l4d22c1-d1e115. -/
theorem later_contempt_of_the_available_confession_adds_a_fault_to_the_person_who_was_truly_pardoned {Stage : Type}
    (turn occasion : Stage)
    (contrite intends available uttered forgiven obliged baptized refuses newlyAtFault : Stage → Prop)
    (inward : contrite turn)
    (purpose : intends turn)
    (beforeSpeech : ¬ uttered turn)
    (mercy : ∀ t, contrite t → intends t → forgiven t)
    (later : available occasion)
    (precept : ∀ t, available t → obliged t)
    (received : baptized turn)
    (contempt : refuses occasion)
    (breach : ∀ t, obliged t → refuses t → newlyAtFault t)
    (chronology : turn ≠ occasion) :
    (forgiven turn ∧ ¬ uttered turn) ∧ (obliged occasion ∧ newlyAtFault occasion) ∧ ¬ (∀ x y, x ≠ y → newlyAtFault y → ¬ forgiven x) := by
  have order := a_baptized_penitent_can_receive_inward_pardon_before_the_spoken_confession_still_required_later turn occasion contrite intends available uttered forgiven obliged baptized inward purpose beforeSpeech mercy later precept received
  have newFault := breach occasion order.2.1 contempt
  exact ⟨order.1.2,⟨order.2.1,newFault⟩,fun rule => rule turn occasion chronology newFault order.1.2.1⟩

/-- IV.22. Ambrosiaster on Ephesians 4:32 gives the greater-to-lesser ground of a duty among servants before the warning preserved both in the Sentences and in the Pauline gloss. SCTA pl-l4d22c1-d1e125. -/
theorem the_fathers_mercy_through_the_son_grounds_a_duty_between_fellow_servants_and_refusal_breaches_that_duty {Person : Type}
    (servant fellow : Person)
    (pardonedThroughSon : Person → Prop)
    (fellowServants injured owesMercy grantsMercy defiesCommand : Person → Person → Prop)
    (divineExample : pardonedThroughSon servant)
    (station : fellowServants servant fellow)
    (injury : injured fellow servant)
    (imitation : ∀ x y, pardonedThroughSon x → fellowServants x y → injured y x → owesMercy x y)
    (refusal : ¬ grantsMercy servant fellow)
    (contempt : ∀ x y, owesMercy x y → ¬ grantsMercy x y → defiesCommand x y) :
    (owesMercy servant fellow ∧ defiesCommand servant fellow) ∧ ¬ (∀ x y, pardonedThroughSon x → fellowServants x y → grantsMercy x y) := by
  have duty := imitation servant fellow divineExample station injury
  exact ⟨⟨duty,contempt servant fellow duty refusal⟩,fun all => refusal (all servant fellow divineExample station)⟩

/-- IV.22. Gregory gives two arguments in succession, one about reconciliation before a gift is accepted and the other about the debt recalled from the unforgiving servant. SCTA pl-l4d22c1-d1e142. -/
theorem gregorys_altar_argument_and_his_argument_from_the_two_debts_use_distinct_gospel_premises {Debt Offering : Type}
    (debt : Debt)
    (gift : Offering)
    (presented accepted discordPersists : Offering → Prop)
    (forgiven recalled : Debt → Prop)
    (refusal : Prop)
    (oblation : presented gift)
    (discord : discordPersists gift)
    (altar : ∀ g, accepted g → ¬ discordPersists g)
    (former : forgiven debt)
    (unmerciful : refusal)
    (parable : ∀ d, forgiven d → refusal → recalled d) :
    (presented gift ∧ ¬ accepted gift) ∧ (∃ d, forgiven d ∧ recalled d) ∧ ¬ (∀ g, presented g → accepted g) := by
  have bill := the_unmerciful_servant_is_an_argument_for_return_of_the_forgiven_debt_on_the_first_reading debt forgiven recalled refusal former unmerciful parable
  have declined : ¬ accepted gift := fun yes => altar gift yes discord
  exact ⟨⟨oblation,declined⟩,bill.1,fun all => declined (all gift oblation)⟩

/-- IV.22. Augustine argues from the words of both the fellow servant and the narrator to an unpaid obligation already present when the principal debtor obtained pardon. SCTA pl-l4d22c1-d1e188. -/
theorem the_fellow_servants_request_for_more_time_presupposes_an_outstanding_loan_in_augustines_reading {Debt Stage : Type}
    (hundred : Debt)
    (audience encounter : Stage)
    (outstanding cancelledEarlier asksForTime : Debt → Stage → Prop)
    (plea : asksForTime hundred encounter)
    (request : ∀ x t, asksForTime x t → outstanding x t)
    (narrative : ∀ x, outstanding x encounter → outstanding x audience)
    (effect : ∀ x t, cancelledEarlier x t → ¬ outstanding x t) :
    (outstanding hundred audience ∧ outstanding hundred encounter) ∧ (¬ cancelledEarlier hundred audience ∧ ¬ cancelledEarlier hundred encounter) := by
  have whenAsked := request hundred encounter plea
  have already := narrative hundred whenAsked
  exact ⟨⟨already,whenAsked⟩,⟨fun h => effect hundred audience h already,fun h => effect hundred encounter h whenAsked⟩⟩

/-- IV.22. Augustine offers opponents either continued guilt or instant remission followed by return under hatred. In either case a remedy is still needed, and the received baptism is retained. SCTA pl-l4d22c1-d1e188. -/
theorem the_two_explanations_of_baptism_in_an_unreconciled_recipient_both_call_for_correction {Deed Stage : Type}
    (priorDeed : Deed)
    (instant subsequent : Stage)
    (inPast : Deed → Prop)
    (remitted chargeable : Deed → Stage → Prop)
    (needsCorrection wouldRebaptize retainsRite : Stage → Prop)
    (pastDeed : inPast priorDeed)
    (alternatives : chargeable priorDeed subsequent ∨ (∀ x, inPast x → remitted x instant))
    (pardon : ∀ x t, remitted x t → ¬ chargeable x t)
    (returnUnderHatred : ∀ x, remitted x instant → chargeable x subsequent)
    (remedy : ∀ x t, chargeable x t → needsCorrection t)
    (valid : retainsRite subsequent)
    (oneRite : ∀ t, retainsRite t → ¬ wouldRebaptize t) :
    (chargeable priorDeed subsequent ∧ needsCorrection subsequent) ∧ (retainsRite subsequent ∧ ¬ wouldRebaptize subsequent) := by
  have later : chargeable priorDeed subsequent := by
    rcases alternatives with persists | breadth
    · exact persists
    · have returned := on_the_instantaneous_pardon_hypothesis_an_old_debt_can_be_counted_again_after_the_rite priorDeed instant subsequent inPast remitted chargeable pastDeed breadth pardon returnUnderHatred
      exact returned.1.2.2
  exact ⟨⟨later,remedy priorDeed subsequent later⟩,valid,oneRite subsequent valid⟩

/-- IV.22. The gratitude required for each remission can coexist with remembering each deed precisely to avoid doing it again. SCTA pl-l4d22c1-d1e209. -/
theorem each_pardon_gives_a_reason_for_gratitude_even_when_the_corresponding_deed_is_recalled_to_avoid_it {Deed Benefit : Type}
    (first second : Deed)
    (benefit : Deed → Benefit)
    (remitted rememberedForCaution : Deed → Prop)
    (gratitudeDue : Benefit → Prop)
    (both : remitted first ∧ remitted second)
    (distinct : first ≠ second)
    (correspondence : ∀ x y, remitted x → remitted y → benefit x = benefit y → x = y)
    (caution : ∀ x, remitted x → rememberedForCaution x)
    (thanks : ∀ x, remitted x → gratitudeDue (benefit x)) :
    (benefit first ≠ benefit second ∧ gratitudeDue (benefit first) ∧ gratitudeDue (benefit second)) ∧ (rememberedForCaution first ∧ rememberedForCaution second) := by
  have giftsDiffer : benefit first ≠ benefit second := fun same => distinct (correspondence first second both.1 both.2 same)
  exact ⟨⟨giftsDiffer,thanks first both.1,thanks second both.2⟩,caution first both.1,caution second both.2⟩

end Lombard
