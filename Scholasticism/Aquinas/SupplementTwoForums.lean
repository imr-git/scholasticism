import Scholasticism.Aquinas.SupplementGroundsForCensure

namespace Aquinas.Supplement

/-- ST Suppl. 22.1. Every priest has the keys (objection 1). -/
theorem a_universal_priestly_key_yields_universal_power_to_censure_only_if_the_two_keys_are_identified
    (E : Type)
    (priest : E)
    (hasOrderKey canCensure : E → Prop)
    (order : hasOrderKey priest)
    (undifferentiatedKeys : ∀ x, hasOrderKey x → canCensure x)
    : canCensure priest := undifferentiatedKeys priest order

/-- ST Suppl. 22.1. The greater dignity of penance (objection 2). -/
theorem the_higher_dignity_of_one_forum_would_confer_competence_in_another_only_with_a_cross_forum_rule
    (E F : Type)
    (priest : E)
    (parishioner : F)
    (canHearConfession canCensure : E → F → Prop)
    (penitential : canHearConfession priest parishioner)
    (supposedInference : ∀ x y, canHearConfession x y → canCensure x y)
    : canCensure priest parishioner := supposedInference priest parishioner penitential

/-- ST Suppl. 22.1. A remedy that requires restraint (contrary argument 1). -/
theorem a_measure_reserved_on_account_of_risk_is_not_entrusted_to_every_priest
    (E : Type)
    (ordinary : E)
    (qualifiedForReservedMeasure priest : E → Prop)
    (ordinaryOffice : priest ordinary)
    (outsideReservation : ¬ qualifiedForReservedMeasure ordinary)
    : ¬ (∀ x, priest x → qualifiedForReservedMeasure x) := fun h => outsideReservation (h ordinary ordinaryOffice)

/-- ST Suppl. 22.1. A derivative use of the name key (reply 1). -/
theorem an_external_judge_can_hold_the_jurisdictional_key_while_an_ordinary_priest_has_the_key_of_order
    (E : Type)
    (ordinary judge : E)
    (hasOrderKey hasJudicialKey : E → Prop)
    (ordination : hasOrderKey ordinary)
    (noTribunal : ¬ hasJudicialKey ordinary)
    (externalOffice : hasJudicialKey judge)
    : ¬ (∀ x, hasOrderKey x → hasJudicialKey x) ∧ hasJudicialKey judge := ⟨fun h => noTribunal (h ordinary ordination), externalOffice⟩

/-- ST Suppl. 22.1. A suit between persons (reply 2). -/
theorem a_parish_priests_right_to_hear_a_penitent_does_not_entail_jurisdiction_to_hear_a_contentious_suit
    (E F : Type)
    (parishPriest : E)
    (parishioner : F)
    (canHearConfession canHearSuit mayCensure : E → F → Prop)
    (careOfSouls : canHearConfession parishPriest parishioner)
    (judicialLimit : ¬ canHearSuit parishPriest parishioner)
    (condition : ∀ x p, mayCensure x p → canHearSuit x p)
    : canHearConfession parishPriest parishioner ∧ ¬ mayCensure parishPriest parishioner := ⟨careOfSouls, fun h => judicialLimit (condition parishPriest parishioner h)⟩

/-- ST Suppl. 22.2. A different inference from the same word (objection 1). -/
theorem a_nonpriest_is_excluded_from_censure_if_every_censure_requires_the_key_of_order
    (E : Type)
    (layJudge : E)
    (hasKeyOfOrder canCensure : E → Prop)
    (noOrder : ¬ hasKeyOfOrder layJudge)
    (undifferentiated : ∀ x, canCensure x → hasKeyOfOrder x)
    : ¬ canCensure layJudge := fun h => noOrder (undifferentiated layJudge h)

/-- ST Suppl. 22.2. Does the more demanding act contain the less? (objection 2). -/
theorem inability_to_absolve_in_conscience_excludes_public_censure_only_if_the_two_competences_are_nested
    (E : Type)
    (judge : E)
    (absolvesInConscience mayCensure : E → Prop)
    (nonpriest : ¬ absolvesInConscience judge)
    (nesting : ∀ x, mayCensure x → absolvesInConscience x)
    : ¬ mayCensure judge := fun h => nonpriest (nesting judge h)

/-- ST Suppl. 22.2. Archdeacons, legates and bishops-elect (contrary argument 1). -/
theorem a_nonordained_judicial_officer_who_censures_refutes_priestly_exclusivity_in_the_external_forum
    (E : Type)
    (officer : E)
    (priest mayCensure : E → Prop)
    (historicalCase : mayCensure officer)
    (notOrdained : ¬ priest officer)
    : ¬ (∀ x, mayCensure x → priest x) := fun h => notOrdained (h officer historicalCase)

/-- ST Suppl. 22.2. Possession of the judicial key (reply 1). -/
theorem absence_of_the_key_of_order_is_compatible_with_the_judicial_key_of_a_nonpriest
    (E : Type)
    (officer : E)
    (hasOrderKey hasJudicialKey : E → Prop)
    (ordinationAbsent : ¬ hasOrderKey officer)
    (jurisdictionPresent : hasJudicialKey officer)
    : ¬ (∀ x, hasJudicialKey x → hasOrderKey x) := fun h => ordinationAbsent (h officer jurisdictionPresent)

/-- ST Suppl. 22.2. Two directions of excess (reply 2). -/
theorem the_two_forums_are_incomparable_in_their_sets_of_authorized_agents
    (E : Type)
    (pastor judge : E)
    (mayAbsolve mayCensure : E → Prop)
    (firstWitness : mayAbsolve pastor ∧ ¬ mayCensure pastor)
    (secondWitness : mayCensure judge ∧ ¬ mayAbsolve judge)
    : ¬ (∀ x, mayAbsolve x → mayCensure x) ∧ ¬ (∀ x, mayCensure x → mayAbsolve x) := ⟨fun h => firstWitness.2 (h pastor firstWitness.1), fun h => secondWitness.2 (h judge secondWitness.1)⟩

/-- ST Suppl. 22.3. What survives without a fresh appointment (objection 1). -/
theorem retention_of_jurisdiction_after_censure_entails_present_exercise_only_if_possession_alone_suffices
    (E : Type)
    (censured : E)
    (retainsJurisdiction mayExercise : E → Prop)
    (noFreshAppointment : retainsJurisdiction censured)
    (proposedEfficacy : ∀ x, retainsJurisdiction x → mayExercise x)
    : mayExercise censured := proposedEfficacy censured noFreshAppointment

/-- ST Suppl. 22.3. Can a lesser act follow from a greater? (objection 2). -/
theorem continued_capacity_to_consecrate_can_prove_capacity_to_censure_only_if_the_powers_share_their_conditions
    (E : Type)
    (censured : E)
    (canConsecrate canCensure : E → Prop)
    (character : canConsecrate censured)
    (hierarchyRule : ∀ x, canConsecrate x → canCensure x)
    : canCensure censured := hierarchyRule censured character

/-- ST Suppl. 22.3. An image of being bound (contrary argument 1). -/
theorem the_image_of_a_bound_person_excludes_further_binding_under_the_proposed_spiritual_analogy
    (E : Type)
    (censured : E)
    (bound canBindOthers : E → Prop)
    (spiritualBond : bound censured)
    (comparison : ∀ x, bound x → ¬ canBindOthers x)
    : ¬ canBindOthers censured := comparison censured spiritualBond

/-- ST Suppl. 22.3. A retained title and an impeded use (reply 1). -/
theorem jurisdiction_retained_without_its_use_is_a_counterexample_to_unrestricted_exercise_from_office
    (E : Type)
    (holder : E)
    (retainsJurisdiction hasUse : E → Prop)
    (titleRemains : retainsJurisdiction holder)
    (useSuspended : ¬ hasUse holder)
    : ¬ (∀ x, retainsJurisdiction x → hasUse x) := fun h => useSuspended (h holder titleRemains)

/-- ST Suppl. 22.3. Indelibility and suspension (reply 2). -/
theorem character_validity_lawful_exercise_and_jurisdictional_use_can_have_different_values_in_one_person
    (E : Type)
    (priest : E)
    (consecratesValidly mayConsecrate mayCensure : E → Prop)
    (characterEffect : consecratesValidly priest)
    (illicit : ¬ mayConsecrate priest)
    (jurisdictionBlocked : ¬ mayCensure priest)
    : ∃ x, consecratesValidly x ∧ ¬ mayConsecrate x ∧ ¬ mayCensure x := ⟨priest, characterEffect, illicit, jurisdictionBlocked⟩

end Aquinas.Supplement
