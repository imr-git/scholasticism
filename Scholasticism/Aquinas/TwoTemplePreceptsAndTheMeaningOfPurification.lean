import Scholasticism.Aquinas.TheTimeOfAPreceptAndTheSensesOfASavingName

namespace Aquinas.TwoTemplePreceptsAndTheMeaningOfPurification

/-- III.37.3, arg. 1. The objection reads the Exodus phrase about opening the womb as a necessary physical condition of presentation. It then sets that condition against what it takes as established concerning the virginal birth. -/
theorem a_literal_requirement_of_physical_opening_would_exclude_the_child_from_the_firstborn_rule_on_the_articles_premise_of_virginal_integrity
    {P : Type}
    (christ : P)
    (presented physicalOpening : P → Prop)
    (closed : ¬ physicalOpening christ)
    (letter : ∀ p, presented p → physicalOpening p) :
    ¬ presented christ := fun act => closed (letter _ act)

/-- III.37.3, ad 1. The reply interprets the firstborn expression as excluding any prior entry or departure. It allows the source’s assertion of undiminished integrity together with the priority of this birth. The deduction isolates this interpretation rather than the additional moral symbolism. -/
theorem priority_of_this_birth_and_retention_of_virginal_integrity_are_different_claims
    {P : Type}
    (child : P)
    (noPriorBirth lawCallsFirst preserved : P → Prop)
    (first : noPriorBirth child)
    (designation : ∀ p, noPriorBirth p → lawCallsFirst p)
    (integrity : preserved child) :
    (lawCallsFirst child ∧ preserved child) ∧ ¬ (∀ p, lawCallsFirst p → ¬ preserved p) := ⟨⟨designation _ first,integrity⟩,fun rule => rule _ (designation _ first) integrity⟩

/-- III.37.3, arg. 2. The objection invokes the humanity’s unbroken presence to God in personal union and interprets a temple presentation as bringing a previously absent thing before him. -/
theorem permanent_presence_in_personal_union_would_exclude_presentation_only_if_presenting_required_preceding_absence
    {P : Type}
    (christ : P)
    (presentAlways presented : P → Prop)
    (union : presentAlways christ)
    (literal : ∀ p, presented p → ¬ presentAlways p) :
    ¬ presented christ := fun act => literal _ act union

/-- III.37.3, ad 2. Aquinas explains the presentation as an example for those who are to present themselves to God. Its instructive purpose can obtain while the person presented is already present to God. -/
theorem a_presentation_made_for_the_instruction_of_others_can_be_fitting_without_a_preceding_absence_of_the_one_presented
    {P : Type}
    (christ : P)
    (presented teachesOthers alwaysPresent : P → Prop)
    (luke : presented christ)
    (lesson : ∀ p, presented p → teachesOthers p)
    (union : alwaysPresent christ) :
    (teachesOthers christ ∧ alwaysPresent christ) ∧ ¬ (∀ p, presented p → ¬ alwaysPresent p) := ⟨⟨lesson _ luke,union⟩,fun rule => rule _ luke union⟩

/-- III.37.3, arg. 3. The objection moves from the primacy of the sacrifice to a prohibition of a legal offering at the presentation. This requires the assumption that a principal sacrificial victim cannot receive that outward observance. -/
theorem a_subordinate_offering_would_be_excluded_only_if_being_the_principal_victim_precluded_every_offering_made_for_that_person
    {P : Type}
    (christ : P)
    (principal offeredFor : P → Prop)
    (truth : principal christ)
    (exclusion : ∀ p, principal p → ¬ offeredFor p) :
    ¬ offeredFor christ := exclusion _ truth

/-- III.37.3, ad 3. The reply invokes Origen against attributing the older law to an enemy of the Gospel’s God. If the Son fulfills the law of his own Father in both cases, the law observed in the temple cannot be the law solely of a different deity. -/
theorem observing_the_law_of_the_figure_can_approve_its_divine_origin_without_setting_up_a_second_principal_sacrifice
    {G : Type}
    (father legislator alien : G)
    (lawOf : G → Prop)
    (identity : legislator = father)
    (institution : lawOf legislator)
    (distinct : father ≠ alien) :
    lawOf father ∧ legislator ≠ alien := ⟨identity ▸ institution,fun eq => distinct (identity.symm.trans eq)⟩

/-- III.37.3, arg. 4. The objector joins the continuing offering of a lamb in Numbers 28 and the title Lamb of God in John 1. Inferring the required presentation offering assumes the preeminent figure always fixes the lawful offering for this case. -/
theorem preferring_the_lamb_as_an_offering_requires_symbolic_affinity_to_determine_which_sacrifice_the_law_asks_of_a_given_household
    {G : Type}
    (lamb : G)
    (chiefFigure requiredHere : G → Prop)
    (numbersAndJohn : chiefFigure lamb)
    (ranking : ∀ g, chiefFigure g → requiredHere g) :
    requiredHere lamb := ranking _ numbersAndJohn

/-- III.37.3, ad 4. Leviticus 12 gives different offerings according to means. Aquinas takes the pair of birds as the prescribed offering for the poor and reads this choice alongside 2 Corinthians 8:9. The distinction in the precept precedes the further interpretations of the birds. -/
theorem the_poor_households_pair_of_birds_is_prescribed_under_a_different_condition_from_the_lamb_and_one_bird
    {P : Type}
    (family : P)
    (canAffordLamb owesLambAndBird owesPair : P → Prop)
    (poverty : ¬ canAffordLamb family)
    (poorRule : ∀ p, ¬ canAffordLamb p → owesPair p)
    (costly : ∀ p, owesLambAndBird p → canAffordLamb p) :
    (owesPair family ∧ ¬ owesLambAndBird family) ∧ ¬ (∀ p, owesPair p → owesLambAndBird p) := by
  have pair := poorRule _ poverty
  have exemption : ¬ owesLambAndBird family := fun duty => poverty (costly _ duty)
  exact ⟨⟨pair,exemption⟩,fun all => exemption (all _ pair)⟩

/-- III.37.3, s. c.. The counterauthority explicitly gives Luke 2 as testimony that the presentation occurred. The named child and temple are an instance of the presentation whose fittingness the article examines. -/
theorem lukes_testimony_furnishes_an_actual_presentation_at_the_temple
    {P L : Type}
    (child : P)
    (temple : L)
    (presentedAt : P → L → Prop)
    (luke : presentedAt child temple) :
    (∃ p, presentedAt p temple) ∧ ¬ (∀ p, ¬ presentedAt p temple) := ⟨⟨child,luke⟩,fun none => none _ luke⟩

/-- III.37.3, co.. The general childbirth offering and the firstborn law have different conditions. The earlier deduction from Jerome about redemption of a firstborn supplies eligibility at the appointed time even without a second child. Luke’s event can then answer to both rules. -/
theorem the_general_offering_and_the_special_claim_on_the_firstborn_can_coincide_before_any_second_child_has_been_born
    {T : Type}
    (visit : T)
    (redeemable firstborn second generalOffering firstbornPresentation : T → Prop)
    (due : redeemable visit)
    (legal : ∀ t, redeemable t → firstborn t)
    (only : ¬ second visit)
    (general : generalOffering visit)
    (particular : ∀ t, firstborn t → firstbornPresentation t) :
    (generalOffering visit ∧ firstbornPresentation visit) ∧ ¬ (∀ t, firstborn t → second t) := by
  have legalFirst := Aquinas.JeromeOnBeforeUntilFirstbornAndBrethren.the_redemption_already_due_for_the_firstborn_cannot_await_the_arrival_of_a_second_child redeemable firstborn second visit due legal only
  exact ⟨⟨general,particular _ legalFirst.1.1⟩,legalFirst.2⟩

/-- III.37.4, arg. 1. The objection treats observance of the purification rule as proof of actual uncleanness. The inference thus needs a premise identifying outward observance and inward or legal need. -/
theorem the_absence_of_impurity_excludes_the_temple_visit_only_if_every_such_visit_is_an_acknowledgment_of_impurity
    {P : Type}
    (mary : P)
    (attends impure : P → Prop)
    (purity : ¬ impure mary)
    (necessity : ∀ p, attends p → impure p) :
    ¬ attends mary := fun visit => purity (necessity _ visit)

/-- III.37.4, ad 1. Aquinas stresses Luke’s according to the law. The end of the allotted days explains the time of observance. It does not of itself imply a need for interior cleansing. -/
theorem fulfilling_the_prescribed_observance_after_the_days_have_elapsed_is_consistent_with_the_absence_of_personal_need
    {P : Type}
    (mary : P)
    (daysComplete observes needsCleansing : P → Prop)
    (time : daysComplete mary)
    (obedience : ∀ p, daysComplete p → observes p)
    (unsoiled : ¬ needsCleansing mary) :
    observes mary ∧ ¬ (∀ p, observes p → needsCleansing p) := ⟨obedience _ time,fun all => unsoiled (all _ (obedience _ time))⟩

/-- III.37.4, arg. 2. The objection cites the condition in Leviticus 12 concerning conception and argues Mary falls outside it. From that exclusion a prohibition of attending follows only if attending requires being personally subject to the rule. -/
theorem the_source_reading_of_the_condition_in_leviticus_can_exclude_legal_obligation_but_not_without_more_a_voluntary_visit
    {P : Type}
    (mary : P)
    (meetsCondition bound attends : P → Prop)
    (virginal : ¬ meetsCondition mary)
    (law : ∀ p, bound p → meetsCondition p)
    (exclusive : ∀ p, attends p → bound p) :
    ¬ bound mary ∧ ¬ attends mary := by
  have free : ¬ bound mary := fun duty => virginal (law _ duty)
  exact ⟨free,fun visit => free (exclusive _ visit)⟩

/-- III.37.4, ad 2. Aquinas reads Moses’ particular condition as exempting Mary. The Gospel’s report of her voluntary observance supplies an actual counterexample to equating compliance with legal liability. -/
theorem an_observance_freely_performed_by_someone_outside_the_condition_of_the_precept_disproves_the_converse_from_compliance_to_obligation
    {P : Type}
    (mary : P)
    (qualifying bound observes : P → Prop)
    (virgin : ¬ qualifying mary)
    (scope : ∀ p, bound p → qualifying p)
    (visit : observes mary) :
    (observes mary ∧ ¬ bound mary) ∧ ¬ (∀ p, observes p → bound p) := by
  have exempt : ¬ bound mary := fun required => virgin (scope _ required)
  have distinction := Aquinas.Tertia.observance_as_an_example_does_not_imply_being_bound_by_a_purification_precept P mary observes bound visit exempt
  exact ⟨⟨visit,exempt⟩,distinction⟩

/-- III.37.4, arg. 3. The objector notes that guilt is cleansed by grace and that the older signs do not confer grace by their own power. It also notes the presence of the author of grace. The inference here concerns remission by the rite itself. -/
theorem an_outward_rite_unable_of_itself_to_confer_grace_cannot_explain_an_interior_remission_if_grace_is_required
    {R : Type}
    (templeRite : R)
    (remitsByOwnPower confersGrace : R → Prop)
    (required : ∀ r, remitsByOwnPower r → confersGrace r)
    (olderSign : ¬ confersGrace templeRite) :
    ¬ remitsByOwnPower templeRite := fun power => olderSign (required _ power)

/-- III.37.4, ad 3. Aquinas explicitly appeals to the Second Part. The removal of a legal impediment suffices for admission to worship while the sign need not confer interior grace by its own power. The article adds that Mary stood in need of neither sort of cleansing. -/
theorem a_cultic_impediment_and_the_guilt_remitted_by_grace_are_two_different_kinds_of_uncleanness
    {R P : Type}
    (rite : R)
    (mary : P)
    (removes admits confers justifies : R → Prop)
    (irregular guilty : P → Prop)
    (cleansing : removes rite)
    (cult : ∀ r, removes r → admits r)
    (limit : ¬ confers rite)
    (efficacy : ∀ r, justifies r → confers r)
    (purity : ¬ irregular mary ∧ ¬ guilty mary) :
    (admits rite ∧ ¬ justifies rite) ∧ ¬ (irregular mary ∨ guilty mary) := by
  have sign := Aquinas.MoralCeremonialObligation.ritual_cleansing_and_the_remission_of_guilt_are_distinct removes admits confers justifies rite cleansing cult limit efficacy
  exact ⟨sign,fun either => either.elim purity.1 purity.2⟩

/-- III.37.4, s. c.. Aquinas names Mary explicitly in citing the completed days of purification. The wording establishes an occasion according to Moses; inferring moral guilt would need a separate premise. Contemporary Greek editions print a plural possessive in Luke 2:22. -/
theorem lukes_purification_occasion_in_aquinass_marian_reading_supports_an_observed_legal_occasion_without_predicating_a_fault
    {P : Type}
    (mary : P)
    (daysComplete legalOccasion guilty : P → Prop)
    (luke : daysComplete mary)
    (moses : ∀ p, daysComplete p → legalOccasion p) :
    legalOccasion mary ∧ (¬ guilty mary → ¬ (∀ p, legalOccasion p → guilty p)) := ⟨moses _ luke,fun pure rule => pure (rule _ (moses _ luke))⟩

end Aquinas.TwoTemplePreceptsAndTheMeaningOfPurification
