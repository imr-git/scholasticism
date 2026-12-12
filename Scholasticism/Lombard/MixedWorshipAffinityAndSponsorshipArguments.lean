import Scholasticism.Lombard.SeparatedSpousesStatusAndVowsArguments
namespace Lombard

/-- IV.39.2, 6–7. Paul’s counsel is evidence for the legitimacy of the existing union. SCTA pl-l4d39c2-d1e124, pl-l4d39c2-d1e135, pl-l4d39c2-d1e157, pl-l4d39c2-d1e169, pl-l4d39c2-d1e184, pl-l4d39c7-d1e112, pl-l4d39c7-d1e124. -/
theorem pauls_counsel_to_remain_supplies_a_witness_to_legitimate_marriage_before_conversion {Union : Type}
    (prior : Union)
    (beforeConversion counseled legitimate : Union → Prop)
    (history : beforeConversion prior)
    (apostle : counseled prior)
    (criterion : ∀ u, counseled u → legitimate u) :
    ∃ u, beforeConversion u ∧ legitimate u := by
  exact ⟨prior, history, criterion prior apostle⟩

/-- IV.39.5. Willing cohabitation defeats the desertion ground; an already ratified bond supplies a separate exclusion. SCTA pl-l4d39c5-d1e118, pl-l4d39c5-d1e121, pl-l4d39c5-d1e137, pl-l4d39c5-d1e155. -/
theorem peaceful_cohabitation_and_departure_after_ratification_exclude_remarriage_on_distinct_grounds {Case : Type}
    (peaceful ratifiedCase : Case)
    (willing deserts exception ratified mayRemarry : Case → Prop)
    (offer : willing peaceful)
    (opposition : ∀ c, willing c → ¬ deserts c)
    (qualification : ∀ c, exception c → deserts c)
    (formerBond : ratified ratifiedCase)
    (departure : deserts ratifiedCase)
    (indissoluble : ∀ c, ratified c → ¬ mayRemarry c) :
    ¬ exception peaceful ∧ deserts ratifiedCase ∧ ¬ mayRemarry ratifiedCase := by
  exact ⟨willing_cohabitation_excludes_desertion_as_this_ground peaceful willing deserts exception offer opposition qualification, departure, indissoluble ratifiedCase formerBond⟩

/-- IV.40.2. Reindexing preserves the full range and gives the same final generation. SCTA pl-l4d40c1-d1e121, pl-l4d40c1-d1e146, pl-l4d40c2-d1e115, pl-l4d40c2-d1e121, pl-l4d40c2-d1e124, pl-l4d40c2-d1e128, pl-l4d40c2-d1e134, pl-l4d40c2-d1e140. -/
theorem including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees
    (degree inclusive : Nat)
    (indexing : inclusive = degree + 1) :
    (degree ≤ 6 ↔ inclusive ≤ 7) ∧ (degree = 6 → inclusive = 7) := by
  constructor
  · omega
  · exact including_the_trunk_reindexes_the_sixth_degree_as_seventh degree inclusive indexing

/-- IV.40.4. Gregory interprets his concession to the English as a special permission. SCTA pl-l4d40c4-d1e115, pl-l4d40c4-d1e127. -/
theorem a_dispensation_for_recent_converts_does_not_generalize_to_every_community {Community : Type}
    (recent established : Community)
    (exempt governedByStrictRule : Community → Prop)
    (concession : exempt recent)
    (normal : governedByStrictRule established)
    (incompatible : ∀ c, governedByStrictRule c → ¬ exempt c) :
    (∃ c, exempt c) ∧ ¬ (∀ c, exempt c) := by
  exact ⟨⟨recent, concession⟩, fun h => incompatible established normal (h established)⟩

/-- IV.41.2. Lombard recalls IV.40.4 to interpret the relation between rigor and dispensation in affinity. SCTA pl-l4d41c1-d1e137, pl-l4d41c1-d1e155, pl-l4d41c2-d1e115, pl-l4d41c2-d1e118, pl-l4d41c2-d1e124, pl-l4d41c2-d1e131. -/
theorem the_example_of_a_special_dispensation_explains_why_penal_rigor_and_relaxation_can_coexist {Case : Type}
    (english stable exceptional ordinaryCase : Case)
    (bloodException strictBlood affinityException strictAffinity : Case → Prop)
    (englishGrant : bloodException english)
    (normalBlood : strictBlood stable)
    (bloodRule : ∀ c, strictBlood c → ¬ bloodException c)
    (affinityGrant : affinityException exceptional)
    (normalAffinity : strictAffinity ordinaryCase)
    (affinityRule : ∀ c, strictAffinity c → ¬ affinityException c) :
    ((∃ c, bloodException c) ∧ ¬ (∀ c, bloodException c)) ∧ ((∃ c, affinityException c) ∧ ¬ (∀ c, affinityException c)) := by
  exact ⟨a_dispensation_for_recent_converts_does_not_generalize_to_every_community english stable bloodException strictBlood englishGrant normalBlood bloodRule, ⟨⟨exceptional, affinityGrant⟩, fun h => affinityRule ordinaryCase normalAffinity (h ordinaryCase)⟩⟩

/-- IV.41.4. Mere accusation does not supply either admitted form of evidence. SCTA pl-l4d41c4-d1e112, pl-l4d41c4-d1e118, pl-l4d41c4-d1e124, pl-l4d41c4-d1e130. -/
theorem judicial_separation_requires_evidence_beyond_an_outsiders_unconfirmed_accusation {Case : Type}
    (accused : Case)
    (confessed swornKinship separateByJudgment : Case → Prop)
    (noAdmission : ¬ confessed accused)
    (noWitness : ¬ swornKinship accused)
    (procedure : ∀ c, separateByJudgment c → confessed c ∨ swornKinship c) :
    ¬ separateByJudgment accused := by
  intro h
  exact (procedure accused h).elim noAdmission noWitness

/-- IV.42.2. Manufacturing a spiritual tie after marrying does not create a preexisting cause for separation. SCTA pl-l4d42c2-d1e130, pl-l4d42c2-d1e143, pl-l4d42c2-d1e146, pl-l4d42c2-d1e158, pl-l4d42c2-d1e164, pl-l4d42c2-d1e173, pl-l4d42c2-d1e176, pl-l4d42c2-d1e183, pl-l4d42c2-d1e189, pl-l4d42c2-d1e192. -/
theorem a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment {Case : Type}
    (existing : Case)
    (aroseLater presentBefore separableForPriorTie : Case → Prop)
    (sequence : aroseLater existing)
    (timeRule : ∀ c, aroseLater c → ¬ presentBefore c)
    (priorRequired : ∀ c, separableForPriorTie c → presentBefore c) :
    ¬ separableForPriorTie existing := by
  intro separation
  exact timeRule existing sequence (priorRequired existing separation)

/-- IV.42.7. The permission following renewed widowhood and the sign required for priestly office are compatible. SCTA pl-l4d42c7-d1e115, pl-l4d42c7-d1e118, pl-l4d42c7-d1e139, pl-l4d42c7-d1e149, pl-l4d42c7-d1e155, pl-l4d42c7-d1e164, pl-l4d42c7-d1e167. -/
theorem renewed_widowhood_and_the_requirement_for_orders_address_distinct_questions {Person : Type}
    (widow : Person)
    (freeAfterDeath twiceMarried mayRemarry singleMarriage eligible : Person → Prop)
    (death : freeAfterDeath widow)
    (history : twiceMarried widow)
    (pauline : ∀ p, freeAfterDeath p → mayRemarry p)
    (distinct : ∀ p, twiceMarried p → ¬ singleMarriage p)
    (signRule : ∀ p, eligible p → singleMarriage p) :
    ¬ (∀ p, twiceMarried p → ¬ mayRemarry p) ∧ ¬ eligible widow := by
  exact ⟨renewed_widowhood_defeats_a_two_marriage_ceiling widow freeAfterDeath twiceMarried mayRemarry death history pauline, fun h => distinct widow history (signRule widow h)⟩

/-- IV.39. Augustine’s sequence of spiritual senses. SCTA pl-l4d39c3-d1e112, pl-l4d39c3-d1e115, pl-l4d39c4-d1e115, pl-l4d39c4-d1e133. -/
theorem the_reported_spiritual_sense_extends_from_idolatry_to_avarice_by_inclusion {Vice : Type}
    (avarice : Vice)
    (idolatrous unfaithful spiritualFornication : Vice → Prop)
    (identification : idolatrous avarice)
    (infidelity : ∀ v, idolatrous v → unfaithful v)
    (reading : ∀ v, unfaithful v → spiritualFornication v) :
    spiritualFornication avarice := by
  exact reading avarice (infidelity avarice identification)

/-- IV.41. A name of kinship and its ground. SCTA pl-l4d41c9-d1e115. -/
theorem a_vulgar_kinship_name_does_not_establish_consanguinity {Relative : Type}
    (inLaw : Relative)
    (calledKin sharesBlood : Relative → Prop)
    (usage : calledKin inLaw)
    (affinity : ¬ sharesBlood inLaw) :
    ¬ (∀ r, calledKin r → sharesBlood r) := by
  exact fun all => affinity (all inLaw usage)

/-- IV.42. Where the two rulings on spiritual kinship diverge. SCTA pl-l4d42c4-d1e112, pl-l4d42c4-d1e115, pl-l4d42c4-d1e121. -/
theorem the_child_born_after_sponsorship_distinguishes_two_reported_scope_rules {Child : Type}
    (later : Child)
    (personallySponsored bornAfter allowedFirst allowedSecond : Child → Prop)
    (notSponsored : ¬ personallySponsored later)
    (subsequent : bornAfter later)
    (limited : ∀ c, ¬ personallySponsored c → allowedFirst c)
    (wider : ∀ c, bornAfter c → ¬ allowedSecond c) :
    allowedFirst later ∧ ¬ allowedSecond later := by
  exact ⟨limited later notSponsored, wider later subsequent⟩

/-- IV.41. Gregory derives continued affinity from the one-flesh union previously contracted. SCTA pl-l4d41c2-d1e137, pl-l4d41c2-d1e152, pl-l4d41c2-d1e158. -/
theorem neither_widowhood_nor_another_marriage_removes_affinity_under_gregorys_rule {Stage : Type}
    (married widowed remarried : Stage)
    (affinity : Stage → Prop)
    (directKinOfFirst : Stage → Prop)
    (prior : directKinOfFirst married)
    (oneFlesh : ∀ s, directKinOfFirst s → affinity s)
    (death : affinity married → affinity widowed)
    (later : affinity widowed → affinity remarried) :
    affinity married ∧ affinity widowed ∧ affinity remarried := by
  have initial := oneFlesh married prior
  have lasting := death initial
  exact ⟨initial, lasting, later lasting⟩

/-- IV.42. Nicholas applies one-flesh reasoning to the successive commatres case. SCTA pl-l4d42c5-d1e115, pl-l4d42c5-d1e118, pl-l4d42c5-d1e146. -/
theorem spiritual_affinity_arising_through_ones_spouse_can_bar_a_subsequent_union {Person : Type}
    (husband wife sponsor : Person)
    (oneFlesh coSponsors mayMarry : Person → Person → Prop)
    (spouses : oneFlesh husband wife)
    (spiritual : coSponsors wife sponsor)
    (extension : ∀ x y z, oneFlesh x y → coSponsors y z → coSponsors x z)
    (impediment : ∀ x y, coSponsors x y → ¬ mayMarry x y) :
    coSponsors husband sponsor ∧ ¬ mayMarry husband sponsor := by
  have relation := extension husband wife sponsor spouses spiritual
  exact ⟨relation, impediment husband sponsor relation⟩

/-- IV.39. Lombard distinguishes the rule for contracting from Paul’s instruction about an already existing marriage. SCTA pl-l4d39c1-d1e118, pl-l4d39c1-d1e152, pl-l4d39c2-d1e115, pl-l4d39c2-d1e124, pl-l4d39c2-d1e135, pl-l4d39c2-d1e157, pl-l4d39c2-d1e184. -/
theorem a_bar_to_contracting_a_new_union_need_not_invalidate_every_existing_mixed_union {Union : Type}
    (prior proposed : Union)
    (mixed alreadyBound willingToDwell mayForm remains : Union → Prop)
    (oldMixed : mixed prior)
    (existing : alreadyBound prior)
    (peace : willingToDwell prior)
    (pauline : ∀ u, mixed u → alreadyBound u → willingToDwell u → remains u)
    (newMixed : mixed proposed)
    (proposal : ¬ alreadyBound proposed)
    (bar : ∀ u, mixed u → ¬ alreadyBound u → ¬ mayForm u) :
    remains prior ∧ ¬ mayForm proposed ∧ prior ≠ proposed := by
  exact ⟨pauline prior oldMixed existing peace, bar proposed newMixed proposal, fun same => proposal (same ▸ existing)⟩

/-- IV.39. Ambrose’s reading contrasts abandonment because of conversion with mutual adherence confirming the prior union. SCTA pl-l4d39c5-d1e137, pl-l4d39c5-d1e155. -/
theorem an_unratified_union_abandoned_on_account_of_faith_differs_from_a_union_confirmed_by_both_conversions {Union : Type}
    (deserted converted : Union)
    (repudiatedForFaith bothBelieve ratified freeToRemarry : Union → Prop)
    (desertion : repudiatedForFaith deserted)
    (unconfirmed : ¬ ratified deserted)
    (pauline : ∀ u, repudiatedForFaith u → ¬ ratified u → freeToRemarry u)
    (conversion : bothBelieve converted)
    (confirming : ∀ u, bothBelieve u → ratified u) :
    freeToRemarry deserted ∧ ratified converted ∧ deserted ≠ converted := by
  have confirmed := confirming converted conversion
  exact ⟨pauline deserted desertion unconfirmed, confirmed, fun h => unconfirmed (h ▸ confirmed)⟩

/-- IV.39. The apparent conflict between Ezra and Paul turns on the circumstances at the time of marriage and their subsequent situation. SCTA pl-l4d39c1-d1e118, pl-l4d39c1-d1e152, pl-l4d39c2-d1e115, pl-l4d39c2-d1e124, pl-l4d39c2-d1e135, pl-l4d39c2-d1e157, pl-l4d39c2-d1e169, pl-l4d39c2-d1e184. -/
theorem ezras_separations_and_pauls_counsel_concern_different_histories_and_different_effects_on_worship {Union : Type}
    (ezra paul : Union)
    (mixedInitially prohibitedAtFormation formedBeforeConversion spouseWilling counseledStay : Union → Prop)
    (first : mixedInitially ezra)
    (prohibition : ∀ u, mixedInitially u → prohibitedAtFormation u)
    (prior : formedBeforeConversion paul ∧ ¬ mixedInitially paul)
    (peace : spouseWilling paul)
    (charity : ∀ u, formedBeforeConversion u → spouseWilling u → counseledStay u) :
    (prohibitedAtFormation ezra ∧ counseledStay paul) ∧ ezra ≠ paul := by
  have counsel := charity paul prior.1 peace
  exact ⟨⟨prohibition ezra first, counsel⟩, fun same => prior.2 (same ▸ first)⟩

/-- IV.39. The appeal to charity concerns expedience for another person and is distinguished from obligation by precept. SCTA pl-l4d39c2-d1e135, pl-l4d39c2-d1e169, pl-l4d39c2-d1e184, pl-l4d39c3-d1e112, pl-l4d39c3-d1e115, pl-l4d39c4-d1e133. -/
theorem charitable_counsel_to_remain_does_not_remove_the_liberty_to_depart_in_the_specified_pauline_case {Union : Type}
    (converted : Union)
    (mayDepart mayStay benefitPossible counseledStay mustStay : Union → Prop)
    (liberty : mayDepart converted)
    (cohabitation : mayStay converted)
    (hope : benefitPossible converted)
    (charity : ∀ u, mayStay u → benefitPossible u → counseledStay u)
    (precept : ∀ u, mustStay u → ¬ mayDepart u) :
    (counseledStay converted ∧ ¬ mustStay converted) ∧ ¬ (∀ u, counseledStay u → mustStay u) := by
  have counsel := charity converted cohabitation hope
  have libertyRemains : ¬ mustStay converted := fun bound => precept converted bound liberty
  exact ⟨⟨counsel, libertyRemains⟩, fun convert => libertyRemains (convert converted counsel)⟩

/-- IV.39. The argument proceeds by inclusion of vices and then distinguishes a demand for wrongdoing from peaceful coexistence. SCTA pl-l4d39c3-d1e112, pl-l4d39c3-d1e115, pl-l4d39c4-d1e115, pl-l4d39c4-d1e124, pl-l4d39c4-d1e133. -/
theorem avarice_falls_under_the_proposed_spiritual_reading_but_the_counsel_of_peaceful_cohabitation_retains_its_qualification {Vice Union : Type}
    (avarice : Vice)
    (idolatrous unfaithful spiritualFornication : Vice → Prop)
    (conditionalUnion : Union)
    (demandsOffense ableToDwellInPeace : Union → Prop)
    (identification : idolatrous avarice)
    (infidelity : ∀ v, idolatrous v → unfaithful v)
    (reading : ∀ v, unfaithful v → spiritualFornication v)
    (condition : demandsOffense conditionalUnion)
    (peace : ∀ u, ableToDwellInPeace u → ¬ demandsOffense u) :
    spiritualFornication avarice ∧ ¬ ableToDwellInPeace conditionalUnion := by
  have interpretation := the_reported_spiritual_sense_extends_from_idolatry_to_avarice_by_inclusion avarice idolatrous unfaithful spiritualFornication identification infidelity reading
  exact ⟨interpretation, fun compliant => peace conditionalUnion compliant condition⟩

/-- IV.39. One objection expressly distinguishes the object remitted at baptism and the marriage which continues. SCTA pl-l4d39c5-d1e121, pl-l4d39c5-d1e131, pl-l4d39c5-d1e137, pl-l4d39c5-d1e155. -/
theorem baptismal_remission_of_faults_does_not_itself_discharge_an_existing_marital_bond {Union : Type}
    (caseInView : Union)
    (baptized forgiven priorBond persists mayRemarry : Union → Prop)
    (converted : baptized caseInView)
    (marriage : priorBond caseInView)
    (remission : ∀ u, baptized u → forgiven u)
    (continuity : ∀ u, baptized u → priorBond u → persists u)
    (exclusion : ∀ u, persists u → ¬ mayRemarry u) :
    (forgiven caseInView ∧ persists caseInView) ∧ ¬ mayRemarry caseInView := by
  have bond := continuity caseInView converted marriage
  exact ⟨⟨remission caseInView converted, bond⟩, exclusion caseInView bond⟩

/-- IV.39. The opponents conflate failure of ratification, a moral reading of the parties’ acts, and absence of a true marriage. SCTA pl-l4d39c6-d1e115, pl-l4d39c6-d1e118, pl-l4d39c6-d1e130, pl-l4d39c7-d1e112, pl-l4d39c7-d1e124. -/
theorem the_dissolubility_of_one_kind_of_marriage_does_not_settle_the_objection_to_its_legitimacy {Union : Type}
    (prior : Union)
    (beforeConversion counseled legitimate ratified : Union → Prop)
    (history : beforeConversion prior)
    (apostle : counseled prior)
    (criterion : ∀ u, counseled u → legitimate u)
    (unratified : ¬ ratified prior) :
    (legitimate prior ∧ ¬ ratified prior) ∧ (∃ u, beforeConversion u ∧ legitimate u) ∧ ¬ (∀ u, legitimate u → ratified u) := by
  have witness := pauls_counsel_to_remain_supplies_a_witness_to_legitimate_marriage_before_conversion prior beforeConversion counseled legitimate history apostle criterion
  have real := criterion prior apostle
  exact ⟨⟨real, unratified⟩, witness, fun required => unratified (required prior real)⟩

/-- IV.39. The author distinguishes a reading about conscience from one about the manner or end of an act. SCTA pl-l4d39c6-d1e115, pl-l4d39c6-d1e118, pl-l4d39c6-d1e130, pl-l4d39c6-d1e137. -/
theorem either_reading_of_romans_can_separate_an_acts_object_from_the_defect_ascribed_to_its_agents_conscience_or_end {Act : Type}
    (action : Act)
    (againstConscience lacksDueEnd deficientMode unlawfulObject : Act → Prop)
    (readings : againstConscience action ∨ lacksDueEnd action)
    (conscience : ∀ a, againstConscience a → deficientMode a)
    (finality : ∀ a, lacksDueEnd a → deficientMode a)
    (object : ¬ unlawfulObject action) :
    deficientMode action ∧ ¬ (∀ a, deficientMode a → unlawfulObject a) := by
  have manner := readings.elim (conscience action) (finality action)
  exact ⟨manner, fun transfer => object (transfer action manner)⟩

/-- Paired collateral generations in IV.40 c.2, starting with the brother and sister
whom Isidore calls the trunk. Each descent counts the next generation on both branches. -/
inductive CollateralGeneration where
  | siblingTrunk
  | descendants (parents : CollateralGeneration)

def degreeExcludingSiblingTrunk : CollateralGeneration → Nat
  | .siblingTrunk => 0
  | .descendants parents => degreeExcludingSiblingTrunk parents + 1

def degreeIncludingSiblingTrunk : CollateralGeneration → Nat
  | .siblingTrunk => 1
  | .descendants parents => degreeIncludingSiblingTrunk parents + 1

/-- IV.40. The two counts advance together at each descent; the initial trunk accounts
for their constant difference. SCTA pl-l4d40c2-d1e115, pl-l4d40c2-d1e121, pl-l4d40c2-d1e124, pl-l4d40c2-d1e128, pl-l4d40c2-d1e134, pl-l4d40c2-d1e140. -/
theorem including_the_sibling_trunk_adds_one_at_each_descent (line : CollateralGeneration) :
    degreeIncludingSiblingTrunk line = degreeExcludingSiblingTrunk line + 1 := by
  induction line with
  | siblingTrunk => rfl
  | descendants parents previous =>
      simp [degreeIncludingSiblingTrunk, degreeExcludingSiblingTrunk, previous]

/-- IV.40. The same successive pairs of relatives lie within the sixth exclusive and
seventh inclusive bounds. SCTA pl-l4d40c2-d1e115, pl-l4d40c2-d1e128, pl-l4d40c2-d1e134, pl-l4d40c2-d1e140. -/
theorem the_prohibited_intervals_agree_for_every_successively_generated_collateral_line
    (line : CollateralGeneration) :
    (degreeExcludingSiblingTrunk line ≤ 6 ↔ degreeIncludingSiblingTrunk line ≤ 7) ∧
    (degreeExcludingSiblingTrunk line = 6 → degreeIncludingSiblingTrunk line = 7) := by
  apply including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees
  exact including_the_sibling_trunk_adds_one_at_each_descent line

/-- IV.40. Lombard reports two different typological rationales after resolving the underlying arithmetic. SCTA pl-l4d40c2-d1e140, pl-l4d40c3-d1e115, pl-l4d40c3-d1e121, pl-l4d40c3-d1e124. -/
theorem isidores_six_ages_and_the_seven_day_interpretation_supply_analogies_for_two_numberings_of_the_same_limit
    (exclusive inclusive : Nat)
    (indexing : inclusive = exclusive + 1)
    (last : exclusive = 6) :
    exclusive = 6 ∧ inclusive = 7 ∧ (exclusive ≤ 6 ↔ inclusive ≤ 7) := by
  have agreement := including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees exclusive inclusive indexing
  exact ⟨last, agreement.2 last, agreement.1⟩

/-- IV.40. Gregory’s subsequent explanation limits the grant by addressees and stage. SCTA pl-l4d40c4-d1e115, pl-l4d40c4-d1e127. -/
theorem gregorys_earlier_concession_to_recent_converts_does_not_determine_the_rule_after_the_same_community_is_established {Stage : Type}
    (first established : Stage)
    (recent granted underOrdinaryRule : Stage → Prop)
    (initial : recent first)
    (pastoral : ∀ s, recent s → granted s)
    (later : underOrdinaryRule established)
    (limit : ∀ s, underOrdinaryRule s → ¬ granted s) :
    (granted first ∧ ¬ granted established) ∧ ¬ (∀ s, granted s) := by
  have special := pastoral first initial
  have scope := a_dispensation_for_recent_converts_does_not_generalize_to_every_community first established granted underOrdinaryRule special later limit
  exact ⟨⟨special, limit established later⟩, scope.2⟩

/-- IV.41. The degrees transfer through the spouse while the ground of affinity remains distinct. SCTA pl-l4d41c1-d1e115, pl-l4d41c1-d1e124, pl-l4d41c1-d1e130, pl-l4d41c1-d1e137, pl-l4d41c1-d1e146, pl-l4d41c1-d1e155. -/
theorem the_one_flesh_affinity_rule_assigns_the_spouses_relatives_the_corresponding_degrees_without_making_them_blood_relatives {Person : Type}
    (sister nephew nieceDescendant : Person)
    (bloodDegreeBySpouse affinityDegree : Person → Nat)
    (transfer : ∀ p, affinityDegree p = bloodDegreeBySpouse p)
    (sibling : bloodDegreeBySpouse sister = 1)
    (child : bloodDegreeBySpouse nephew = 2)
    (grandchild : bloodDegreeBySpouse nieceDescendant = 3) :
    affinityDegree sister = 1 ∧ affinityDegree nephew = 2 ∧ affinityDegree nieceDescendant = 3 := by
  exact ⟨(transfer sister).trans sibling, (transfer nephew).trans child, (transfer nieceDescendant).trans grandchild⟩

/-- IV.41. The reported concessions distinguish degrees and the stage at which the union is considered. SCTA pl-l4d41c2-d1e115, pl-l4d41c2-d1e118, pl-l4d41c2-d1e124, pl-l4d41c2-d1e131. -/
theorem permission_to_form_a_fifth_degree_union_and_toleration_of_an_existing_fourth_degree_union_are_different_dispositions {Stage : Type}
    (proposedFifth existingFourth proposedThird : Stage)
    (number : Stage → Nat)
    (contracted mayContract remains : Stage → Prop)
    (fifth : number proposedFifth = 5)
    (fourth : number existingFourth = 4 ∧ contracted existingFourth)
    (third : number proposedThird = 3)
    (formation : ∀ s, number s = 5 → mayContract s)
    (retention : ∀ s, number s = 4 → contracted s → remains s)
    (bar : ∀ s, number s = 3 → ¬ mayContract s) :
    mayContract proposedFifth ∧ remains existingFourth ∧ ¬ mayContract proposedThird := by
  exact ⟨formation proposedFifth fifth, retention existingFourth fourth.1 fourth.2, bar proposedThird third⟩

/-- IV.41. Lombard adds a distinct transmission premise to the persistence of the widow’s prior affinity. SCTA pl-l4d41c2-d1e137, pl-l4d41c2-d1e152, pl-l4d41c2-d1e158. -/
theorem the_child_of_the_second_marriage_is_related_to_the_first_husbands_kin_through_the_mother_in_the_cited_account {Stage : Type}
    (married widowed remarried : Stage)
    (affinity directKinOfFirst childRelated : Stage → Prop)
    (prior : directKinOfFirst married)
    (oneFlesh : ∀ s, directKinOfFirst s → affinity s)
    (death : affinity married → affinity widowed)
    (later : affinity widowed → affinity remarried)
    (maternalLink : ∀ s, affinity s → childRelated s) :
    affinity remarried ∧ childRelated remarried := by
  have stages := neither_widowhood_nor_another_marriage_removes_affinity_under_gregorys_rule married widowed remarried affinity directKinOfFirst prior oneFlesh death later
  exact ⟨stages.2.2, maternalLink remarried stages.2.2⟩

/-- IV.41. The first disputed position distinguishes excuse, putative recognition and the qualification for true marriage. SCTA pl-l4d41c3-d1e118, pl-l4d41c3-d1e121, pl-l4d41c3-d1e125, pl-l4d41c4-d1e130. -/
theorem an_ecclesially_celebrated_good_faith_union_and_the_legitimacy_of_its_children_can_be_affirmed_under_the_school_that_denies_a_true_marriage {Union : Type}
    (caseInView : Union)
    (eligible trueMarriage goodFaith publicRite putative childrenLegitimate : Union → Prop)
    (impediment : ¬ eligible caseInView)
    (necessary : ∀ u, trueMarriage u → eligible u)
    (faith : goodFaith caseInView)
    (rite : publicRite caseInView)
    (recognition : ∀ u, goodFaith u → publicRite u → putative u)
    (children : ∀ u, putative u → childrenLegitimate u) :
    (¬ trueMarriage caseInView ∧ putative caseInView) ∧ childrenLegitimate caseInView := by
  have considered := recognition caseInView faith rite
  exact ⟨⟨fun genuine => impediment (necessary caseInView genuine), considered⟩, children caseInView considered⟩

/-- IV.41. The alternative evidence routes include additional safeguards for the substitute witness. SCTA pl-l4d41c4-d1e112, pl-l4d41c4-d1e118, pl-l4d41c4-d1e124, pl-l4d41c4-d1e130. -/
theorem urban_distinguishes_proof_by_recognized_witnesses_admission_and_inquiry_when_close_relatives_are_missing {Case : Type}
    (caseInView : Case)
    (partyAdmission swornKin reputableInformedElders missingKin authorizedFinding : Case → Prop)
    (alternatives : partyAdmission caseInView ∨ swornKin caseInView ∨ (missingKin caseInView ∧ reputableInformedElders caseInView))
    (admission : ∀ c, partyAdmission c → authorizedFinding c)
    (kinRule : ∀ c, swornKin c → authorizedFinding c)
    (substitution : ∀ c, missingKin c → reputableInformedElders c → authorizedFinding c) :
    authorizedFinding caseInView := by
  rcases alternatives with accepted | kin | substitute
  · exact admission caseInView accepted
  · exact kinRule caseInView kin
  · exact substitution caseInView substitute.1 substitute.2

/-- IV.42. Symmachus and Sylvester compare the spiritual relation arising in penance with baptismal parenthood. SCTA pl-l4d42c1-d1e118, pl-l4d42c2-d1e115, pl-l4d42c2-d1e121, pl-l4d42c3-d1e115. -/
theorem different_rites_can_ground_spiritual_parenthood_without_requiring_descent_by_blood {Person : Type}
    (priest sponsor penitent child : Person)
    (receivesPenance sponsors parent spirituallyBarred : Person → Person → Prop)
    (confession : receivesPenance priest penitent)
    (washing : sponsors sponsor child)
    (penitential : ∀ a b, receivesPenance a b → parent a b)
    (baptismal : ∀ a b, sponsors a b → parent a b)
    (rule : ∀ a b, parent a b → spirituallyBarred a b) :
    (parent priest penitent ∧ spirituallyBarred priest penitent) ∧ (parent sponsor child ∧ spirituallyBarred sponsor child) := by
  have former := penitential priest penitent confession
  have latter := baptismal sponsor child washing
  exact ⟨⟨former, rule priest penitent former⟩, latter, rule sponsor child latter⟩

/-- IV.42. John condemns the proposed separation of Stephen and his spouse, while other canons impose penance for deliberate manipulation. SCTA pl-l4d42c2-d1e130, pl-l4d42c2-d1e143, pl-l4d42c2-d1e146, pl-l4d42c2-d1e158, pl-l4d42c2-d1e164, pl-l4d42c2-d1e173, pl-l4d42c2-d1e176, pl-l4d42c2-d1e183, pl-l4d42c2-d1e189, pl-l4d42c2-d1e192. -/
theorem a_fraudulent_attempt_to_break_a_marriage_and_emergency_baptism_by_a_parent_leave_the_prior_bond_for_different_reasons {Case : Type}
    (fraud urgency : Case)
    (laterTie priorTie maySeparate deliberate emergency noPriest culpable permittedBaptism : Case → Prop)
    (first : laterTie fraud ∧ deliberate fraud)
    (second : laterTie urgency ∧ emergency urgency ∧ noPriest urgency)
    (sequence : ∀ c, laterTie c → ¬ priorTie c)
    (required : ∀ c, maySeparate c → priorTie c)
    (wrongdoing : ∀ c, deliberate c → culpable c)
    (necessity : ∀ c, emergency c → noPriest c → permittedBaptism c) :
    (¬ maySeparate fraud ∧ culpable fraud) ∧ (¬ maySeparate urgency ∧ permittedBaptism urgency) := by
  have exclude := fun c (later : laterTie c) => a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment c laterTie priorTie maySeparate later sequence required
  exact ⟨⟨exclude fraud first.1, wrongdoing fraud first.2⟩, exclude urgency second.1, necessity urgency second.2.1 second.2.2⟩

/-- IV.42. Nicholas gives the comparison and the following authorities dispute the scope of the class. SCTA pl-l4d42c3-d1e115, pl-l4d42c4-d1e112, pl-l4d42c4-d1e115, pl-l4d42c4-d1e121, pl-l4d42c4-d1e130. -/
theorem the_adoption_comparison_supports_a_spiritual_impediment_while_the_authors_disagree_about_which_children_it_reaches {Pair : Type}
    (adopted sacramental : Pair)
    (adoptive spiritual protectedRelation barred : Pair → Prop)
    (first : adoptive adopted)
    (second : spiritual sacramental)
    (law : ∀ p, adoptive p → protectedRelation p)
    (greater : ∀ p, protectedRelation adopted → spiritual p → protectedRelation p)
    (effect : ∀ p, protectedRelation p → barred p) :
    barred adopted ∧ barred sacramental := by
  have legal := law adopted first
  have ecclesial := greater sacramental legal second
  exact ⟨effect adopted legal, effect sacramental ecclesial⟩

/-- IV.42. The apparent opposition concerns whether the intermediate condition for transmitting the later spiritual tie was met. SCTA pl-l4d42c5-d1e115, pl-l4d42c5-d1e118, pl-l4d42c5-d1e127, pl-l4d42c5-d1e134, pl-l4d42c5-d1e146. -/
theorem the_contact_required_by_lombards_reading_distinguishes_nicholass_case_from_a_widow_to_whom_the_relation_did_not_extend {Case : Type}
    (withContact withoutContact : Case)
    (subsequentContact spiritualLink barredOnLink : Case → Prop)
    (first : subsequentContact withContact)
    (second : ¬ subsequentContact withoutContact)
    (transmission : ∀ c, subsequentContact c → spiritualLink c)
    (condition : ∀ c, spiritualLink c → subsequentContact c)
    (impediment : ∀ c, barredOnLink c ↔ spiritualLink c) :
    (spiritualLink withContact ∧ barredOnLink withContact) ∧ ¬ barredOnLink withoutContact := by
  have established := transmission withContact first
  exact ⟨⟨established, (impediment withContact).2 established⟩, fun barred => second (condition withoutContact ((impediment withoutContact).1 barred))⟩

/-- IV.42. Urban distinguishes the absence of a restrictive authority known to him from the disciplinary decree he now issues. SCTA pl-l4d42c6-d1e115, pl-l4d42c6-d1e118. -/
theorem the_absence_of_an_earlier_prohibition_does_not_exclude_a_new_precaution_for_joint_sponsorship {Stage : Type}
    (former later : Stage)
    (knownProhibition precaution enactedRestriction : Stage → Prop)
    (source : ¬ knownProhibition former)
    (purpose : precaution later)
    (decree : ∀ t, precaution t → enactedRestriction t) :
    ¬ knownProhibition former ∧ enactedRestriction later := by
  exact ⟨source, decree later purpose⟩

/-- IV.42. The number of earlier marriages fails to disqualify a widow under the clause Augustine quotes. SCTA pl-l4d42c7-d1e115, pl-l4d42c7-d1e118, pl-l4d42c7-d1e139, pl-l4d42c7-d1e149. -/
theorem pauls_widowhood_condition_supplies_no_numerical_ceiling_on_a_further_marriage {Person : Type}
    (widow : Person)
    (priorMarriages : Person → Nat)
    (allegedCap : Nat)
    (freeAtDeath mayMarry : Person → Prop)
    (widowhood : freeAtDeath widow)
    (number : allegedCap ≤ priorMarriages widow)
    (pauline : ∀ p, freeAtDeath p → mayMarry p) :
    mayMarry widow ∧ ¬ (∀ p, allegedCap ≤ priorMarriages p → ¬ mayMarry p) := by
  have permission := pauline widow widowhood
  exact ⟨permission, fun universal => universal widow number permission⟩

/-- IV.42. Two proposed readings concern suspected wrongdoing or the sacramental sign of a single union. SCTA pl-l4d42c7-d1e149, pl-l4d42c7-d1e155, pl-l4d42c7-d1e164, pl-l4d42c7-d1e167. -/
theorem the_councils_restriction_on_the_priests_participation_can_be_interpreted_without_a_universal_charge_against_second_marriage {Case : Type}
    (suspected signCase lawful : Case)
    (priorPlot bearsSignLimit restrained secondMarriage culpable : Case → Prop)
    (first : priorPlot suspected)
    (second : bearsSignLimit signCase)
    (warning : ∀ c, priorPlot c → restrained c)
    (symbol : ∀ c, bearsSignLimit c → restrained c)
    (allowed : secondMarriage lawful ∧ ¬ culpable lawful) :
    (restrained suspected ∧ restrained signCase) ∧ ¬ (∀ c, secondMarriage c → culpable c) := by
  exact ⟨⟨warning suspected first, symbol signCase second⟩, fun universal => allowed.2 (universal lawful allowed.1)⟩

/-- IV.39. The union recognized by the Apostle supplies a legitimate unratified instance outside IV.27’s restricted description. A faithful eligible instance retains the consequence of exclusive continuing life. SCTA pl-l4d39c2-d1e184, pl-l4d39c6-d1e115, pl-l4d39c7-d1e112, pl-l4d39c7-d1e124. -/
theorem a_legitimate_marriage_before_conversion_falls_outside_the_earlier_description_restricted_to_the_faithful {Union Time : Type}
    (christian prior : Union)
    (described eligible faithful beforeConversion counseled legitimate ratified : Union → Prop)
    (bothLive bond admitsAnother : Union → Time → Prop)
    (included : described christian)
    (scope : ∀ u, described u → eligible u ∧ faithful u)
    (duration : ∀ u t, described u → bothLive u t → bond u t)
    (exclusive : ∀ u t, bond u t → ¬ admitsAnother u t)
    (unbelieving : ¬ faithful prior)
    (history : beforeConversion prior)
    (apostle : counseled prior)
    (criterion : ∀ u, counseled u → legitimate u)
    (assurance : ∀ u, ratified u → faithful u) :
    (legitimate prior ∧ ¬ ratified prior ∧ ¬ described prior) ∧ (∀ t, bothLive christian t → bond christian t ∧ ¬ admitsAnother christian t) ∧ ¬ (∀ u, legitimate u → described u) := by
  have earlier := the_definition_by_indivisible_life_entails_exclusivity_within_its_stated_scope christian prior described eligible faithful bothLive bond admitsAnother included scope duration exclusive unbelieving
  have unratified : ¬ ratified prior := fun h => unbelieving (assurance prior h)
  have answer := the_dissolubility_of_one_kind_of_marriage_does_not_settle_the_objection_to_its_legitimacy prior beforeConversion counseled legitimate ratified history apostle criterion unratified
  exact ⟨⟨answer.1.1, answer.1.2, earlier.2.2⟩, earlier.2.1, fun rule => earlier.2.2 (rule prior answer.1.1)⟩

/-- IV.39. Augustine explicitly calls the prior society legitimate in the case of departure on account of the conversion. In the other case Paul’s counsel to keep the willing spouse independently presupposes a legitimate union. SCTA pl-l4d39c7-d1e115, pl-l4d39c7-d1e124. -/
theorem the_marriage_called_legitimate_in_augustines_desertion_case_precedes_the_justification_of_separation {Union : Type}
    (refusal peace : Union)
    (legitimate previouslyUnbelieving counseled refusesForFaith blamelessSeparation : Union → Prop)
    (named : legitimate refusal)
    (cause : refusesForFaith refusal)
    (ruleOfDeparture : ∀ u, refusesForFaith u → blamelessSeparation u)
    (history : previouslyUnbelieving peace)
    (advice : counseled peace)
    (criterion : ∀ u, counseled u → legitimate u) :
    (legitimate refusal ∧ blamelessSeparation refusal) ∧ (∃ u, previouslyUnbelieving u ∧ legitimate u) ∧ ¬ (∀ u, blamelessSeparation u → ¬ legitimate u) := by
  have legal := pauls_counsel_to_remain_supplies_a_witness_to_legitimate_marriage_before_conversion peace previouslyUnbelieving counseled legitimate history advice criterion
  have justified := ruleOfDeparture refusal cause
  exact ⟨⟨named, justified⟩, legal, fun rule => rule refusal justified named⟩

/-- IV.39. Augustine takes up Pollentius’s appeal to the two Testaments by distinguishing persons about to contract and persons already joined before either received the Gospel. The survival of the latter marriage defeats transfer of the rule of formation to every existing union. SCTA pl-l4d39c1-d1e124, pl-l4d39c2-d1e124, pl-l4d39c2-d1e135. -/
theorem the_shared_faith_rule_for_entering_a_marriage_cannot_settle_the_status_of_a_couple_already_married_before_conversion {Union : Type}
    (prior proposed : Union)
    (mixed alreadyBound willing mayForm remains : Union → Prop)
    (oldMixed : mixed prior)
    (bound : alreadyBound prior)
    (peace : willing prior)
    (pauline : ∀ u, mixed u → alreadyBound u → willing u → remains u)
    (newMixed : mixed proposed)
    (proposal : ¬ alreadyBound proposed)
    (bar : ∀ u, mixed u → ¬ alreadyBound u → ¬ mayForm u) :
    (¬ mayForm proposed ∧ remains prior) ∧ ¬ (∀ u, mixed u → ¬ remains u) ∧ prior ≠ proposed := by
  have history := a_bar_to_contracting_a_new_union_need_not_invalidate_every_existing_mixed_union prior proposed mixed alreadyBound willing mayForm remains oldMixed bound peace pauline newMixed proposal bar
  exact ⟨⟨history.2.1,history.1⟩, fun all => all prior oldMixed history.1, history.2.2⟩

/-- IV.39. Against Pollentius Augustine can grant the rule at formation for the purpose of his distinction. His earlier Faith and Works expressly quotes Cyprian’s censure and distinguishes it from the question whether the New Testament gives an express precept. SCTA pl-l4d39c1-d1e124. -/
theorem the_reported_authority_for_a_rule_of_marriage_and_an_explicit_new_testament_command_are_distinct_claims_in_augustines_two_accounts {Rule : Type}
    (formation : Rule)
    (censured explicitNewTestament : Rule → Prop)
    (cyprian : censured formation)
    (earlier : ¬ explicitNewTestament formation) :
    (censured formation ∧ ¬ explicitNewTestament formation) ∧ ¬ (∀ p, censured p → explicitNewTestament p) := by
  exact ⟨⟨cyprian,earlier⟩, fun uniform => earlier (uniform formation cyprian)⟩

/-- IV.39. Lombard says the other spouse may perhaps be saved. His Pauline gloss distinguishes actual previous conversions and the believer’s present freedom from defilement. The goodness of remaining does not require a guaranteed conversion. SCTA pl-l4d39c2-d1e135, pl-l4d39c2-d1e184. -/
theorem the_possibility_of_gaining_an_unbelieving_spouse_by_remaining_does_not_make_the_eventual_conversion_a_condition_of_the_marriages_present_good {Person : Type}
    (believer partner formerConvert : Person)
    (faithful temple pureInBody : Person → Prop)
    (married benefits : Person → Person → Prop)
    (first : faithful believer)
    (other : ¬ faithful partner)
    (bond : married believer partner)
    (templeRule : ∀ p, faithful p → temple p)
    (holiness : ∀ p, temple p → pureInBody p)
    (apostle : ∀ p q, married p q → faithful p → ¬ faithful q → benefits p q)
    (earlierConversion : faithful formerConvert) :
    (benefits believer partner ∧ pureInBody believer) ∧ (∃ future : Person → Prop, (∀ p, faithful p → future p) ∧ future formerConvert ∧ future partner) ∧ (∃ future : Person → Prop, (∀ p, faithful p → future p) ∧ future formerConvert ∧ ¬ future partner) := by
  have now := the_unbelief_of_the_other_spouse_does_not_defile_the_faithful_spouses_body_merely_by_their_marriage believer partner faithful temple pureInBody married benefits first other bond templeRule holiness apostle
  exact ⟨⟨now.1.2.2,now.1.2.1⟩, ⟨fun p => faithful p ∨ p = partner, fun _ h => Or.inl h, Or.inl earlierConversion, Or.inr rfl⟩, ⟨faithful, fun _ h => h, earlierConversion,other⟩⟩

/-- IV.40. The canon attributed to Gregory first prohibits approaching marriage and then adds a consequence conditional on actually contracting in spite of the impediment. SCTA pl-l4d40c1-d1e125. -/
theorem the_canon_on_recognized_affinity_reaches_a_prohibited_union_after_the_attempt_while_requiring_no_separation_before_it {Pair : Type}
    (attempted awaiting : Pair)
    (recognized contracted barred separate : Pair → Prop)
    (ties : recognized attempted ∧ recognized awaiting)
    (first : contracted attempted)
    (second : ¬ contracted awaiting)
    (prohibition : ∀ p, recognized p → barred p)
    (sanction : ∀ p, barred p → contracted p → separate p)
    (existing : ∀ p, separate p → contracted p) :
    (barred attempted ∧ separate attempted) ∧ (barred awaiting ∧ ¬ separate awaiting) ∧ ¬ (∀ p, barred p → separate p) := by
  have unionBarred := prohibition attempted ties.1
  have proposalBarred := prohibition awaiting ties.2
  have noSeparation : ¬ separate awaiting := fun ordered => second (existing awaiting ordered)
  exact ⟨⟨unionBarred,sanction attempted unionBarred first⟩,⟨proposalBarred,noSeparation⟩,fun all => noSeparation (all awaiting proposalBarred)⟩

/-- IV.40. Nicholas places the numerical limit beside recognition of kinship. Gratian also preserves a Worms text framed by continued memory and a Lyon text with a numbered limit. SCTA pl-l4d40c1-d1e134, pl-l4d40c1-d1e140. -/
theorem a_fixed_degree_and_a_recognized_relationship_supply_different_evidence_for_the_canonical_prohibition {Case : Type}
    (forgotten : Case)
    (degree : Case → Nat)
    (remembered barred : Case → Prop)
    (within : degree forgotten ≤ 7)
    (unremembered : ¬ remembered forgotten)
    (numberRule : ∀ x, degree x ≤ 7 → barred x) :
    (barred forgotten ∧ ¬ remembered forgotten) ∧ ¬ (∀ x, barred x → remembered x) ∧ ¬ (∀ x, degree x ≤ 7 → remembered x) := by
  have covered := numberRule forgotten within
  exact ⟨⟨covered,unremembered⟩,fun needMemory => unremembered (needMemory forgotten covered),fun inferMemory => unremembered (inferMemory forgotten within)⟩

/-- IV.40. Lombard changes the starting point of a degree count. The later narrowing of an impediment to four excludes some collateral degrees formerly within the bar under the same count. SCTA pl-l4d40c1-d1e140, pl-l4d40c2-d1e128. -/
theorem a_change_from_the_seventh_to_the_fourth_degree_is_not_the_masters_one_place_change_of_numbering
    (degree fifth : Nat)
    (fifthDegree : fifth = 5) :
    (degree ≤ 6 ↔ degree + 1 ≤ 7) ∧ (fifth ≤ 7 ∧ ¬ fifth ≤ 4) := by
  exact ⟨(including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees degree (degree+1) rfl).1,by omega⟩

/-- IV.40. Within each witness the expressly named adjacent generations can be compared without assuming a common counting convention or treating a silence as a prohibition. SCTA pl-l4d40c4-d1e115. -/
theorem the_third_and_fourth_and_the_fourth_and_fifth_share_one_explicitly_named_generation_only
    (degree : Nat) :
    ((degree = 3 ∨ degree = 4) ∧ (degree = 4 ∨ degree = 5) ↔ degree = 4) ∧ ((degree = 3 ∨ degree = 4) ∧ ¬ (degree = 4 ∨ degree = 5) ↔ degree = 3) ∧ ((degree = 4 ∨ degree = 5) ∧ ¬ (degree = 3 ∨ degree = 4) ↔ degree = 5) := by
  omega

/-- IV.40. The inquiry is affirmative in Quaracchi and SCTA, negative in Magister and in Gratian. Whichever proposition the question offers, the response distinguishes the pastoral concession from the settled ordinary rule. SCTA pl-l4d40c4-d1e127. -/
theorem the_opposite_questions_about_dissolution_receive_opposite_answers_under_the_same_limited_concession {Stage : Type}
    (first established : Stage)
    (recent granted underOrdinaryRule dissolveForThisTie : Stage → Prop)
    (initial : recent first)
    (pastoral : ∀ s, recent s → granted s)
    (later : underOrdinaryRule established)
    (limit : ∀ s, underOrdinaryRule s → ¬ granted s)
    (effect : ∀ s, granted s → ¬ dissolveForThisTie s) :
    (¬ dissolveForThisTie first ∧ ¬ (¬ dissolveForThisTie first → dissolveForThisTie first)) ∧ (granted first ∧ ¬ granted established) ∧ ¬ (∀ s, granted s) := by
  have concession := gregorys_earlier_concession_to_recent_converts_does_not_determine_the_rule_after_the_same_community_is_established first established recent granted underOrdinaryRule initial pastoral later limit
  have kept := effect first concession.1.1
  exact ⟨⟨kept,fun reverse => kept (reverse kept)⟩,concession⟩

/-- IV.39. The longer Ambrose passage requires the initiation of both partners and speaks of receiving marriage as a gift of the same God. In the two examples, the partner’s Christian profession alone cannot remedy the omitted baptism, and refusal to acknowledge the giver prevents common recognition of that gift. SCTA pl-l4d39c1-d1e137. -/
theorem ambroses_two_requirements_for_concord_in_marriage_separate_profession_from_initiation_and_recognition_of_the_same_giver {Person : Type}
    (christian catechumen other : Person)
    (professes baptized honorsGiver : Person → Prop)
    (initiatedTogether seesCommonGift : Person → Person → Prop)
    (profession : professes christian ∧ professes catechumen)
    (missing : ¬ baptized catechumen)
    (another : ¬ honorsGiver other)
    (initiation : ∀ p q, initiatedTogether p q → baptized p ∧ baptized q)
    (gift : ∀ p q, seesCommonGift p q → honorsGiver p ∧ honorsGiver q) :
    (professes christian ∧ professes catechumen ∧ ¬ initiatedTogether christian catechumen) ∧ ¬ seesCommonGift christian other ∧ ¬ (∀ p q, professes p → professes q → initiatedTogether p q) := by
  have absent : ¬ initiatedTogether christian catechumen := fun h => missing (initiation christian catechumen h).2
  have unshared : ¬ seesCommonGift christian other := fun h => another (gift christian other h).2
  exact ⟨⟨profession.1,profession.2,absent⟩,unshared,fun general => absent (general christian catechumen profession.1 profession.2)⟩

/-- IV.39. Canon 6 of Clermont expressly sanctions persons by exclusion from Christian association, the common table and ecclesial communion. The disciplinary premises admit two assignments of marital status with opposite verdicts on the same cited union. SCTA pl-l4d39c1-d1e146. -/
theorem clermonts_exclusion_from_communion_does_not_by_itself_decide_whether_a_marital_bond_was_contracted {Union Person : Type}
    (pair : Union)
    (accused : Person)
    (party : Person → Union → Prop)
    (covered : Union → Prop)
    (excluded : Person → Prop)
    (membership : party accused pair)
    (caseRule : covered pair)
    (discipline : ∀ p u, party p u → covered u → excluded p) :
    excluded accused ∧ (∃ allows : Union → Prop, ∃ bars : Union → Prop, allows pair ∧ ¬ bars pair ∧ (∀ u, ¬ covered u → (allows u ↔ bars u))) := by
  have penalty := discipline accused pair membership caseRule
  exact ⟨penalty,(fun _ => True),(fun u => ¬ covered u),True.intro,(fun h => h caseRule),(fun u h => ⟨fun _ => h,fun _ => True.intro⟩)⟩

/-- IV.39. The Master distinguishes inability to enter a proposed union under his faith rule from the existing union whose partners were already married at conversion. A separate disciplinary verdict on a participant in the first case does not override the Pauline counsel on the second. SCTA pl-l4d39c1-d1e115, pl-l4d39c1-d1e152, pl-l4d39c2-d1e135. -/
theorem the_disciplinary_penalty_and_the_masters_rule_about_a_new_marriage_leave_the_preconversion_union_under_pauls_counsel {Union Person : Type}
    (prior proposed : Union)
    (accused : Person)
    (mixed alreadyBound willing mayForm remains : Union → Prop)
    (party : Person → Union → Prop)
    (covered : Union → Prop)
    (excluded : Person → Prop)
    (oldMixed : mixed prior)
    (bound : alreadyBound prior)
    (peace : willing prior)
    (pauline : ∀ u, mixed u → alreadyBound u → willing u → remains u)
    (newMixed : mixed proposed)
    (proposal : ¬ alreadyBound proposed)
    (formation : ∀ u, mixed u → ¬ alreadyBound u → ¬ mayForm u)
    (membership : party accused proposed)
    (caseRule : covered proposed)
    (discipline : ∀ p u, party p u → covered u → excluded p) :
    (excluded accused ∧ ¬ mayForm proposed) ∧ (remains prior ∧ prior ≠ proposed) ∧ ¬ (∀ u, mixed u → ¬ remains u) := by
  have sanction := clermonts_exclusion_from_communion_does_not_by_itself_decide_whether_a_marital_bond_was_contracted proposed accused party covered excluded membership caseRule discipline
  have contrast := the_shared_faith_rule_for_entering_a_marriage_cannot_settle_the_status_of_a_couple_already_married_before_conversion prior proposed mixed alreadyBound willing mayForm remains oldMixed bound peace pauline newMixed proposal formation
  exact ⟨⟨sanction.1,contrast.1.1⟩,⟨contrast.1.2,contrast.2.2⟩,contrast.2.1⟩

/-- IV.41. The passage reports that prohibited kinship is proved and separation ordered. Two schools disagree about the earlier union while sharing the later judicial disposition and the evidence supporting it. SCTA pl-l4d41c3-d1e115, pl-l4d41c3-d1e121, pl-l4d41c3-d1e125, pl-l4d41c4-d1e130. -/
theorem proof_of_prohibited_kinship_can_require_separation_under_both_accounts_of_the_prior_bond {Union : Type}
    (pair : Union)
    (partyAdmission swornKin reputableInformedElders missingKin authorizedFinding withinRange separates : Union → Prop)
    (alternatives : partyAdmission pair ∨ swornKin pair ∨ (missingKin pair ∧ reputableInformedElders pair))
    (admission : ∀ c, partyAdmission c → authorizedFinding c)
    (kinRule : ∀ c, swornKin c → authorizedFinding c)
    (substitution : ∀ c, missingKin c → reputableInformedElders c → authorizedFinding c)
    (prohibited : withinRange pair)
    (separation : ∀ c, authorizedFinding c → withinRange c → separates c) :
    (authorizedFinding pair ∧ separates pair) ∧ (∃ first : Union → Prop, ∃ second : Union → Prop, ¬ first pair ∧ second pair ∧ (∀ u, u ≠ pair → (first u ↔ second u))) := by
  have finding := urban_distinguishes_proof_by_recognized_witnesses_admission_and_inquiry_when_close_relatives_are_missing pair partyAdmission swornKin reputableInformedElders missingKin authorizedFinding alternatives admission kinRule substitution
  exact ⟨⟨finding,separation pair finding prohibited⟩,(fun _ => False),(fun u => u = pair),(fun h => h),rfl,fun u h => ⟨False.elim,fun e => h e⟩⟩

/-- IV.41. The broad description of fornication is extramarital illicit intercourse. In the list the word also has a narrower customary range. The extension of the broad term can cross a boundary between the specific descriptions. SCTA pl-l4d41c5-d1e115, pl-l4d41c5-d1e118, pl-l4d41c6-d1e112. -/
theorem the_generic_and_the_customary_uses_of_fornication_have_different_scope_in_the_fivefold_list {Case : Type}
    (listed other : Case)
    (illicitOutside conventionalSituation virginWrong broad narrow stuprum : Case → Prop)
    (listedCase : illicitOutside listed ∧ conventionalSituation listed)
    (contrast : illicitOutside other ∧ ¬ conventionalSituation other ∧ virginWrong other)
    (broadRule : ∀ c, broad c ↔ illicitOutside c)
    (narrowRule : ∀ c, narrow c ↔ (illicitOutside c ∧ conventionalSituation c))
    (specific : ∀ c, virginWrong c → stuprum c) :
    (broad listed ∧ narrow listed) ∧ (broad other ∧ stuprum other ∧ ¬ narrow other) ∧ ¬ (∀ c, broad c → narrow c) := by
  have both := (narrowRule listed).2 listedCase
  have broadOther := (broadRule other).2 contrast.1
  have outside : ¬ narrow other := fun h => contrast.2.1 ((narrowRule other).1 h).2
  exact ⟨⟨(broadRule listed).2 listedCase.1,both⟩,⟨broadOther,specific other contrast.2.2,outside⟩,fun rule => outside (rule other broadOther)⟩

/-- IV.41. Adultery is classified by violation of another marital bond. Incest is classified by a consanguineous or affinal relation. The criteria can apply together and the affinal branch need not be biological kinship. SCTA pl-l4d41c5-d1e115, pl-l4d41c7-d1e112, pl-l4d41c8-d1e112. -/
theorem violation_of_anothers_marriage_and_the_misuse_of_affinity_classify_by_different_relations_even_if_they_coincide_in_one_case {Case : Type}
    (joint unrelated : Case)
    (otherBond bloodTie affinity wrongful adultery incest : Case → Prop)
    (first : otherBond joint ∧ wrongful joint ∧ affinity joint ∧ ¬ bloodTie joint)
    (second : otherBond unrelated ∧ ¬ bloodTie unrelated ∧ ¬ affinity unrelated)
    (marital : ∀ c, adultery c ↔ otherBond c)
    (kin : ∀ c, incest c ↔ (wrongful c ∧ (bloodTie c ∨ affinity c))) :
    (adultery joint ∧ incest joint ∧ ¬ bloodTie joint) ∧ (adultery unrelated ∧ ¬ incest unrelated) ∧ ¬ (∀ c, adultery c → incest c) := by
  have firstKin := (kin joint).2 ⟨first.2.1,Or.inr first.2.2.1⟩
  have noKin : ¬ incest unrelated := fun h => ((kin unrelated).1 h).2.elim second.2.1 second.2.2
  have secondAct := (marital unrelated).2 second.1
  exact ⟨⟨(marital joint).2 first.1,firstKin,first.2.2.2⟩,⟨secondAct,noKin⟩,fun all => noKin (all unrelated secondAct)⟩

/-- IV.41. The historical canonical rule quoted by Lombard remits a specified penalty in a protected case. The fuller earlier canon orders the immediate release of the woman when violence against her is established, while retaining a consequence for the captor. SCTA pl-l4d41c9-d1e112. -/
theorem the_historical_provision_after_abduction_can_free_the_woman_while_remitting_one_penalty_without_acquitting_the_captor {Case : Type}
    (caseGiven : Case)
    (violenceEstablished sanctuaryCase freeFromCaptor capitalPenalty otherLiability : Case → Prop)
    (finding : violenceEstablished caseGiven)
    (protection : sanctuaryCase caseGiven)
    (releaseRule : ∀ c, sanctuaryCase c → violenceEstablished c → freeFromCaptor c)
    (remission : ∀ c, sanctuaryCase c → ¬ capitalPenalty c)
    (consequence : ∀ c, sanctuaryCase c → violenceEstablished c → otherLiability c) :
    (freeFromCaptor caseGiven ∧ ¬ capitalPenalty caseGiven ∧ otherLiability caseGiven) ∧ ¬ (∀ c, ¬ capitalPenalty c → ¬ otherLiability c) := by
  have freedom := releaseRule caseGiven protection finding
  have spared := remission caseGiven protection
  have remains := consequence caseGiven protection finding
  exact ⟨⟨freedom,spared,remains⟩,fun exemption => exemption caseGiven spared remains⟩

/-- IV.42. The nephew supplies the intermediate person in the affinity of his wife to the speaker; the relation is affirmed in both directions. Taking up a child from the font supplies a different antecedent to the spiritual impediment. Lombard’s opening claim concerns permission to enter a marriage. SCTA pl-l4d42c1-d1e115, pl-l4d42c1-d1e118. -/
theorem the_nephews_wife_and_the_sponsored_child_exhibit_different_grounds_of_a_marriage_impediment_beyond_shared_blood {Person : Type}
    (speaker nephew wife sponsor child : Person)
    (blood spouse affine receives spiritual mayMarry : Person → Person → Prop)
    (relative : blood speaker nephew)
    (union : spouse nephew wife)
    (outside : ¬ blood speaker wife)
    (link : ∀ x y z, blood x y → spouse y z → affine x z)
    (reciprocal : ∀ x y, affine x y → affine y x)
    (baptism : receives sponsor child)
    (rite : ∀ x y, receives x y → spiritual x y)
    (familyBar : ∀ x y, affine x y → ¬ mayMarry x y)
    (spiritualBar : ∀ x y, spiritual x y → ¬ mayMarry x y) :
    (affine speaker wife ∧ affine wife speaker ∧ ¬ blood speaker wife ∧ ¬ mayMarry speaker wife) ∧ (spiritual sponsor child ∧ ¬ mayMarry sponsor child) ∧ ¬ (∀ x y, ¬ mayMarry x y → blood x y) := by
  have inLaw := link speaker nephew wife relative union
  have godchild := rite sponsor child baptism
  have barred := familyBar speaker wife inLaw
  exact ⟨⟨inLaw,reciprocal speaker wife inLaw,outside,barred⟩,⟨godchild,spiritualBar sponsor child godchild⟩,fun h => outside (h speaker wife barred)⟩

/-- IV.42. Gratian C.30 q.1 after c.7 and in c.8 compares a penitent to a spiritual daughter. Lombard retains the comparison for the confessor’s own conduct. These propositions concerning the minister do not of themselves quantify over his relatives. Aquinas explicitly distinguishes the two scopes in his exposition of Lombard and his answer on penance. SCTA pl-l4d42c2-d1e115, pl-l4d42c2-d1e121. -/
theorem the_prohibition_concerning_the_confessor_and_his_penitent_addresses_the_minister_who_received_her {Person : Type}
    (priest sponsor penitent child son : Person)
    (receivesPenance sponsors parent directBar directCase : Person → Person → Prop)
    (confession : receivesPenance priest penitent)
    (washing : sponsors sponsor child)
    (penitential : ∀ x y, receivesPenance x y → parent x y)
    (baptismal : ∀ x y, sponsors x y → parent x y)
    (rule : ∀ x y, parent x y → directBar x y)
    (different : son ≠ priest)
    (identifies : ∀ x y, directCase x y ↔ x = priest ∧ y = penitent) :
    (parent priest penitent ∧ directBar priest penitent ∧ directCase priest penitent) ∧ (parent sponsor child ∧ directBar sponsor child) ∧ ¬ directCase son penitent ∧ ¬ (∀ x, directCase x penitent) := by
  have scope := different_rites_can_ground_spiritual_parenthood_without_requiring_descent_by_blood priest sponsor penitent child receivesPenance sponsors parent directBar confession washing penitential baptismal rule
  have minister := (identifies priest penitent).2 ⟨rfl,rfl⟩
  have other : ¬ directCase son penitent := fun h => different ((identifies son penitent).1 h).1
  exact ⟨⟨scope.1.1,scope.1.2,minister⟩,scope.2,other,fun all => other (all son)⟩

/-- IV.42. Nicholas’s case concerns a wife who stands sponsor for her husband’s son by another woman. Gratian’s rubric expressly calls the boy her stepson. Lombard cites Paul’s rule of mutual consent and limited duration for abstinence, which does not license dismissing one’s spouse for a later spiritual tie. SCTA pl-l4d42c2-d1e146, pl-l4d42c2-d1e192. -/
theorem the_stepmothers_later_sponsorship_does_not_confer_on_her_the_unilateral_power_to_leave_the_existing_union {Case : Type}
    (household : Case)
    (later prior separateForTie bothAgree temporary mayAbstain : Case → Prop)
    (sponsorship : later household)
    (sequence : ∀ x, later x → ¬ prior x)
    (ground : ∀ x, separateForTie x → prior x)
    (dissent : ¬ bothAgree household)
    (apostolic : ∀ x, mayAbstain x → bothAgree x ∧ temporary x) :
    ¬ separateForTie household ∧ ¬ mayAbstain household ∧ ¬ (∀ x, later x → separateForTie x) ∧ (∀ x, mayAbstain x → temporary x) := by
  have intact := a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment household later prior separateForTie sponsorship sequence ground
  have noUnilateral : ¬ mayAbstain household := fun h => dissent (apostolic household h).1
  exact ⟨intact,noUnilateral,fun all => intact (all household sponsorship),fun x h => (apostolic x h).2⟩

end Lombard
