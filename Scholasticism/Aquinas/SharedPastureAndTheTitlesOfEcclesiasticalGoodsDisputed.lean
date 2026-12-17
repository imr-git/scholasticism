import Scholasticism.Aquinas.SustainingTheMinistryAndSpecifyingARateDisputed

namespace Aquinas.SharedPastureAndTheTitlesOfEcclesiasticalGoodsDisputed

/-- II-II.87.3, arg. 1. The objection contrasts landless Levites with clerics who may possess goods. The inference of redundancy assumes that the receipts serve only the cleric’s own needs. -/
theorem the_property_objection_counts_the_clerics_own_maintenance_as_the_only_purpose_of_all_the_receipts
    {P : Type}
    (alreadySupported furtherReceiptsNeeded : P → Prop)
    (cleric : P)
    (existingProperty : alreadySupported cleric)
    (solePurpose : ∀ p, alreadySupported p → ¬ furtherReceiptsNeeded p) :
    ¬ furtherReceiptsNeeded cleric := solePurpose cleric existingProperty

/-- II-II.87.3, arg. 2. The objection gives cases where home, field and pasture lie in different places. The crossed locations show why a rule needs more than geography in the abstract. -/
theorem a_different_parish_of_residence_and_parish_of_cultivation_defeat_a_single_undifferentiated_geographical_test
    {P L : Type}
    (residence fieldLocation : P → L)
    (cultivator : P)
    (differentParishes : residence cultivator ≠ fieldLocation cultivator) :
    ¬ (∀ p, residence p = fieldLocation p) := fun h => differentParishes (h cultivator)

/-- II-II.87.3, arg. 3. The objection cites lay holders and religious recipients. Their receiving revenues does not by itself settle who has the title by office. -/
theorem a_lay_beneficiary_challenges_an_exclusive_claim_about_receipt_of_proceeds
    {P : Type}
    (holdsTitheRight mayUseProceeds : P → Prop)
    (layRecipient : P)
    (benefit : mayUseProceeds layRecipient)
    (layStatus : ¬ holdsTitheRight layRecipient) :
    ¬ (∀ p, mayUseProceeds p → holdsTitheRight p) := Aquinas.TithesAndSupport.material_use_of_tithes_can_extend_beyond_the_holder_of_the_right holdsTitheRight mayUseProceeds layRecipient benefit layStatus

/-- II-II.87.3, s. c.. The contrary cites the Levites’ support for tabernacle service and adds a premise about clerical succession. That added relation supplies the transfer to the Christian office in Aquinas’s reading. -/
theorem the_appeal_to_numbers_extends_the_levitical_provision_through_an_asserted_succession_in_ministry
    {P : Type}
    (succeedsInMinistry dueSupportBySuccession : P → Prop)
    (minister : P)
    (succession : succeedsInMinistry minister)
    (typology : ∀ p, succeedsInMinistry p → dueSupportBySuccession p) :
    dueSupportBySuccession minister := typology minister succession

/-- II-II.87.3, ad 1. The reply distinguishes support for the minister from relief of the poor. Meeting the first purpose need not satisfy the combined expenditure. -/
theorem income_beyond_a_ministers_personal_needs_can_still_be_required_for_assistance_to_the_poor
    {N : Type}
    (personalNeedsMet reliefFunded bothPurposesMet : N → Prop)
    (budget : N)
    (subsistence : personalNeedsMet budget)
    (poverty : ¬ reliefFunded budget)
    (obligations : ∀ n, bothPurposesMet n → reliefFunded n) :
    personalNeedsMet budget ∧ ¬ bothPurposesMet budget := ⟨subsistence, fun h => poverty (obligations budget h)⟩

/-- II-II.87.3, ad 2. The proportional division tracks pasture, not the single location of the fold. -/
theorem for_quarter_year_and_three_quarters_of_pasture_a_twelve_unit_claim_splits_three_and_nine :
    let totalClaim : Nat := 12
    let inFirstParish := totalClaim * 3 / 12
    let inOtherParish := totalClaim * 9 / 12
    inFirstParish = 3 ∧ inOtherParish = 9 ∧ inFirstParish + inOtherParish = totalClaim := by decide

/-- II-II.87.3, ad 3. The reply distinguishes holding the collection right from being permitted to receive the proceeds. A lay beneficiary under a grant supplies a counterexample to the transfer of title. -/
theorem a_delegated_collection_or_transfer_of_proceeds_need_not_transfer_the_underlying_spiritual_title
    {P : Type}
    (grantedProceeds canReceive hasTitheTitle : P → Prop)
    (beneficiary : P)
    (grant : grantedProceeds beneficiary)
    (distribution : ∀ p, grantedProceeds p → canReceive p)
    (titleReserved : ¬ hasTitheTitle beneficiary) :
    ∃ p, canReceive p ∧ ¬ hasTitheTitle p := ⟨beneficiary, distribution beneficiary grant, titleReserved⟩

/-- II-II.87.4, arg. 1. The objection points to fields held by clerics inside a parish. The proposed territorial rule would include a privately held field there. -/
theorem a_clerics_private_field_can_fall_under_a_territorial_rule_without_deciding_the_status_of_church_property
    {G : Type}
    (locatedInParish privatelyHeld owesParishTithe : G → Prop)
    (field : G)
    (location : locatedInParish field)
    (title : privatelyHeld field)
    (territorialRule : ∀ g, locatedInParish g → privatelyHeld g → owesParishTithe g) :
    owesParishTithe field := territorialRule field location title

/-- II-II.87.4, arg. 2. The objection adduces religious clerics cultivating land. One person who holds clerical status and is liable under that title of possession limits the broad exemption. -/
theorem a_religious_cleric_subject_to_a_land_obligation_would_refute_a_blanket_personal_exemption
    {P : Type}
    (cleric liableOnLand : P → Prop)
    (religiousCleric : P)
    (order : cleric religiousCleric)
    (land : liableOnLand religiousCleric) :
    ¬ (∀ p, cleric p → ¬ liableOnLand p) := fun h => h religiousCleric order land

/-- II-II.87.4, arg. 3. The objection appeals to the tithe of tithes in Numbers 18. Receiving a prior contribution can coexist with owing a distinct onward payment. -/
theorem numbers_allows_levites_who_receive_tithes_to_make_a_further_payment_to_the_high_priest
    {P : Type}
    (receivesFirstTithe owesFurtherTithe : P → Prop)
    (levite : P)
    (people : receivesFirstTithe levite)
    (priest : owesFurtherTithe levite) :
    ∃ p, receivesFirstTithe p ∧ owesFurtherTithe p := ⟨levite, people, priest⟩

/-- II-II.87.4, arg. 4. The objection compares clerical support and relief of poverty. Its inference requires a uniform exemption based simply on being a beneficiary. -/
theorem the_objection_from_relief_for_the_poor_treats_every_beneficiary_as_sharing_a_clerical_exemption
    {P : Type}
    (receivesSupport exempt : P → Prop)
    (poorPerson : P)
    (relief : receivesSupport poorPerson)
    (notExempt : ¬ exempt poorPerson) :
    ¬ (∀ p, receivesSupport p → exempt p) := fun h => notExempt (h poorPerson relief)

/-- II-II.87.4, s. c.. The contrary invokes the decretal attributed to Paschal. Its criticism is stated about collection between clerics under the description being discussed. -/
theorem the_decretal_cited_by_aquinas_identifies_clerical_exaction_from_clerics_as_a_distinct_case
    {A : Type}
    (clericalExaction fallsUnderCitedDisapproval : A → Prop)
    (demand : A)
    (status : clericalExaction demand)
    (paschal : ∀ a, clericalExaction a → fallsUnderCitedDisapproval a) :
    fallsUnderCitedDisapproval demand := paschal demand status

/-- II-II.87.4, ad 1. The reply distinguishes private possession from possession on behalf of the community. The article’s earlier theorem supplies the two different obligations for one holder. -/
theorem one_cleric_can_owe_on_a_private_field_and_hold_an_ecclesiastical_field_under_a_different_title
    {P G : Type}
    (heldByOffice heldPrivately liable : P → G → Prop)
    (cleric : P)
    (benefice inheritance : G)
    (office : heldByOffice cleric benefice)
    (privateTitle : heldPrivately cleric inheritance)
    (exemption : ∀ p g, heldByOffice p g → ¬ liable p g)
    (privateDebt : ∀ p g, heldPrivately p g → liable p g) :
    ¬ liable cleric benefice ∧ liable cleric inheritance := Aquinas.TithesAndSupport.a_cleric_can_owe_a_tithe_on_private_property_under_another_title heldByOffice heldPrivately liable cleric benefice inheritance office privateTitle exemption privateDebt

/-- II-II.87.4, ad 2. Aquinas distinguishes pastoral charge from religious status and from a particular privilege. His historical rule requires checking for the latter before inferring liability. -/
theorem a_special_concession_can_modify_the_general_liability_of_a_religious_community_without_pastoral_charge
    {P : Type}
    (underCommonRule privilegeApplies liable : P → Prop)
    (religious : P)
    (ordinary : underCommonRule religious)
    (noConcession : ¬ privilegeApplies religious)
    (qualification : ∀ p, underCommonRule p → (¬ privilegeApplies p) → liable p) :
    liable religious := qualification religious ordinary noConcession

/-- II-II.87.4, ad 3. Aquinas discusses the separate provision made for the high priest in Numbers, and a conditional duty of support for common ecclesial care. The elementary calculation uses a different base for the onward tenth. -/
theorem paying_a_tenth_of_a_tithe_is_a_further_assessment_on_the_share_already_received
    {G : Type}
    (originalHarvest firstShare onwardShare : G → Nat)
    (crop : G)
    (harvest : originalHarvest crop = 100)
    (first : firstShare crop = originalHarvest crop / 10)
    (onward : onwardShare crop = firstShare crop / 10) :
    firstShare crop = 10 ∧ onwardShare crop = 1 := by simp [first, onward, harvest]

/-- II-II.87.4, ad 4. The reply treats poor recipients as beneficiaries through clerical distribution. The earlier distinction between material use and title blocks the objector’s equation of their offices. -/
theorem a_person_receiving_relief_from_the_distributed_goods_need_not_hold_the_official_title_of_collection
    {P : Type}
    (holdsTitheRight mayUseProceeds : P → Prop)
    (poorRecipient : P)
    (benefit : mayUseProceeds poorRecipient)
    (noOffice : ¬ holdsTitheRight poorRecipient) :
    ¬ (∀ p, mayUseProceeds p → holdsTitheRight p) := Aquinas.TithesAndSupport.material_use_of_tithes_can_extend_beyond_the_holder_of_the_right holdsTitheRight mayUseProceeds poorRecipient benefit noOffice

end Aquinas.SharedPastureAndTheTitlesOfEcclesiasticalGoodsDisputed
