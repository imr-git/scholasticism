import Scholasticism.Aquinas.GratitudeCompensableLossAndSharedRiskDisputed

namespace Aquinas.RestitutionInstrumentalCausesAndTheBorrowersConsentDisputed

/-- II-II.78.3, arg. 1. The objection extends Paul’s root-and-branches language to a later acquisition. The inference requires the money to communicate its status to everything obtained through it. -/
theorem the_root_and_branches_analogy_from_romans_requires_a_transfer_of_the_roots_causal_role_to_money
    {G : Type}
    (wrongfulSource owesReturn : G → Prop)
    (laterAcquisition : G)
    (source : wrongfulSource laterAcquisition)
    (proposedAnalogy : ∀ g, wrongfulSource g → owesReturn g) :
    owesReturn laterAcquisition := proposedAnalogy laterAcquisition source

/-- II-II.78.3, arg. 2. The objection reads a decretal calling for sale of property and restoration of proceeds. The distinction between liquidation for a debt and title to the asset leaves room for the reply. -/
theorem the_decretals_order_to_sell_property_is_distinct_from_transferring_title_in_the_whole_property
    {G : Type}
    (subjectToSale creditorOwnsAll : G → Prop)
    (estate : G)
    (decretal : subjectToSale estate)
    (scopeOfTitle : ¬ creditorOwnsAll estate) :
    ¬ (∀ g, subjectToSale g → creditorOwnsAll g) := fun h => scopeOfTitle (h estate decretal)

/-- II-II.78.3, arg. 3. The objection concludes that a new acquisition has no better title than the money used. The inference requires a rule identifying the relevant grounds of the two titles. -/
theorem the_third_objection_assumes_that_the_money_paid_exhausts_the_ground_of_title_to_what_is_acquired
    {G : Type}
    (mustRestore : G → Prop)
    (funds product : G)
    (originalDebt : mustRestore funds)
    (transfer : mustRestore funds → mustRestore product) :
    mustRestore product := transfer originalDebt

/-- II-II.78.3, s. c.. The contrary adduces the case of a later good lawfully acquired. Its conclusion about retention leaves intact the duty to restore the original exaction. -/
theorem a_lawfully_earned_product_supplies_the_contrarys_counterexample_to_restitution_of_every_subsequent_gain
    {G : Type}
    (laterAcquisition lawfulTitle mayRetain : G → Prop)
    (earnings : G)
    (product : laterAcquisition earnings)
    (industry : lawfulTitle earnings)
    (right : ∀ g, lawfulTitle g → mayRetain g) :
    ∃ g, laterAcquisition g ∧ mayRetain g := ⟨earnings, product, right earnings industry⟩

/-- II-II.78.3, ad 1. The reply identifies the missing causal feature in the analogy of Romans 11. Shared material involvement does not establish the active nutritive role. -/
theorem the_root_provides_nourishment_as_an_active_cause_while_money_can_enter_an_enterprise_as_its_material
    {C : Type}
    (materiallyInvolved activelyNourishes : C → Prop)
    (funds root : C)
    (material : materiallyInvolved funds)
    (noNourishment : ¬ activelyNourishes funds)
    (livingRoot : activelyNourishes root) :
    root ≠ funds ∧ ¬ (∀ c, materiallyInvolved c → activelyNourishes c) := ⟨fun h => noNourishment (h ▸ livingRoot), fun h => noNourishment (h funds material)⟩

/-- II-II.78.3, ad 2. Proceeds, the particular debt and the remainder. -/
theorem a_property_sold_to_meet_a_smaller_debt_can_leave_a_positive_remainder_after_restitution
    (proceeds debt : Nat) (surplus : debt < proceeds) :
    0 < proceeds - debt ∧ debt + (proceeds - debt) = proceeds := by omega

/-- II-II.78.3, ad 3. The reply describes the money as an instrumental cause and industry as principal. The earlier causal distinction separates earnings from the yield of a thing belonging to another. -/
theorem the_principal_source_of_a_workers_earnings_can_differ_from_the_source_of_a_landholders_crop
    {G S : Type}
    (sourceOf : G → S)
    (crop earnings : G)
    (land industry : S)
    (fruit : sourceOf crop = land)
    (work : sourceOf earnings = industry)
    (distinction : land ≠ industry) :
    crop ≠ earnings := Aquinas.JusticeAndLoans.the_fruit_of_anothers_property_and_the_product_of_work_have_different_grounds sourceOf crop earnings land industry fruit work distinction

/-- II-II.78.4, arg. 1. Romans 1 supplies a rule about approving others’ wrongs. The objector still has to identify the borrower’s request with this prohibited approval. -/
theorem the_objection_from_romans_depends_on_treating_a_borrowers_assent_to_assistance_as_consent_to_the_lenders_wrong
    {A : Type}
    (requestsHelp approvesWrong culpable : A → Prop)
    (request : A)
    (need : requestsHelp request)
    (assumedIdentity : ∀ a, requestsHelp a → approvesWrong a)
    (paul : ∀ a, approvesWrong a → culpable a) :
    culpable request := paul request (assumedIdentity request need)

/-- II-II.78.4, arg. 2. The objector appeals to active scandal. Conclusion about culpability depends on establishing inducement by the borrower, which the reply distinguishes from the lender’s independent disposition. -/
theorem the_scandal_objection_requires_the_request_itself_to_induce_the_wrongful_charge
    {A : Type}
    (inducesWrong activeScandal culpable : A → Prop)
    (request : A)
    (causalClaim : inducesWrong request)
    (scandal : ∀ a, inducesWrong a → activeScandal a)
    (wrong : ∀ a, activeScandal a → culpable a) :
    culpable request := wrong request (scandal request causalClaim)

/-- II-II.78.4, arg. 3. The objection compares custody of property with enabling a wrongful act. Its generalization requires a connection between the deposit and the later wrong in the case at issue. -/
theorem the_analogy_from_entrusting_property_depends_on_treating_every_deposit_as_material_assistance_to_wrong
    {A : Type}
    (deposit materiallyEnables inappropriate : A → Prop)
    (arrangement : A)
    (custody : deposit arrangement)
    (assumedConnection : ∀ a, deposit a → materiallyEnables a)
    (limit : ∀ a, materiallyEnables a → inappropriate a) :
    inappropriate arrangement := limit arrangement (assumedConnection arrangement custody)

/-- II-II.78.4, s. c.. The contrary invokes Aristotle’s Ethics V. Under the specified roles the injustice done by the lender cannot simply be attributed to the borrower who suffers it. -/
theorem the_contrary_distinguishes_the_person_suffering_an_injustice_from_the_person_doing_it
    {P : Type}
    (suffersThisWrong commitsThisWrong : P → Prop)
    (borrower : P)
    (affected : suffersThisWrong borrower)
    (distinctRole : ¬ commitsThisWrong borrower) :
    ¬ (∀ p, suffersThisWrong p → commitsThisWrong p) := fun h => distinctRole (h borrower affected)

/-- II-II.78.4, ad 1. Aquinas separates the loan sought from the lender’s wrongful term. The earlier reading supplies a borrower asking for relief without inducing the wrong. -/
theorem seeking_the_loan_for_relief_does_not_itself_express_approval_of_the_extra_charge
    {A : Type}
    (seeksRelief inducesWrong sharesWrongByInducement : A → Prop)
    (request : A)
    (need : seeksRelief request)
    (noInducement : ¬ inducesWrong request)
    (participation : ∀ a, sharesWrongByInducement a → inducesWrong a) :
    seeksRelief request ∧ ¬ sharesWrongByInducement request := Aquinas.JusticeAndLoans.receiving_a_loan_for_relief_need_not_intend_or_induce_the_lenders_wrong seeksRelief inducesWrong sharesWrongByInducement request need noInducement participation

/-- II-II.78.4, ad 2. Aquinas distinguishes occasioning a loan from causing the lender’s wrongful choice. The reply calls the latter scandal passive on the lender’s side in the case described. -/
theorem the_occasion_for_lending_and_the_decision_to_add_an_unjust_term_have_different_objects
    {A : Type}
    (occasionsLoan inducesWrong : A → Prop)
    (request : A)
    (occasion : occasionsLoan request)
    (independentChoice : ¬ inducesWrong request) :
    ¬ (∀ a, occasionsLoan a → inducesWrong a) := fun h => independentChoice (h request occasion)

/-- II-II.78.4, ad 3. The reply contrasts custody for safekeeping with an intention to facilitate the wrongful practice or supplying an otherwise missing prerequisite. The proof concerns an arrangement with neither ground. -/
theorem the_purpose_and_causal_contribution_of_a_deposit_matter_to_the_assessment_of_participation
    {A : Type}
    (aimsToFacilitate suppliesMissingMeans participationOnTheseGrounds : A → Prop)
    (deposit : A)
    (safekeeping : ¬ aimsToFacilitate deposit)
    (independentMeans : ¬ suppliesMissingMeans deposit)
    (criterion : ∀ a, participationOnTheseGrounds a → aimsToFacilitate a ∨ suppliesMissingMeans a) :
    ¬ participationOnTheseGrounds deposit := fun h => (criterion deposit h).elim safekeeping independentMeans

end Aquinas.RestitutionInstrumentalCausesAndTheBorrowersConsentDisputed
