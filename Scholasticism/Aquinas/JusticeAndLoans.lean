import Scholasticism.Aquinas.JusticeInExchange

namespace Aquinas.JusticeAndLoans

/-- II-II.78.1, co. Aquinas argues that in a consumptive loan the use cannot be priced as an independent thing in addition to the thing itself. -/
theorem one_compensable_transfer_cannot_be_priced_twice_at_its_full_value
    (principal : Nat) (positiveValue : 0 < principal) :
    ¬ JusticeAndRight.MeetsDue principal (principal + principal) := by
  unfold JusticeAndRight.MeetsDue
  omega

/-- II-II.78.2, co.. Aquinas distinguishes compensation owed by an express or tacit agreement from a gift that could be given freely without any such obligation. -/
theorem a_gratuitous_gift_is_distinguished_from_a_price_exacted_for_a_loan
    {G : Type}
    (freelyGiven owedByLoan exactedAsPrice : G → Prop)
    (gift : G)
    (generosity : freelyGiven gift)
    (noDebt : ¬ owedByLoan gift)
    (bargain : ∀ g, exactedAsPrice g → owedByLoan g) :
    freelyGiven gift ∧ ¬ exactedAsPrice gift := ⟨generosity, fun h => noDebt (bargain gift h)⟩

/-- II-II.78.3, co.. Aquinas distinguishes the yield of land that belongs to another from a gain attributable to the user’s own industry. -/
theorem the_fruit_of_anothers_property_and_the_product_of_work_have_different_grounds
    {G S : Type}
    (source : G → S)
    (crop earnings : G)
    (land industry : S)
    (fruit : source crop = land)
    (work : source earnings = industry)
    (distinction : land ≠ industry) :
    crop ≠ earnings := fun h => distinction (fruit.symm.trans ((congrArg source h).trans work))

/-- II-II.78.4, co.. Aquinas distinguishes inducing another to do wrong from seeking necessary assistance where the lender was already disposed to act. -/
theorem receiving_a_loan_for_relief_need_not_intend_or_induce_the_lenders_wrong
    {A : Type}
    (seeksRelief inducesWrong sharesWrongByInducement : A → Prop)
    (request : A)
    (need : seeksRelief request)
    (noInducement : ¬ inducesWrong request)
    (participation : ∀ a, sharesWrongByInducement a → inducesWrong a) :
    seeksRelief request ∧ ¬ sharesWrongByInducement request := ⟨need, fun h => noInducement (participation request h)⟩

end Aquinas.JusticeAndLoans
