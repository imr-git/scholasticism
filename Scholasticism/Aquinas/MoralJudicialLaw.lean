import Scholasticism.Aquinas.MoralCeremonialObligation

namespace Aquinas.MoralJudicialLaw

/-- I-II.104.1. A provision regulating relations among people by positive institution has the two features Aquinas requires for a judicial precept. -/
theorem judicial_determinations_involve_institution_and_interpersonal_justice
    {P : Type}
    (interpersonal instituted naturalNecessity judicial : P → Prop)
    (p : P)
    (domain : interpersonal p)
    (positive : instituted p ∧ ¬ naturalNecessity p)
    (account : ∀ x, interpersonal x → instituted x → ¬ naturalNecessity x → judicial x) :
    judicial p := account p domain positive.1 positive.2

/-- I-II.104.2. A rule ordering the historical polity can take on figurative significance through belonging to the polity regarded as a figure. -/
theorem a_judicial_rule_can_be_figurative_by_consequence
    {P C : Type}
    (orders : P → C → Prop)
    (figures : C → Prop)
    (figurativeByConsequence : P → Prop)
    (p : P)
    (polity : C)
    (ordinance : orders p polity)
    (history : figures polity)
    (participation : ∀ x c, orders x c → figures c → figurativeByConsequence x) :
    figurativeByConsequence p := participation p polity ordinance history

/-- I-II.104.3. The end of the original legal obligation leaves the possibility of a later independent positive enactment of its content. -/
theorem particular_judicial_content_can_be_reenacted_under_new_authority
    {P : Type}
    (currentlyMosaic newlyEnacted currentlyBinding : P → Prop)
    (p : P)
    (expiration : ¬ currentlyMosaic p)
    (adoption : newlyEnacted p)
    (forceOfLaw : ∀ x, newlyEnacted x → currentlyBinding x) :
    currentlyBinding p ∧ ¬ currentlyMosaic p := ⟨forceOfLaw p adoption, expiration⟩

/-- I-II.104.4. Aquinas groups judicial rules by public governance, relations among citizens, relations with strangers and household relations. -/
theorem the_division_of_judicial_law_follows_social_relations
    {R : Type}
    (governance citizens foreigners household judicialDomain : R → Prop)
    (r : R)
    (division : governance r ∨ citizens r ∨ foreigners r ∨ household r)
    (first : ∀ x, governance x → judicialDomain x)
    (second : ∀ x, citizens x → judicialDomain x)
    (third : ∀ x, foreigners x → judicialDomain x)
    (fourth : ∀ x, household x → judicialDomain x) :
    judicialDomain r := division.elim (first r) (fun h => h.elim (second r) (fun k => k.elim (third r) (fourth r)))

end Aquinas.MoralJudicialLaw
