import Scholasticism.Aquinas.MoralLaw

namespace Aquinas.MoralKindsOfLaw

/-- I-II.91.1. The rational direction of the community of the universe meets the account of law and is conceived eternally by divine wisdom. -/
theorem divine_providence_implies_an_eternal_rule
    {R : Type}
    (governsUniverse ruleOfLaw divineReason eternallyConceived : R → Prop)
    (r : R)
    (providence : governsUniverse r ∧ divineReason r)
    (government : ∀ x, governsUniverse x → ruleOfLaw x)
    (eternity : ∀ x, divineReason x → eternallyConceived x) :
    ruleOfLaw r ∧ eternallyConceived r := ⟨government r providence.1, eternity r providence.2⟩

/-- I-II.91.2. The creature that receives a rational share in divine governance can direct its own actions by a participated rule. -/
theorem rational_participation_in_eternal_law_accounts_for_natural_law
    {A : Type}
    (rationalShare discerningGood directsSelf : A → Prop)
    (a : A)
    (participation : rationalShare a)
    (light : ∀ x, rationalShare x → discerningGood x)
    (selfDirection : ∀ x, discerningGood x → directsSelf x) :
    directsSelf a := selfDirection a (light a participation)

/-- I-II.91.3. A practical determination takes the form of human law
when it meets the already established public conditions. -/
theorem particular_determination_can_be_human_law
    (o : Aquinas.MoralLaw.Ordinance) (derivedByReason : o.rational)
    (common : o.forCommonGood) (authority : o.byCustodian) (public : o.promulgated) :
    Aquinas.MoralLaw.IsLaw o :=
  (Aquinas.MoralLaw.promulgation_is_required o derivedByReason common authority).2 public

/-- I-II.91.4. The supernatural end lies outside the proportion of merely natural guidance and calls for direction from God. -/
theorem revealed_direction_is_needed_for_the_supernatural_end
    {R : Type}
    (directsToGlory merelyNatural revealed : R → Prop)
    (rule : R)
    (endOfLife : directsToGlory rule)
    (proportion : ∀ x, merelyNatural x → ¬ directsToGlory x)
    (alternatives : merelyNatural rule ∨ revealed rule) :
    revealed rule := alternatives.elim (fun h => False.elim (proportion rule h endOfLife)) id

/-- I-II.91.5. Fear of penalty and love imparted by grace can distinguish stages in the instruction of one people. -/
theorem two_stages_of_one_divine_law_differ_in_mode_of_direction
    {L M : Type}
    (mode : L → M)
    (oldLaw newLaw : L)
    (fear love : M)
    (first : mode oldLaw = fear)
    (second : mode newLaw = love)
    (difference : fear ≠ love) :
    oldLaw ≠ newLaw := fun h => difference (first.symm.trans ((congrArg mode h).trans second))

/-- I-II.91.6. The rebellious inclination departs from rational rule and receives the name of law as a consequence of the loss of original justice. -/
theorem the_fomes_has_the_name_of_law_only_under_a_penal_description
    {I : Type}
    (opposesReason directlyRational penalConsequence : I → Prop)
    (fomes : I)
    (rebellion : opposesReason fomes)
    (penalty : penalConsequence fomes)
    (norm : ∀ x, directlyRational x → ¬ opposesReason x) :
    penalConsequence fomes ∧ ¬ directlyRational fomes := ⟨penalty, fun h => norm fomes h rebellion⟩

end Aquinas.MoralKindsOfLaw
