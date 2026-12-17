import Scholasticism.Aquinas.SupplementFreedomForOfficeAndTheSignOfPeace

namespace Aquinas.Supplement

inductive LevelOfPromotion where
  | minorOrders | majorOrders | episcopalCare
  deriving DecidableEq

inductive StrengthOfDiscernmentRequirement where
  | fitting | precept | constitutive
  deriving DecidableEq

def discernmentRequiredFor : LevelOfPromotion → StrengthOfDiscernmentRequirement
  | .minorOrders => .fitting
  | .majorOrders => .precept
  | .episcopalCare => .constitutive

theorem the_historical_account_assigns_three_different_strengths_to_the_need_for_present_discernment
    (grade : LevelOfPromotion) :
    (discernmentRequiredFor grade = .fitting ↔ grade = .minorOrders) ∧
    (discernmentRequiredFor grade = .precept ↔ grade = .majorOrders) ∧
    (discernmentRequiredFor grade = .constitutive ↔ grade = .episcopalCare) := by
  cases grade <;> decide

/-- ST Suppl. 39.5. Whose fault could be imputed (objection 1). -/
theorem a_rule_against_inherited_guilt_bars_a_disciplinary_impediment_only_if_the_impediment_imputes_the_parents_fault
    (E : Type)
    (child : E)
    (bearsParentalGuilt subjectToHistoricalImpediment : E → Prop)
    (noInheritedBlame : ¬ bearsParentalGuilt child)
    (objectionPremise : ∀ x, subjectToHistoricalImpediment x → bearsParentalGuilt x)
    : ¬ subjectToHistoricalImpediment child := fun h => noInheritedBlame (objectionPremise child h)

/-- ST Suppl. 39.5. An objection comparing one’s own acts with a parent’s (objection 2). -/
theorem failure_of_a_bar_for_every_prior_personal_fault_excludes_a_birth_based_bar_only_under_the_proposed_comparative_rule
    (E : Type)
    (candidate : E)
    (barredForPersonalAct barredForParentage : E → Prop)
    (ownCase : ¬ barredForPersonalAct candidate)
    (comparative : ∀ x, barredForParentage x → barredForPersonalAct x)
    : ¬ barredForParentage candidate := fun h => ownCase (comparative candidate h)

/-- ST Suppl. 39.5. The contrary’s reading of Deuteronomy (contrary argument 1). -/
theorem the_argument_from_deuteronomy_requires_a_transfer_from_the_ancient_assembly_to_ecclesial_promotion
    (E : Type)
    (candidate : E)
    (excludedFromAncientAssembly historicallyEligible : E → Prop)
    (citedReading : excludedFromAncientAssembly candidate)
    (transfer : ∀ x, historicallyEligible x → ¬ excludedFromAncientAssembly x)
    : ¬ historicallyEligible candidate := fun h => transfer candidate h citedReading

/-- ST Suppl. 39.5. A disciplinary condition and personal guilt (reply 1). -/
theorem a_birth_related_disciplinary_impediment_need_not_impute_parents_moral_fault_to_a_child
    (E : Type)
    (candidate : E)
    (historicallyIrregular guiltyOfParentsAct : E → Prop)
    (historicalRule : historicallyIrregular candidate)
    (noImputation : ¬ guiltyOfParentsAct candidate)
    : ¬ (∀ x, historicallyIrregular x → guiltyOfParentsAct x) := fun h => noImputation (h candidate historicalRule)

/-- ST Suppl. 39.5. Acts and circumstances received at birth (reply 2). -/
theorem repentance_can_change_the_status_of_a_chosen_act_without_changing_a_fact_about_ones_birth
    (E : Type)
    (earlierAct birthCircumstance : E)
    (alterableByRepentance : E → Prop)
    (treatment : alterableByRepentance earlierAct)
    (pastFact : ¬ alterableByRepentance birthCircumstance)
    : earlierAct ≠ birthCircumstance ∧ ¬ (∀ x, alterableByRepentance x) := ⟨fun h => pastFact (h ▸ treatment), fun h => pastFact (h birthCircumstance)⟩

/-- ST Suppl. 39.6. The objection to adding affliction (objection 1). -/
theorem the_prohibition_on_adding_affliction_reaches_exclusion_from_office_only_if_that_exclusion_counts_as_a_further_affliction
    (E : Type)
    (candidate : E)
    (afflicted barred furtherAffliction : E → Prop)
    (condition : afflicted candidate)
    (inferredEffect : ∀ x, afflicted x → barred x → furtherAffliction x)
    (principle : ∀ x, afflicted x → ¬ furtherAffliction x)
    : ¬ barred candidate := fun h => principle candidate condition (inferredEffect candidate condition h)

/-- ST Suppl. 39.6. A comparison with the use of reason (objection 2). -/
theorem the_case_of_ordination_before_discretion_supports_an_analogy_only_if_less_important_requirements_transfer_uniformly
    (E : Type)
    (ageCase bodyCase : E)
    (lesserRequirementThan : E → E → Prop)
    (canReceive : E → Prop)
    (comparison : lesserRequirementThan bodyCase ageCase)
    (instanceOfPermission : canReceive ageCase)
    (transfer : ∀ x y, lesserRequirementThan x y → canReceive y → canReceive x)
    : canReceive bodyCase := transfer bodyCase ageCase comparison instanceOfPermission

/-- ST Suppl. 39.6. Comparison with the ancient ministry (contrary argument 1). -/
theorem the_case_for_a_stronger_restriction_needs_a_continuity_rule_between_the_two_ministries
    (E : Type)
    (oldLaw newLaw : E)
    (greaterRitualDemand : E → E → Prop)
    (appliesRestriction : E → Prop)
    (earlier : appliesRestriction oldLaw)
    (comparative : greaterRitualDemand newLaw oldLaw)
    (transfer : ∀ x y, greaterRitualDemand x y → appliesRestriction y → appliesRestriction x)
    : appliesRestriction newLaw := transfer newLaw oldLaw comparative earlier

end Aquinas.Supplement
