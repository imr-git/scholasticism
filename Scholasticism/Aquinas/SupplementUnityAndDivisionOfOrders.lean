import Scholasticism.Aquinas.SupplementIntegrityInAppointmentAndService

namespace Aquinas.Supplement

/-- ST Suppl. 37.1. The dignity and plurality of a power (objection 1). -/
theorem greater_dignity_rules_out_multiple_grades_only_if_dignity_sets_a_bound_on_the_number_of_participations
    (ordersCount otherCount : Nat)
    (elsewhere : otherCount = 1)
    (allegedBound : ordersCount ≤ otherCount)
    : ordersCount ≤ 1 := elsewhere ▸ allegedBound

/-- ST Suppl. 37.1. Integral parts and subjects of a genus (objection 2). -/
theorem counting_multiple_ranks_as_multiple_sacraments_requires_an_injective_assignment_from_rank_to_sacrament
    (E F : Type)
    (priesthood diaconate : E)
    (sacramentOf : E → F)
    (distinctGrades : priesthood ≠ diaconate)
    (genericDivision : ∀ x y, sacramentOf x = sacramentOf y → x = y)
    : sacramentOf priesthood ≠ sacramentOf diaconate := fun h => distinctGrades (genericDivision priesthood diaconate h)

/-- ST Suppl. 37.1. Monarchy and divided government (objection 3). -/
theorem the_excellence_of_rule_by_one_excludes_other_offices_only_if_one_ruler_must_hold_every_function_exclusively
    (E : Type)
    (church : E)
    (singleHead multipleOffices : E → Prop)
    (politicalPremise : singleHead church)
    (exclusivity : ∀ x, singleHead x → ¬ multipleOffices x)
    : ¬ multipleOffices church := exclusivity church politicalPremise

/-- ST Suppl. 37.1. Many members of one body (contrary argument 1). -/
theorem the_body_analogy_transfers_a_plurality_of_functions_to_the_church
    (E : Type)
    (naturalBody church : E)
    (models : E → E → Prop)
    (diverseFunctions : E → Prop)
    (paul : models naturalBody church)
    (bodilyOrder : diverseFunctions naturalBody)
    (analogy : ∀ x y, models x y → diverseFunctions x → diverseFunctions y)
    : diverseFunctions church := analogy naturalBody church paul bodilyOrder

/-- ST Suppl. 37.1. Priests and Levites (contrary argument 2). -/
theorem consecration_of_assistants_under_the_old_order_transfers_under_the_contrarys_comparison_of_ministries
    (E : Type)
    (oldLaw newLaw : E)
    (greater : E → E → Prop)
    (consecratesAssistants : E → Prop)
    (levites : consecratesAssistants oldLaw)
    (paulineComparison : greater newLaw oldLaw)
    (transfer : ∀ x y, greater x y → consecratesAssistants y → consecratesAssistants x)
    : consecratesAssistants newLaw := transfer newLaw oldLaw paulineComparison levites

/-- ST Suppl. 37.1. Distinction by acts (reply 1). -/
theorem powers_indexed_by_distinct_principal_acts_can_be_distinct_without_multiplying_the_sacrament
    (E F : Type)
    (first second : E)
    (principalAct : E → F)
    (differentActs : principalAct first ≠ principalAct second)
    : first ≠ second := fun h => differentActs (congrArg principalAct h)

/-- ST Suppl. 37.1. A whole of power (reply 2). -/
theorem several_distinct_grades_can_be_participations_in_one_sacramental_power
    (E F : Type)
    (priest deacon : E)
    (entirePower : F)
    (participates fullyHolds : E → F → Prop)
    (grades : priest ≠ deacon)
    (participation : participates priest entirePower ∧ participates deacon entirePower)
    (distinction : fullyHolds priest entirePower ∧ ¬ fullyHolds deacon entirePower)
    : ∃ p x y, x ≠ y ∧ participates x p ∧ participates y p ∧ fullyHolds x p ∧ ¬ fullyHolds y p := ⟨entirePower, priest, deacon, grades, participation.1, participation.2, distinction⟩

/-- ST Suppl. 37.1. The king and his ministers (reply 3). -/
theorem a_unique_holder_of_fullness_can_coexist_with_at_least_one_other_holder_of_a_participated_power
    (E : Type)
    (king minister : E)
    (fullness participates : E → Prop)
    (royal : fullness king)
    (uniqueHead : ∀ x, fullness x → x = king)
    (service : participates minister ∧ minister ≠ king)
    : fullness king ∧ ∃ x, participates x ∧ ¬ fullness x := ⟨royal, ⟨minister, service.1, fun h => service.2 (uniqueHead minister h)⟩⟩

/-- ST Suppl. 37.2. Three hierarchical actions (objection 1). -/
theorem a_three_function_classification_caps_the_number_of_orders_only_if_each_order_has_a_distinct_functional_class
    (E F : Type)
    (x y : E)
    (classOf : E → F)
    (distinctOrders : x ≠ y)
    (assumedInjection : ∀ u v, classOf u = classOf v → u = v)
    : classOf x ≠ classOf y := fun h => distinctOrders (assumedInjection x y h)

/-- ST Suppl. 37.2. Presbyters and deacons in the apostolic texts (objection 2). -/
theorem silence_about_further_named_grades_excludes_them_only_if_an_independent_name_is_required_for_every_instituted_power
    (E : Type)
    (grade : E)
    (inApostolicVocabulary institutedPower : E → Prop)
    (notNamedSeparately : ¬ inApostolicVocabulary grade)
    (catalogComplete : ∀ x, institutedPower x → inApostolicVocabulary x)
    : ¬ institutedPower grade := fun h => notNamedSeparately (catalogComplete grade h)

/-- ST Suppl. 37.2. Counting from the six other sacraments (objection 3). -/
theorem six_other_sacraments_imply_six_orders_only_with_a_one_to_one_correspondence_of_the_two_counts
    (grades otherSacraments : Nat)
    (otherCount : otherSacraments = 6)
    (correspondence : grades = otherSacraments)
    : grades = 6 := correspondence.trans otherCount

/-- ST Suppl. 37.2. An objection from nine angelic ranks (contrary argument 1). -/
theorem nine_angelic_ranks_set_a_lower_bound_on_human_grades_only_if_the_two_hierarchies_are_counted_in_the_same_respect
    (humanRanks angelRanks : Nat)
    (celestial : angelRanks = 9)
    (comparability : angelRanks ≤ humanRanks)
    : 9 ≤ humanRanks := celestial ▸ comparability

/-- ST Suppl. 37.2. The psalmist as a proposed further order (contrary argument 2). -/
theorem proclamation_of_a_distinct_genre_gives_a_distinct_order_only_if_the_liturgical_assignment_is_an_independent_grade
    (E : Type)
    (psalmody : E)
    (distinctLiteraryMinistry properOrder : E → Prop)
    (psalms : distinctLiteraryMinistry psalmody)
    (proposedEquivalence : ∀ x, distinctLiteraryMinistry x → properOrder x)
    : properOrder psalmody := proposedEquivalence psalmody psalms

/-- ST Suppl. 37.2. Charisms distributed among different people. -/
theorem charisms_cannot_be_individually_necessary_for_each_grade_if_one_recipient_can_hold_all_grades_without_all_charisms
    (E F : Type)
    (person : E)
    (receivesGrade hasAssignedGift : E → F → Prop)
    (omitted : F)
    (allGrades : ∀ g, receivesGrade person g)
    (notEveryGift : ¬ hasAssignedGift person omitted)
    : ¬ (∀ p g, receivesGrade p g → hasAssignedGift p g) := fun h => notEveryGift (h person omitted (allGrades omitted))

/-- ST Suppl. 37.2. Hierarchical operations and their overlap. -/
theorem a_shared_hierarchical_operation_cannot_exclusively_identify_one_angelic_grade
    (E F : Type)
    (higher lower : E)
    (actOfHierarchy : F)
    (exercises : E → F → Prop)
    (distinctRanks : higher ≠ lower)
    (sharedOperation : exercises higher actOfHierarchy ∧ exercises lower actOfHierarchy)
    : ¬ (∀ x y a, exercises x a → exercises y a → x = y) := fun h => distinctRanks (h higher lower actOfHierarchy sharedOperation.1 sharedOperation.2)

/-- ST Suppl. 37.2. The seven gifts within each grade. -/
theorem one_grade_receiving_the_whole_sevenfold_gift_defeats_an_exclusive_one_gift_per_grade_classification
    (E F : Type)
    (grade : E)
    (wisdom fear : F)
    (bestowedIn : F → E → Prop)
    (distinct : wisdom ≠ fear)
    (wholeGift : ∀ g, bestowedIn g grade)
    : ¬ (∀ x y r, bestowedIn x r → bestowedIn y r → x = y) := fun h => distinct (h wisdom fear grade (wholeGift wisdom) (wholeGift fear))

inductive EucharisticMinistryGrade where
  | porter | reader | exorcist | acolyte | subdeacon | deacon | priest
  deriving DecidableEq

inductive TaskAroundTheEucharist where
  | regulateEntry | instructCatechumens | removeImpediment | presentMaterial
  | prepareVessels | assistDistribution | consecrate
  deriving DecidableEq

def principalTaskOfGrade : EucharisticMinistryGrade → TaskAroundTheEucharist
  | .porter => .regulateEntry
  | .reader => .instructCatechumens
  | .exorcist => .removeImpediment
  | .acolyte => .presentMaterial
  | .subdeacon => .prepareVessels
  | .deacon => .assistDistribution
  | .priest => .consecrate

def ministerForPrincipalTask : TaskAroundTheEucharist → EucharisticMinistryGrade
  | .regulateEntry => .porter
  | .instructCatechumens => .reader
  | .removeImpediment => .exorcist
  | .presentMaterial => .acolyte
  | .prepareVessels => .subdeacon
  | .assistDistribution => .deacon
  | .consecrate => .priest

theorem the_seven_ministries_correspond_bijectively_to_the_eucharistic_tasks_distinguished_in_the_answer :
    (∀ grade, ministerForPrincipalTask (principalTaskOfGrade grade) = grade) ∧
    (∀ task, principalTaskOfGrade (ministerForPrincipalTask task) = task) := by
  constructor
  · intro grade
    cases grade <;> rfl
  · intro task
    cases task <;> rfl

/-- ST Suppl. 37.2. Three classes and seven grades (reply 1). -/
theorem one_hierarchical_class_can_contain_several_sacramental_grades
    (E F : Type)
    (deacon porter : E)
    (dionysianClass : E → F)
    (different : deacon ≠ porter)
    (oneLowerMinistry : dionysianClass deacon = dionysianClass porter)
    : ¬ (∀ x y, dionysianClass x = dionysianClass y → x = y) := fun h => different (h deacon porter oneLowerMinistry)

/-- ST Suppl. 37.2. Implicit and explicit division of ministries (reply 2). -/
theorem the_same_minister_can_implicitly_possess_duties_later_assigned_to_distinct_offices
    (E F : Type)
    (deacon laterA laterB : E)
    (taskA taskB : F)
    (assigned : E → F → Prop)
    (earlier : assigned deacon taskA ∧ assigned deacon taskB)
    (later : assigned laterA taskA ∧ assigned laterB taskB)
    (distinct : laterA ≠ laterB)
    : (∃ m, assigned m taskA ∧ assigned m taskB) ∧ (∃ x y, x ≠ y ∧ assigned x taskA ∧ assigned y taskB) := ⟨⟨deacon, earlier⟩, ⟨laterA, laterB, distinct, later⟩⟩

/-- ST Suppl. 37.2. One principal sacrament (reply 3). -/
theorem multiple_grades_can_have_the_same_principal_sacrament_and_distinct_tasks
    (E F G : Type)
    (first second : E)
    (eucharist : F)
    (principalSacrament : E → F)
    (taskOf : E → G)
    (shared : principalSacrament first = eucharist ∧ principalSacrament second = eucharist)
    (distinctWork : taskOf first ≠ taskOf second)
    : ∃ x y, principalSacrament x = principalSacrament y ∧ taskOf x ≠ taskOf y := ⟨first, second, shared.1.trans shared.2.symm, distinctWork⟩

/-- ST Suppl. 37.2. Angel and human in a comparison of hierarchies (reply 4). -/
theorem agreement_in_hierarchical_functions_does_not_force_agreement_in_the_mode_of_sacramental_communication
    (E : Type)
    (human angelic : E)
    (hierarchyUsesThreeFunctions receivesBySensibleSigns : E → Prop)
    (commonDivision : hierarchyUsesThreeFunctions human ∧ hierarchyUsesThreeFunctions angelic)
    (mode : receivesBySensibleSigns human ∧ ¬ receivesBySensibleSigns angelic)
    : ¬ (∀ x y, hierarchyUsesThreeFunctions x → hierarchyUsesThreeFunctions y → (receivesBySensibleSigns x ↔ receivesBySensibleSigns y)) := fun h => mode.2 ((h human angelic commonDivision.1 commonDivision.2).mp mode.1)

/-- ST Suppl. 37.2. Singing as an attached office (reply 5). -/
theorem a_task_shared_by_the_choir_without_a_special_eucharistic_relation_can_be_an_attached_office
    (E : Type)
    (singing : E)
    (assignedTask specialEucharisticRelation properOrder : E → Prop)
    (choir : assignedTask singing)
    (noDistinctRelation : ¬ specialEucharisticRelation singing)
    (rule : ∀ x, properOrder x → specialEucharisticRelation x)
    : assignedTask singing ∧ ¬ properOrder singing := ⟨choir, fun h => noDistinctRelation (rule singing h)⟩

end Aquinas.Supplement
