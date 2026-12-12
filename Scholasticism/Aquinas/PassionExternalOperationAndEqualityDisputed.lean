import Scholasticism.Aquinas.ImmediateClaimsAndTheReachOfJusticeDisputed

namespace Aquinas.PassionExternalOperationAndEqualityDisputed

/-- II-II.58.9, arg. 1. The objection takes the Ethics on pleasure and sorrow as a general account of proper matter and includes justice among moral virtues. -/
theorem reading_pleasure_and_sorrow_as_the_proper_matter_of_every_moral_virtue_would_apply_that_reading_to_justice
    {V : Type}
    (moral hasPassionAsMatter : V → Prop)
    (justice : V)
    (standing : moral justice)
    (reading : ∀ v, moral v → hasPassionAsMatter v) :
    hasPassionAsMatter justice := reading justice standing

/-- II-II.58.9, arg. 2. The objector moves from examples of actions caused by disordered desire to the necessity of rightly ordered passions for just exterior conduct. -/
theorem the_claim_that_any_disordered_passion_makes_an_outward_deed_unjust_would_make_passional_rectitude_necessary_for_just_dealing
    {A : Type}
    (disorderedPassion justDealing : A → Prop)
    (deed : A)
    (proposedNecessity : ∀ a, disorderedPassion a → ¬ justDealing a)
    (rightDeed : justDealing deed) :
    ¬ disorderedPassion deed := fun h => proposedNecessity deed h rightDeed

/-- II-II.58.9, arg. 3. The objector transfers the wider scope of legal justice to particular justice through their common relation to another. -/
theorem giving_particular_justice_the_full_range_of_legal_justice_would_include_the_acts_of_virtues_concerned_with_passions
    {A : Type}
    (concernsPassion reachedByLegal reachedByParticular : A → Prop)
    (regulation : A)
    (passion : concernsPassion regulation)
    (commonScope : reachedByLegal regulation)
    (proposedTransfer : ∀ a, reachedByLegal a → reachedByParticular a) :
    ∃ a, concernsPassion a ∧ reachedByParticular a := ⟨regulation, passion, proposedTransfer regulation commonScope⟩

/-- II-II.58.9, s. c.. The contrary calls operations the matter of justice. The earlier article-level result supplies a case in which the due stays fixed across differing feelings. -/
theorem aristotles_description_of_justice_by_operations_can_hold_while_two_different_feelings_accompany_the_same_due
    {S G D : Type}
    (due : S → G)
    (feeling : S → D)
    (first second : S)
    (debt : due first = due second)
    (passion : feeling first ≠ feeling second) :
    ¬ (∀ x y, due x = due y → feeling x = feeling y) := Aquinas.JusticeAsVirtue.an_inward_passion_need_not_alter_an_external_due due feeling first second debt passion

/-- II-II.58.9, ad 1. Aquinas distinguishes pleasure or sorrow consequent on virtuous action from the proper matter of the virtue. His positive example is taking joy in just operations. -/
theorem rejoicing_in_a_just_deed_as_its_consequence_leaves_open_which_object_specifies_the_deed
    {A O : Type}
    (properMatter consequence : A → O)
    (justDeed : A)
    (payment joy : O)
    (externalTerm : properMatter justDeed = payment)
    (delight : consequence justDeed = joy)
    (distinction : payment ≠ joy) :
    properMatter justDeed ≠ consequence justDeed := fun h => distinction (externalTerm.symm.trans (h.trans delight))

inductive ConductCase where
  | maliciousTaking | unactedDesire

def acquisitiveDesire : ConductCase → Prop
  | .maliciousTaking => False
  | .unactedDesire => True

def wrongfulTaking : ConductCase → Prop
  | .maliciousTaking => True
  | .unactedDesire => False

/-- II-II.58.9, ad 2. The distinct causal and external descriptions fail both implications. -/
theorem acquisitive_desire_and_wrongful_taking_can_each_occur_without_the_other :
    (¬ ∀ a, acquisitiveDesire a → wrongfulTaking a) ∧
    (¬ ∀ a, wrongfulTaking a → acquisitiveDesire a) :=
  ⟨fun h => h .unactedDesire True.intro, fun h => h .maliciousTaking True.intro⟩

/-- II-II.58.9, ad 3. The reply distinguishes the common good as an end of the community’s members from the individual neighbor’s claim that specifies particular justice. -/
theorem the_common_good_can_be_a_further_end_of_an_interior_disposition_without_making_it_a_due_to_a_particular_neighbor
    {A : Type}
    (servesCommonGood settlesPersonalClaim : A → Prop)
    (selfDiscipline : A)
    (civicOrder : servesCommonGood selfDiscipline)
    (noPersonalClaim : ¬ settlesPersonalClaim selfDiscipline) :
    ¬ (∀ a, servesCommonGood a → settlesPersonalClaim a) := fun h => noPersonalClaim (h selfDiscipline civicOrder)

/-- II-II.58.10, arg. 1. The objection takes the definition of moral virtue from the Ethics and presumes a real mean could not also be a rational mean. -/
theorem excluding_a_mean_of_the_thing_from_the_mean_of_reason_would_exclude_it_from_justice_as_a_moral_virtue
    {V : Type}
    (moral rationalMean realMean : V → Prop)
    (justice : V)
    (virtue : moral justice)
    (ethics : ∀ v, moral v → rationalMean v)
    (separation : ∀ v, rationalMean v → ¬ realMean v) :
    ¬ realMean justice := separation justice (ethics justice virtue)

/-- II-II.58.10, arg. 2. The objection transfers the absence of excess in every-way-good virtues to external goods with which justice deals. -/
theorem if_every_good_called_simply_good_admitted_no_excess_then_a_mean_between_excess_and_defect_would_be_unavailable
    {G : Type}
    (simplyGood admitsExcess hasExternalMean : G → Prop)
    (matter : G)
    (ethics : simplyGood matter)
    (univocalReading : ∀ g, simplyGood g → ¬ admitsExcess g)
    (contrast : ∀ g, hasExternalMean g → admitsExcess g) :
    ¬ hasExternalMean matter := fun h => univocalReading matter ethics (contrast matter h)

/-- II-II.58.10, arg. 3. The objection treats variation with the persons involved as evidence against an external mean. The proof establishes the variation under its stated premises. -/
theorem one_outward_description_can_receive_different_measures_under_different_relations
    {P D : Type}
    (appropriateMeasure : P → D)
    (first second : P)
    (variedClaims : appropriateMeasure first ≠ appropriateMeasure second) :
    ¬ (∀ x y, appropriateMeasure x = appropriateMeasure y) := fun h => variedClaims (h first second)

/-- II-II.58.10, s. c. A symmetric excess and shortfall determine an arithmetic mean. -/
theorem equal_and_opposite_deviations_from_an_external_due_preserve_twice_that_due
    (due step : Nat) (withinClaim : step ≤ due) :
    (due + step) + (due - step) = due + due := by omega

/-- II-II.58.10, ad 1. Use the previously established characterization as an inference rule. -/
theorem reason_can_identify_exact_repayment_by_ruling_out_both_defect_and_excess
    (due award : Nat) (noDefect : ¬ award < due) (noExcess : ¬ due < award) :
    Aquinas.JusticeAndRight.MeetsDue due award :=
  (Aquinas.JusticeAsVirtue.the_external_mean_is_neither_excess_nor_defect due award).2
    ⟨noDefect, noExcess⟩

/-- II-II.58.10, ad 2. Aquinas contrasts the goodness of virtue in every respect with the goodness of goods such as wealth or honor, which admit misuse. -/
theorem a_good_in_its_nature_can_be_used_badly_and_so_does_not_meet_the_condition_of_goodness_in_every_respect
    {G U : Type}
    (naturallyGood : G → Prop)
    (appropriate : G → U → Prop)
    (wealth : G)
    (abuse : U)
    (goodOfKind : naturallyGood wealth)
    (misuse : ¬ appropriate wealth abuse) :
    naturallyGood wealth ∧ ¬ (∀ u, appropriate wealth u) := ⟨goodOfKind, fun h => misuse (h abuse)⟩

/-- II-II.58.10, ad 3. Aquinas replies that the relation involved in the injury is itself different. The model identifies a condition on the public standard under which its application yields two measures. -/
theorem applying_one_rule_to_different_objective_relations_can_yield_different_measures_of_redress
    {I R D : Type}
    (relation : I → R)
    (redress : R → D)
    (first second : I)
    (differentRelations : relation first ≠ relation second)
    (distinguishes : ∀ r s, redress r = redress s → r = s) :
    redress (relation first) ≠ redress (relation second) := fun h => differentRelations (distinguishes _ _ h)

end Aquinas.PassionExternalOperationAndEqualityDisputed
