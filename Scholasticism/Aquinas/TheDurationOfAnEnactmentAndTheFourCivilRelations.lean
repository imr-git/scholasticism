import Scholasticism.Aquinas.TheTwoConditionsOfJudicialLawAndTheSensesOfExodus

namespace Aquinas.TheDurationOfAnEnactmentAndTheFourCivilRelations

/-- I-II.104.3, arg. 1. Wisdom 1:15 predicates perpetuity and immortality of justice in the Latin. The objection transfers duration to what gives effect to justice. -/
theorem wisdoms_predicate_of_justice_reaches_a_particular_statute_only_through_a_further_rule_transferring_permanence
    {V P : Type}
    (justice : V)
    (statute : P)
    (perpetual immortal : V → Prop)
    (executes : P → V → Prop)
    (alwaysBinding : P → Prop)
    (wisdom : perpetual justice ∧ immortal justice)
    (judgment : executes statute justice)
    (transfer : ∀ p v, executes p v → perpetual v → alwaysBinding p) :
    immortal justice ∧ alwaysBinding statute := ⟨wisdom.2,transfer statute justice judgment wisdom.1⟩

/-- I-II.104.3, ad 1. Two states both owe justice; one institutional determination suits the first alone. This gives a counterexample to the transfer of perpetual force from end to means. -/
theorem a_continuing_obligation_of_justice_is_compatible_with_a_changed_determination_for_a_new_condition
    {S P : Type}
    (before after : S)
    (ordinance : P)
    (owesJustice : S → Prop)
    (suited binding : P → S → Prop)
    (continuity : ∀ s, owesJustice s)
    (fitness : suited ordinance before ∧ ¬ suited ordinance after)
    (firstLaw : binding ordinance before)
    (legislative : ∀ p s, binding p s → suited p s) :
    (owesJustice before ∧ owesJustice after) ∧ (binding ordinance before ∧ ¬ binding ordinance after) ∧ ¬ (∀ p, binding p before → binding p after) := by
  have ceased := fun (h : binding ordinance after) => fitness.2 (legislative ordinance after h)
  exact ⟨⟨continuity before,continuity after⟩,⟨firstLaw,ceased⟩,fun all => ceased (all ordinance firstLaw)⟩

/-- I-II.104.3, arg. 2. The objection needs the absolute duration of the human case before arguing from lesser to greater. -/
theorem the_greater_stability_of_divine_institution_would_imply_perpetuity_if_the_comparison_started_from_an_unconditional_human_perpetuity
    {P : Type}
    (human divine : P)
    (moreStable : P → P → Prop)
    (perpetual : P → Prop)
    (comparison : moreStable divine human)
    (initial : perpetual human)
    (transfer : ∀ p q, moreStable p q → perpetual q → perpetual p) :
    perpetual divine := transfer divine human comparison initial

/-- I-II.104.3, ad 2. The Aristotelian example distinguishes democracy and oligarchy. The permanence claimed for a human law is conditioned on the regime for which it was made. -/
theorem a_rule_suited_to_one_distribution_of_offices_need_not_suit_a_regime_with_a_different_governing_body
    {S P : Type}
    (democracy oligarchy : S)
    (officeRule : P)
    (peopleGovern : S → Prop)
    (fits : P → S → Prop)
    (constitutions : peopleGovern democracy ∧ ¬ peopleGovern oligarchy)
    (law : fits officeRule democracy)
    (condition : ∀ s, fits officeRule s → peopleGovern s) :
    (fits officeRule democracy ∧ ¬ fits officeRule oligarchy) ∧ ¬ (∀ p, fits p democracy → fits p oligarchy) := by
  have different := fun (h : fits officeRule oligarchy) => constitutions.2 (condition oligarchy h)
  exact ⟨⟨law,different⟩,fun all => different (all officeRule law)⟩

/-- I-II.104.3, arg. 3. The objection argues from the weak former command in Hebrews 7 and the limits of outward observances in Hebrews 9. The proposed equivalence between continued obligation and efficacy is added separately. -/
theorem efficacy_for_equitable_relations_and_inability_to_perfect_conscience_apply_to_different_legal_ends_in_the_objection_from_hebrews
    {R E : Type}
    (rite civilRule : R)
    (conscience equity : E)
    (achieves : R → E → Prop)
    (binding : R → Prop)
    (hebrews : ¬ achieves rite conscience)
    (civilEffect : achieves civilRule equity)
    (extension : ∀ r, achieves r equity → binding r) :
    (¬ achieves rite conscience ∧ achieves civilRule equity) ∧ binding civilRule := ⟨⟨hebrews,civilEffect⟩,extension civilRule civilEffect⟩

/-- I-II.104.3, ad 3. Aquinas invokes the removal of the former distinction between Jew and Gentile in Christ. Utility in a prior arrangement and present binding force are distinct claims. -/
theorem a_rule_that_marked_off_one_people_could_have_served_equity_there_without_remaining_the_measure_of_membership_in_christ
    {S R : Type}
    (former inChrist : S)
    (ordinance : R)
    (distinctMembership : S → Prop)
    (ordersEquitably bindsAsFormer : R → S → Prop)
    (formerOrder : distinctMembership former ∧ ordersEquitably ordinance former)
    (unity : ¬ distinctMembership inChrist)
    (condition : ∀ r s, bindsAsFormer r s → distinctMembership s) :
    ordersEquitably ordinance former ∧ ¬ bindsAsFormer ordinance inChrist ∧ former ≠ inChrist := by
  exact ⟨formerOrder.2,fun h => unity (condition ordinance inChrist h),fun eq => unity (eq ▸ formerOrder.1)⟩

/-- I-II.104.3, s. c.. Hebrews 7:12 connects transfer of priesthood with transfer of law. The counterargument explicitly makes the latter reach the whole earlier law. -/
theorem the_transfer_from_aaron_to_christ_reaches_the_civil_rules_under_the_reading_of_hebrews_that_transfers_the_whole_law
    {P : Type}
    (rule : P)
    (officeTransferred wholeLawTransferred : Prop)
    (belonged bindingAsBefore : P → Prop)
    (priesthood : officeTransferred)
    (hebrews : officeTransferred → wholeLawTransferred)
    (statute : belonged rule)
    (reach : ∀ p, wholeLawTransferred → belonged p → ¬ bindingAsBefore p) :
    wholeLawTransferred ∧ ¬ bindingAsBefore rule := ⟨hebrews priesthood,reach rule (hebrews priesthood) statute⟩

/-- I-II.104.3, co.. The intrinsic content of a civil determination need not make any assertion about a future Christ. Aquinas assesses separately the intention to follow an ordinance as binding from its Mosaic institution. -/
theorem a_new_enactment_can_bind_without_renewing_the_old_polity_while_an_assertion_of_mosaic_authority_presupposes_that_polity
    {P : Type}
    (statute : P)
    (currentMosaic enacted binds assertsOldOrder falselyProfesses : P → Prop)
    (earlierOrderEndures : Prop)
    (ceased : ¬ currentMosaic statute)
    (consent : enacted statute)
    (civilForce : ∀ p, enacted p → binds p)
    (profession : ∀ p, assertsOldOrder p → (¬ earlierOrderEndures → falselyProfesses p))
    (fulfillment : ¬ earlierOrderEndures) :
    (binds statute ∧ ¬ currentMosaic statute) ∧ (assertsOldOrder statute → falselyProfesses statute) ∧ ¬ (∀ p, binds p → currentMosaic p) := by
  have newLaw := Aquinas.MoralJudicialLaw.particular_judicial_content_can_be_reenacted_under_new_authority currentMosaic enacted binds statute ceased consent civilForce
  exact ⟨newLaw,fun h => profession statute h fulfillment,fun all => newLaw.2 (all statute newLaw.1)⟩

/-- I-II.104.4, arg. 1. The objection appeals to the indefinitely many things people use and exchange. It works if discrimination of things requires a corresponding discrimination of classes. -/
theorem a_classification_with_a_distinct_class_for_each_transaction_would_need_as_many_classes_as_there_are_transactions
    {C K : Type}
    (group : C → K)
    (distinctClasses : C → C → Prop)
    (discrimination : ∀ x y, x ≠ y → distinctClasses x y)
    (separate : ∀ x y, distinctClasses x y → group x ≠ group y) :
    ∀ x y, group x = group y → x = y := by
  intro x y eq
  apply Classical.byContradiction
  intro neq
  exact separate x y (discrimination x y neq) eq

/-- I-II.104.4, arg. 2. The objection proposes to carry the division of moral duties by the Decalogue through to their statutory determinations. -/
theorem classifying_each_judicial_determination_by_its_parent_command_would_force_the_same_division_only_if_no_second_basis_of_classification_were_allowed
    {C P K : Type}
    (first second : P)
    (parent : P → C)
    (moralClass : C → K)
    (judicialClass : P → K)
    (shared : parent first = parent second)
    (transfer : ∀ p, judicialClass p = moralClass (parent p)) :
    judicialClass first = judicialClass second := by
  rw [transfer first, transfer second, shared]

/-- I-II.104.4, ad 2. A moral classification follows the basic commands. For instituted determinations the parties related provide a second principle of division. -/
theorem sharing_a_moral_end_does_not_force_two_instituted_rules_relating_different_parties_to_have_the_same_judicial_class
    {P C R : Type}
    (civic household : P)
    (parent : P → C)
    (relation group : P → R)
    (sameEnd : parent civic = parent household)
    (differentParties : relation civic ≠ relation household)
    (scheme : ∀ p, group p = relation p) :
    (parent civic = parent household ∧ group civic ≠ group household) ∧ ¬ (∀ x y, parent x = parent y → group x = group y) := by
  have distinct : group civic ≠ group household := by simpa only [scheme] using differentParties
  exact ⟨⟨sameEnd,distinct⟩,fun all => distinct (all civic household sameEnd)⟩

/-- I-II.104.4, arg. 3. Sacrifice and observance supply explicit titles on the ceremonial side. The objector makes this an indispensable condition of any division. -/
theorem the_missing_names_of_civil_subclasses_would_exclude_a_division_only_if_a_division_required_express_titles
    {C : Type}
    (civil ritual : C)
    (hasTitles divisible : C → Prop)
    (contrastDatum : hasTitles ritual ∧ ¬ hasTitles civil)
    (necessary : ∀ c, divisible c → hasTitles c) :
    hasTitles ritual ∧ ¬ divisible civil := ⟨contrastDatum.1,fun h => contrastDatum.2 (necessary civil h)⟩

/-- I-II.104.4, ad 3. Aquinas points to the actual subjects the law regulates. The example identifies a recoverable difference of class without a requirement of express titles. -/
theorem the_purposes_of_selecting_officers_and_receiving_strangers_disclose_a_division_even_without_statutory_names_for_its_classes
    {P K : Type}
    (appointment hospitality : P)
    (publicOffice guest : K)
    (subject : P → K)
    (titlesExplicit : Prop)
    (contents : subject appointment = publicOffice ∧ subject hospitality = guest)
    (classes : publicOffice ≠ guest)
    (silence : ¬ titlesExplicit) :
    subject appointment ≠ subject hospitality ∧ ¬ (subject appointment ≠ subject hospitality → titlesExplicit) := by
  have distinct : subject appointment ≠ subject hospitality := fun eq => classes (contents.1.symm.trans (eq.trans contents.2))
  exact ⟨distinct,fun h => silence (h distinct)⟩

/-- I-II.104.4, s. c.. The counterauthority argues from the need for distinction wherever there is order. A strict ordering relation witnesses a difference between the positions occupied. -/
theorem the_practical_order_of_the_law_requires_at_least_one_distinction_between_the_positions_it_assigns
    {P : Type}
    (ruler subject : P)
    (precedes : P → P → Prop)
    (assignment : precedes ruler subject)
    (strict : ∀ p, ¬ precedes p p) :
    ruler ≠ subject ∧ (∃ x y, x ≠ y ∧ precedes x y) := by
  have dif : ruler ≠ subject := fun eq => strict _ (eq ▸ assignment)
  exact ⟨dif,ruler,subject,dif,assignment⟩

inductive CivilRelation where
  | government | fellowCitizen | outsider | household
  deriving DecidableEq
inductive CivilMatter where
  | appointOffice | honorOffice | buy | adjudicate | receiveGuest | publicDealingsAbroad | parentalCare | marriage
  deriving DecidableEq

def relation : CivilMatter → CivilRelation
  | .appointOffice | .honorOffice => .government
  | .buy | .adjudicate => .fellowCitizen
  | .receiveGuest | .publicDealingsAbroad => .outsider
  | .parentalCare | .marriage => .household

/-- I-II.104.4, co. Selection of rulers, buying, reception of strangers and parental care represent four different relations. Distinct rules about office can have the same governmental class. -/
theorem all_four_civil_relations_have_representatives_and_a_single_relation_can_order_distinct_enactments :
    (∀ k : CivilRelation, ∃ m : CivilMatter, relation m = k) ∧
    (relation .appointOffice = relation .honorOffice ∧ CivilMatter.appointOffice ≠ .honorOffice) ∧
    relation .buy ≠ relation .receiveGuest ∧ relation .receiveGuest ≠ relation .parentalCare := by
  constructor
  · intro k
    cases k with
    | government => exact ⟨.appointOffice, rfl⟩
    | fellowCitizen => exact ⟨.buy, rfl⟩
    | outsider => exact ⟨.receiveGuest, rfl⟩
    | household => exact ⟨.parentalCare, rfl⟩
  · decide

/-- I-II.104.4, ad 1. For each natural number a separately indexed sale falls under the fellow-citizen relation, and that family has no last member. The fourfold division still includes the distinct relation of receiving a stranger. -/
theorem indefinitely_many_transactions_can_be_assigned_to_a_single_relation_without_exhausting_the_other_three :
    (∀ index : Nat, ∃ later : Nat, index < later ∧
      ((later, CivilMatter.buy) : Nat × CivilMatter) ≠ (index, CivilMatter.buy) ∧
      relation (later, CivilMatter.buy).2 = CivilRelation.fellowCitizen) ∧
    relation .receiveGuest ≠ relation .buy := by
  constructor
  · intro index
    refine ⟨index + 1, Nat.lt_succ_self index, ?_, rfl⟩
    intro eq
    exact Nat.succ_ne_self index (congrArg Prod.fst eq)
  · decide

end Aquinas.TheDurationOfAnEnactmentAndTheFourCivilRelations
