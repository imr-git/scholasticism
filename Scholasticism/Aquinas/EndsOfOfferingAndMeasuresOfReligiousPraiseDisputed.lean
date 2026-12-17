import Scholasticism.Aquinas.OneGroundOfHonorAndTheScopeOfSacrificeDisputed

namespace Aquinas.EndsOfOfferingAndMeasuresOfReligiousPraiseDisputed

/-- II-II.81.5, arg. 1. The objection cites worship through faith, hope and charity. Turning this into the classification of religion requires every virtue participating in worship to have the same theological status. -/
theorem augustines_ascription_of_worship_to_the_theological_virtues_does_not_by_itself_exclude_a_commanded_act
    {V : Type}
    (participatesInWorship theological : V → Prop)
    (religion : V)
    (work : participatesInWorship religion)
    (widerAssumption : ∀ v, participatesInWorship v → theological v) :
    theological religion := widerAssumption religion work

/-- II-II.81.5, arg. 2. The objector moves from exclusive direction toward God to having God as object. That additional identification supplies the middle term of the argument. -/
theorem the_objection_from_a_sole_divine_end_requires_identifying_an_end_with_an_immediate_object
    {V : Type}
    (directedToGod godAsObject theological : V → Prop)
    (religion : V)
    (direction : directedToGod religion)
    (identification : ∀ v, directedToGod v → godAsObject v)
    (criterion : ∀ v, godAsObject v → theological v) :
    theological religion := criterion religion (identification religion direction)

/-- II-II.81.5, arg. 3. The objector rules out an intellectual virtue by its object and a moral virtue by the alleged absence of excess. The remaining branch follows only given both exclusions. -/
theorem the_objection_by_elimination_uses_an_exhaustive_division_and_two_distinct_exclusions
    {V : Type}
    (intellectual moral theological : V → Prop)
    (religion : V)
    (division : intellectual religion ∨ moral religion ∨ theological religion)
    (firstExcluded : ¬ intellectual religion)
    (secondExcluded : ¬ moral religion) :
    theological religion := division.elim (fun h => False.elim (firstExcluded h)) (fun h => h.elim (fun k => False.elim (secondExcluded k)) id)

/-- II-II.81.5, s. c.. The contrary takes the classification of justice as moral and the place assigned to religion under justice. -/
theorem a_part_of_justice_falls_under_the_moral_classification_in_the_argument_of_the_contrary
    {V : Type}
    (annexedToJustice moralVirtue : V → Prop)
    (religion : V)
    (classification : annexedToJustice religion)
    (family : ∀ v, annexedToJustice v → moralVirtue v) :
    moralVirtue religion := family religion classification

/-- II-II.81.5, ad 1. The theological virtues have acts about God himself. When a theological virtue orders a particular offering toward God, its command can account for worship performed through it. -/
theorem a_virtue_concerned_with_the_end_can_direct_a_distinct_virtue_concerned_with_the_offering
    {V A : Type}
    (directs performs : V → A → Prop)
    (worshipThrough : A → V → Prop)
    (theological religion : V)
    (offering : A)
    (atEnd : directs theological offering)
    (work : performs religion offering)
    (attribution : ∀ v a, directs v a → performs religion a → worshipThrough a v) :
    worshipThrough offering theological := attribution theological offering atEnd work

/-- II-II.81.5, ad 2. The reply explicitly assigns God the role of end. The earlier object-and-end distinction shows why the objector’s identification fails. -/
theorem religion_provides_a_counterexample_to_identifying_every_divine_end_with_a_direct_divine_object
    {V : Type}
    (reachesGodAsEnd directlyHasGodAsObject : V → Prop)
    (religion : V)
    (divineHonor : reachesGodAsEnd religion)
    (objectOfCult : ¬ directlyHasGodAsObject religion) :
    ¬ (∀ v, reachesGodAsEnd v → directlyHasGodAsObject v) := Aquinas.ReligionAsVirtue.the_immediate_object_of_worship_and_the_one_honored_are_distinct_roles reachesGodAsEnd directlyHasGodAsObject religion divineHonor objectOfCult

/-- II-II.81.5, ad 3. Equal quantities of observance can differ by recipient. -/
theorem equal_quantities_of_observance_can_differ_in_fittingness_when_the_recipient_differs :
    ∃ (quantity : Bool → Nat) (fittingRecipient : Bool → Prop),
      quantity true = quantity false ∧ fittingRecipient true ∧ ¬ fittingRecipient false :=
  ⟨fun _ => 1, fun directedToGod => directedToGod = true, rfl, rfl, by decide⟩

/-- II-II.81.6, arg. 1. The objector transfers the measure of strict justice to worship. Its inference needs equality of return even when the debt exceeds the agent’s power. -/
theorem the_objection_from_equal_return_assumes_that_any_failure_of_equality_counts_against_moral_perfection
    {A : Type}
    (equalReturn reachesMoralMeasure : A → Prop)
    (worship : A)
    (unequal : ¬ equalReturn worship)
    (strictTest : ∀ a, reachesMoralMeasure a → equalReturn a) :
    ¬ reachesMoralMeasure worship := fun h => unequal (strictTest worship h)

/-- II-II.81.6, arg. 2. The objection brings Isaiah on hunger together with the psalm on God’s freedom from need. Transferring recipient need to a ranking of every gift requires an unrestricted comparison. -/
theorem the_comparison_of_giving_bread_to_the_hungry_and_worship_assumes_benefit_to_the_recipient_is_the_sole_measure
    {A : Type}
    (recipientNeed praise : A → Nat)
    (relief worship : A)
    (difference : recipientNeed worship < recipientNeed relief)
    (ranking : ∀ a b, recipientNeed a < recipientNeed b → praise a < praise b) :
    praise worship < praise relief := ranking worship relief difference

/-- II-II.81.6, arg. 3. The objection invokes Paul on the necessity of preaching. Applying that comparison to worship requires both a relation from debt to necessity and a reversal from necessity to praise. -/
theorem the_necessity_objection_passes_from_a_greater_debt_to_less_praise_in_two_steps
    {A : Type}
    (debt necessity praise : A → Nat)
    (worship other : A)
    (greaterDebt : debt other < debt worship)
    (compulsion : ∀ a b, debt a < debt b → necessity a < necessity b)
    (transfer : ∀ a b, necessity a < necessity b → praise b < praise a) :
    praise worship < praise other := transfer other worship (compulsion other worship greaterDebt)

/-- II-II.81.6, s. c.. The contrary appeals to the opening place of religious precepts in Exodus 20. A principle relating the order of precepts to their virtues supplies the ranking. -/
theorem the_order_of_the_decalogue_transfers_to_virtues_only_under_the_contrarys_rule_about_precepts
    {V : Type}
    (preceptRank virtueRank : V → Nat)
    (religion other : V)
    (exodus : preceptRank religion < preceptRank other)
    (transfer : ∀ a b, preceptRank a < preceptRank b → virtueRank a < virtueRank b) :
    virtueRank religion < virtueRank other := transfer religion other exodus

/-- II-II.81.6, ad 1. The reply places the praise of virtue in the will. An act can meet the measure of a willing response while falling short of exact repayment through inability. -/
theorem a_limit_of_power_can_prevent_equal_repayment_while_the_will_fully_offers_what_it_can
    {A : Type}
    (givesWithinPower equalsDebt fullWillingPraise : A → Prop)
    (offering : A)
    (fullWill : givesWithinPower offering)
    (limitOfPower : ¬ equalsDebt offering)
    (criterion : ∀ a, givesWithinPower a → fullWillingPraise a) :
    fullWillingPraise offering ∧ ¬ equalsDebt offering := ⟨criterion offering fullWill, limitOfPower⟩

/-- II-II.81.6, ad 2. Aquinas says that worship serves divine glory and the worshipper’s good. The benefit to the worshipper need not imply that the recipient had a need. -/
theorem a_good_received_by_the_worshipper_is_compatible_with_the_absence_of_gain_to_god
    {P A : Type}
    (benefits : A → P → Prop)
    (worship : A)
    (worshipper god : P)
    (humanGood : benefits worship worshipper)
    (divineSufficiency : ¬ benefits worship god) :
    (∃ p, benefits worship p) ∧ ¬ benefits worship god := ⟨⟨worshipper, humanGood⟩, divineSufficiency⟩

/-- II-II.81.6, ad 3. Aquinas distinguishes exceeding the obligation from willing performance of an obligation. The two grounds of praise therefore need not coincide. -/
theorem the_absence_of_supererogation_is_compatible_with_the_merit_of_a_duty_willingly_performed
    {A : Type}
    (owed voluntary supererogatory meritorious : A → Prop)
    (act : A)
    (necessity : owed act)
    (consent : voluntary act)
    (extra : ∀ a, owed a → ¬ supererogatory a)
    (merit : ∀ a, owed a → voluntary a → meritorious a) :
    meritorious act ∧ ¬ supererogatory act := ⟨merit act necessity consent, extra act necessity⟩

end Aquinas.EndsOfOfferingAndMeasuresOfReligiousPraiseDisputed
