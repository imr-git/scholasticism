import Scholasticism.Aquinas.ServiceSpeechAndRestitutionAfterAnInvalidGrantDisputed
import Scholasticism.Aquinas.PietyAndRelations

namespace Aquinas.TheUsesOfPietyAndTheNeedsOfParentsDisputed

/-- II-II.101.1, arg. 1. The objection cites Augustine on eusebeia as divine worship. Its inference about human recipients requires treating this as an exclusive definition of every use of the Latin term. -/
theorem augustines_use_of_piety_for_divine_worship_excludes_parental_piety_only_if_the_word_has_one_exclusive_use
    {R : Type}
    (addressedByPiety : R → Prop)
    (god parent : R)
    (exclusiveUse : ∀ r, addressedByPiety r → r = god)
    (distinction : parent ≠ god) :
    ¬ addressedByPiety parent := fun h => distinction (exclusiveUse parent h)

/-- II-II.101.1, arg. 2. The objection joins Gregory’s usage with Augustine’s account of who should receive mercy. To infer that no particular relationship marks the specific virtue requires identifying the extensions of those two descriptions. -/
theorem the_general_scope_of_mercy_does_not_by_itself_exclude_a_specific_debt_of_piety
    {P : Type}
    (eligibleForMercy specificDebt : P → Prop)
    (stranger : P)
    (ordinaryMercy : eligibleForMercy stranger)
    (noKinshipDebt : ¬ specificDebt stranger) :
    ¬ (∀ p, eligibleForMercy p → specificDebt p) := fun h => noKinshipDebt (h stranger ordinaryMercy)

/-- II-II.101.1, arg. 3. The objection invokes Aristotle on several forms of association and the gloss on 2 Timothy 3. The extension follows only if each such friendship supplies the relevant ground of piety. -/
theorem taking_every_basis_of_friendship_as_a_basis_of_piety_would_extend_the_term_beyond_kin_and_fellow_citizens
    {R : Type}
    (groundsFriendship groundsPiety kinOrCivic : R → Prop)
    (otherAssociation : R)
    (friendship : groundsFriendship otherAssociation)
    (different : ¬ kinOrCivic otherAssociation)
    (identification : ∀ r, groundsFriendship r → groundsPiety r) :
    ∃ r, groundsPiety r ∧ ¬ kinOrCivic r := ⟨otherAssociation, identification otherAssociation friendship, different⟩

/-- II-II.101.1, s. c.. The contrary appeals to Cicero’s description of pietas. Its scope includes relatives and friends of the country, with their classification serving as the basis for the stated duty. -/
theorem ciceros_definition_extends_office_and_care_to_people_related_by_blood_or_attached_to_country
    {P : Type}
    (kin friendOfCountry owedService : P → Prop)
    (relative ally : P)
    (family : kin relative)
    (civic : friendOfCountry ally)
    (cicero : ∀ p, kin p ∨ friendOfCountry p → owedService p) :
    owedService relative ∧ owedService ally := ⟨cicero relative (Or.inl family), cicero ally (Or.inr civic)⟩

/-- II-II.101.1, ad 1. The reply invokes Malachi 1 and the inclusion of what is lesser in the greater. The transfer permits both uses while leaving the mode of divine fatherhood distinct. -/
theorem malachis_paternal_analogy_can_explain_why_the_term_for_filial_honor_is_also_applied_to_god
    {R : Type}
    (namedByPiety : R → Prop)
    (parent god : R)
    (filial : namedByPiety parent)
    (analogicalTransfer : namedByPiety parent → namedByPiety god)
    (different : parent ≠ god) :
    ∃ r s, namedByPiety r ∧ namedByPiety s ∧ r ≠ s := ⟨parent, god, filial, analogicalTransfer filial, different⟩

/-- II-II.101.1, ad 2. Augustine explains an ordinary extension of the name to works of mercy. Their reference to divine service provides the explanation without requiring all recipients of mercy to be relatives. -/
theorem duties_of_mercy_can_be_called_pious_because_god_commands_and_accepts_them
    {A : Type}
    (workOfMercy enjoinedByGod calledPious : A → Prop)
    (alms : A)
    (mercy : workOfMercy alms)
    (mandate : ∀ a, workOfMercy a → enjoinedByGod a)
    (ordinaryUsage : ∀ a, workOfMercy a → enjoinedByGod a → calledPious a) :
    calledPious alms := ordinaryUsage alms mercy (mandate alms mercy)

/-- II-II.101.1, ad 3. Aquinas answers the comparison of associations by asking how closely each relates to the principles of one’s existence. This explains priority without denying the friendship grounded in other associations. -/
theorem the_priority_of_kinship_and_citizenship_depends_on_their_relation_to_ones_origins
    {R : Type}
    (closerToOrigin preferredInPiety : R → R → Prop)
    (kinship otherAssociation : R)
    (origin : closerToOrigin kinship otherAssociation)
    (measure : ∀ r s, closerToOrigin r s → preferredInPiety r s) :
    preferredInPiety kinship otherAssociation := measure kinship otherAssociation origin

/-- II-II.101.2, arg. 1. The objection takes the command to honor parents as exhausting its meaning in outward honor. A duty to support parents becomes excluded only on this restrictive interpretation of the command. -/
theorem the_decalogues_use_of_honor_excludes_maintenance_only_if_honor_is_limited_to_outward_recognition
    {A : Type}
    (commanded mereOutwardHonor : A → Prop)
    (maintenance : A)
    (exclusive : ∀ a, commanded a → mereOutwardHonor a)
    (materialHelp : ¬ mereOutwardHonor maintenance) :
    ¬ commanded maintenance := fun h => materialHelp (exclusive maintenance h)

/-- II-II.101.2, arg. 2. The objection cites 2 Corinthians 12 about storing up for parents. Its conclusion about current aid requires an additional implication from present support to provision for the indefinite future. -/
theorem pauls_word_about_saving_for_parents_excludes_present_support_only_if_support_implies_long_term_provision
    {P : Type}
    (mustHelpNow mustStoreUp : P → Prop)
    (child : P)
    (paul : ¬ mustStoreUp child)
    (implication : ∀ p, mustHelpNow p → mustStoreUp p) :
    ¬ mustHelpNow child := fun h => paul (implication child h)

/-- II-II.101.2, arg. 3. Aquinas’s objector moves from duties to all relatives and citizens to one uniform rule about support. A pair of different attendant needs distinguishes being owed piety from being owed current maintenance. -/
theorem shared_membership_within_the_scope_of_piety_does_not_yet_equalize_every_duty_of_support
    {P : Type}
    (duePiety dueSupport : P → Prop)
    (needyParent independentCitizen : P)
    (both : duePiety needyParent ∧ duePiety independentCitizen)
    (immediate : dueSupport needyParent)
    (independent : ¬ dueSupport independentCitizen) :
    ¬ (∀ p q, duePiety p → duePiety q → (dueSupport p ↔ dueSupport q)) := fun h => independent ((h needyParent independentCitizen both.1 both.2).mp immediate)

/-- II-II.101.2, s. c.. The contrary invokes Matthew 15. Its interpretation of the case furnishes an instance of material help within the demanded honor and so challenges the objection’s exclusive reading. -/
theorem matthews_criticism_of_withholding_help_from_parents_provides_a_case_where_honor_includes_support
    {A : Type}
    (supportsParent dueUnderHonor : A → Prop)
    (act : A)
    (help : supportsParent act)
    (matthew : dueUnderHonor act) :
    ¬ (∀ a, supportsParent a → ¬ dueUnderHonor a) := fun h => h act help matthew

/-- II-II.101.2, ad 1. Aquinas reads the scope of parental honor through Matthew 15. The earlier examination of alms and the Decalogue supplies the same form of inclusion: a work can fall under an expressly commanded kind. -/
theorem material_support_as_a_work_of_piety_can_fall_under_the_decalogues_command_of_honor
    {A K : Type}
    (expresses : A → K → Prop)
    (coveredByDecalogue : K → Prop)
    (support : A)
    (piety : K)
    (workOfPiety : expresses support piety)
    (command : coveredByDecalogue piety) :
    ∃ k, expresses support k ∧ coveredByDecalogue k := Aquinas.GiftsProportionAndProvisionDisputed.the_appeal_to_piety_in_first_timothy_connects_alms_to_the_decalogue_by_an_including_precept expresses coveredByDecalogue support piety workOfPiety command

/-- II-II.101.2, ad 2. Aquinas distinguishes immediate exigency from the standing duty of provision he assigns to a parent. The counterexample answers precisely the additional premise that the objection needs. -/
theorem present_need_can_bind_a_child_to_help_without_imposing_a_duty_to_store_up_for_the_parents_future
    {P : Type}
    (mustHelpNow mustStoreUp : P → Prop)
    (child : P)
    (presentNeed : mustHelpNow child)
    (noLongTermDuty : ¬ mustStoreUp child) :
    ¬ (∀ p, mustHelpNow p → mustStoreUp p) := fun h => noLongTermDuty (h child presentNeed)

/-- II-II.101.2, ad 3. The reply cites Cicero while distinguishing parents’ special position from provision for others according to the agent’s resources and the recipients’ circumstances. Membership does not entail an identical burden of maintenance. -/
theorem duties_to_relatives_and_citizens_can_vary_with_relationship_and_ability
    {P D : Type}
    (withinPiety : P → Prop)
    (duty : P → D)
    (parent other : P)
    (parental : withinPiety parent)
    (civic : withinPiety other)
    (proportion : duty parent ≠ duty other) :
    ¬ (∀ p q, withinPiety p → withinPiety q → duty p = duty q) := fun h => proportion (h parent other parental civic)

end Aquinas.TheUsesOfPietyAndTheNeedsOfParentsDisputed
