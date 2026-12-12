import Scholasticism.Aquinas.TheDaughtersOfAngerAndTheOmissionOfADueResponseDisputed

namespace Aquinas.CrueltyMercilessnessAndTheIntentionOfSeverityDisputed

/-- II-II.159.1, arg. 1. The objector assigns excessive penalty to injustice and thereby excludes opposition to clemency. The earlier proposition on equity and restraint supplies a good case in which both aspects belong to one decision. Assigning a standard of justice therefore need not exhaust the assessment. -/
theorem a_single_judgment_can_be_assessed_both_as_an_external_decision_and_as_an_exercise_of_restraint
    {A : Type}
    (equitable due isJustice governsLetter restrains : A → Prop)
    (decision : A)
    (equity : equitable decision)
    (right : ∀ a, equitable a → due a)
    (genus : ∀ a, due a → isJustice a)
    (statutory : ∀ a, equitable a → governsLetter a)
    (affect : restrains decision) :
    (isJustice decision ∧ governsLetter decision) ∧ restrains decision := Aquinas.EquityRestraintAndTheMotivesForRelievingHarmDisputed.the_same_mitigation_can_follow_the_lawgivers_intention_and_express_the_judges_restraint equitable due isJustice governsLetter restrains decision equity right genus statutory affect

/-- II-II.159.1, arg. 2. Jeremiah 6 associates cruelty with lack of mercy. A passage describing someone as both cruel and merciless does not entail that these predicates coincide everywhere. A distinct case of merciless neglect separates their possible extent. -/
theorem the_association_of_cruelty_with_lack_of_mercy_in_jeremiah_does_not_assign_a_unique_proper_opposite
    {A : Type}
    (cruel merciless : A → Prop)
    (cited neglect : A)
    (jeremiah : cruel cited ∧ merciless cited)
    (other : merciless neglect ∧ ¬ cruel neglect) :
    (∃ a, cruel a ∧ merciless a) ∧ ¬ (∀ a, merciless a → cruel a) := ⟨⟨cited,jeremiah⟩,fun h => other.2 (h neglect other.1)⟩

/-- II-II.159.1, arg. 3. The objection reads the Latin wording of Proverbs 11 as withholding kindness from relatives. An occurrence of the biblical term in that setting challenges a universal lexical restriction when the withholding is not itself treated as a penalty. -/
theorem casting_off_kin_supplies_an_objection_to_restricting_every_use_of_cruelty_to_an_excessive_penalty
    {A : Type}
    (calledCruel withholdsAid imposesPenalty : A → Prop)
    (caseOfKin : A)
    (proverb : calledCruel caseOfKin)
    (neglect : withholdsAid caseOfKin)
    (unpunitive : ¬ imposesPenalty caseOfKin) :
    withholdsAid caseOfKin ∧ ¬ (∀ a, calledCruel a → imposesPenalty a) := ⟨neglect,fun h => unpunitive (h caseOfKin proverb)⟩

/-- II-II.159.1, s. c.. Seneca’s contrary describes a harsh disposition in judging penalty. When it issues in undue severity, the body’s measure of clemency rules it out as clement. -/
theorem senecas_hardness_in_exacting_penalties_conflicts_with_the_measure_required_by_clemency
    {A : Type}
    (undue proportionate clement : A → Prop)
    (ruling : A)
    (excess : undue ruling)
    (measure : ∀ a, undue a → ¬ proportionate a)
    (virtue : ∀ a, clement a → proportionate a) :
    ¬ clement ruling := Aquinas.CrueltyAndClemency.undue_severity_conflicts_with_the_moderation_of_clemency undue proportionate clement ruling excess measure virtue

/-- II-II.159.1, ad 1. The reply parallels equity and clemency. The external excess offends justice while the agent’s harsh readiness to increase a penalty gives it the description of cruelty. This yields both assessments for a single case with both features. -/
theorem the_excess_in_what_is_ruled_and_the_harsh_disposition_moving_the_ruler_can_have_different_fault_descriptions
    {A : Type}
    (exceeds harsh unjust cruel : A → Prop)
    (ruling : A)
    (external : exceeds ruling)
    (inward : harsh ruling)
    (right : ∀ a, exceeds a → unjust a)
    (severity : ∀ a, harsh a → exceeds a → cruel a) :
    unjust ruling ∧ cruel ruling := ⟨right ruling external,severity ruling inward external⟩

/-- II-II.159.1, ad 2. Aquinas contrasts mercy’s positive assistance with clemency’s mitigation. The earlier common-effect result applies to those distinct immediate objects and their shared relief of a neighbor. -/
theorem a_benefit_given_and_an_excessive_burden_removed_can_both_relieve_a_neighbors_distress
    {V O E : Type}
    (immediate : V → O)
    (helps : V → E → Prop)
    (mercy clem : V)
    (relief : E)
    (objects : immediate mercy ≠ immediate clem)
    (effect : helps mercy relief ∧ helps clem relief) :
    ∃ e, helps mercy e ∧ helps clem e ∧ mercy ≠ clem := Aquinas.ClemencyAndMeekness.meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes immediate helps mercy clem relief objects effect

/-- II-II.159.1, ad 3. Aquinas first reads the word for cruel as merciless, then observes that loss of a benefit can itself function as a penalty. The second explanation brings a specific withdrawal under both descriptions. -/
theorem aquinass_second_reading_of_withdrawal_treats_loss_of_an_expected_benefit_as_a_penalty
    {A : Type}
    (withdrawn punitiveWithdrawal countedAsPenalty : A → Prop)
    (loss : A)
    (withdrawal : withdrawn loss)
    (punitive : punitiveWithdrawal loss)
    (inclusion : ∀ a, punitiveWithdrawal a → countedAsPenalty a) :
    ∃ a, withdrawn a ∧ countedAsPenalty a := ⟨loss,withdrawal,inclusion loss punitive⟩

/-- II-II.159.2, arg. 1. The objector treats cruelty and ferocity as the same excess opposed to clemency. The uniqueness inference reuses the earlier argument about proper opposition. The reply disputes that the relevant opposition is direct in both cases. -/
theorem the_unique_opposite_argument_requires_both_candidates_to_be_properly_opposed_under_the_same_description
    {V F : Type}
    (properlyOpposed : V → F → Prop)
    (cruelty ferocity : V)
    (clemency : F)
    (first : properlyOpposed cruelty clemency)
    (second : properlyOpposed ferocity clemency)
    (unique : ∀ v w f, properlyOpposed v f → properlyOpposed w f → v = w) :
    cruelty = ferocity := Aquinas.TheMeasureOfAngerThePenaltyAndTheVirtuousActDisputed.the_inference_from_a_common_opposite_requires_uniqueness_as_well_as_proper_opposition properlyOpposed cruelty ferocity clemency first second unique

/-- II-II.159.2, arg. 2. The objector connects Isidore’s severe, fierce and true through their sound and the refusal to remit. Two judgments can alike leave a ruling intact but differ in whether the agent has any regard for justice. -/
theorem isidores_wordplay_about_severity_does_not_make_similarity_in_nonremission_an_identity_of_intention
    {A : Type}
    (remits attendsJustice : A → Prop)
    (severe ferocious : A)
    (first : ¬ remits severe ∧ attendsJustice severe)
    (second : ¬ remits ferocious ∧ ¬ attendsJustice ferocious) :
    ¬ remits severe ∧ ¬ remits ferocious ∧ severe ≠ ferocious := ⟨first.1,second.1,fun eq => second.2 (eq ▸ first.2)⟩

/-- II-II.159.2, arg. 3. The objection makes laxity the common opposite of two excesses. One has to show that both excesses are being evaluated against the same standard of a due response before that comparison can identify them. -/
theorem gregorys_call_for_measured_zeal_presupposes_a_standard_against_which_excess_and_defect_are_compared
    {A : Type}
    (usesMeasure : A → Prop)
    (cruel ferocious : A)
    (measure : usesMeasure cruel)
    (excluded : ¬ usesMeasure ferocious) :
    cruel ≠ ferocious := fun h => excluded (h ▸ measure)

/-- II-II.159.2, s. c.. Seneca distinguishes the agent who disregards any fault from one who has a ground but exceeds its measure. Aquinas uses that difference to distinguish the two intentions. -/
theorem senecas_case_of_disregarding_fault_differs_from_an_excessive_response_that_takes_fault_into_account
    {A : Type}
    (considersFault excessive ignoresFault : A → Prop)
    (cruel ferocious : A)
    (ground : considersFault cruel ∧ excessive cruel)
    (disregard : ignoresFault ferocious)
    (exclusion : ∀ a, ignoresFault a → ¬ considersFault a) :
    cruel ≠ ferocious := Aquinas.CrueltyAndClemency.excessive_response_to_fault_and_delight_in_suffering_differ_in_their_object considersFault excessive ignoresFault cruel ferocious ground disregard exclusion

/-- II-II.159.2, ad 1. Aquinas makes a qualified comparison between Aristotle’s heroic virtue and the gifts of the Spirit. His suggested opposition to the gift of piety presupposes that piety in this sense belongs to the order of gifts. The earlier account establishes that classification from the Spirit’s motion. -/
theorem the_proposed_opposition_to_a_gift_of_piety_uses_the_theological_order_of_gifts
    {A : Type}
    (filialBySpirit responsive gift : A → Prop)
    (piety : A)
    (adoption : filialBySpirit piety)
    (motion : ∀ a, filialBySpirit a → responsive a)
    (account : ∀ a, responsive a → gift a) :
    gift piety := Aquinas.FilialPietyAndBeatitude.filial_reverence_moved_by_the_spirit_falls_under_the_account_of_a_gift filialBySpirit responsive gift piety adoption motion account

/-- II-II.159.2, ad 2. Aquinas reads Isidore’s expression as a qualified analogy in firmness. A severe decision may preserve what is due to justice. Such a case contradicts a universal inference from severity to disregard for justice. -/
theorem firmness_where_the_entire_penalty_remains_due_does_not_constitute_ferocity
    {A : Type}
    (maintainsDue severe ignoresJustice : A → Prop)
    (ruling : A)
    (right : maintainsDue ruling)
    (firm : severe ruling)
    (incompatibility : ∀ a, maintainsDue a → ¬ ignoresJustice a) :
    ¬ (∀ a, severe a → ignoresJustice a) := fun h => incompatibility ruling right (h ruling firm)

/-- II-II.159.2, ad 3. Aquinas defines faulty remission relative to what is actually due. A deficiency and an excess can therefore fall on opposite sides of one measure. A judgment that disregards fault altogether lacks that same point of comparison. -/
theorem an_omission_and_an_excess_can_be_opposites_on_the_scale_of_justice_whereas_disregard_for_that_scale_is_another_failure
    (low due high : Nat)
    (below : low < due)
    (above : due < high) :
    low < high ∧ low ≠ due ∧ high ≠ due := ⟨Nat.lt_trans below above,Nat.ne_of_lt below,Ne.symm (Nat.ne_of_lt above)⟩

end Aquinas.CrueltyMercilessnessAndTheIntentionOfSeverityDisputed
