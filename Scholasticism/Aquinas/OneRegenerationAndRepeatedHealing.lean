import Scholasticism.Aquinas.StagesAndLossOfCharityDisputed
import Scholasticism.Aquinas.TheDurationOfSatisfactionAndTheContinuityOfRepentance

namespace Aquinas.OneRegenerationAndRepeatedHealing

/-- III.84.10, arg. 1. The objection construes the exclusion of a renewed baptismal illumination as a ban on every possible penitential renewal for a previously enlightened person who has fallen. -/
theorem reading_hebrews_six_as_excluding_every_renewal_would_forbid_return_after_illumination
    {P : Type}
    (person : P)
    (enlightened fell canRepentAgain : P → Prop)
    (gift : enlightened person)
    (lapse : fell person)
    (broadReading : ∀ p, enlightened p → fell p → ¬ canRepentAgain p) :
    ¬ canRepentAgain person := broadReading _ gift lapse

/-- III.84.10, ad 1. Titus 3 specifies the washing of renewal. Hebrews links it to dying with Christ and excludes crucifying him anew. Lombard IV.14 likewise distinguishes a second baptism or sacrifice from an act of penance after a fall. -/
theorem hebrews_can_exclude_another_baptismal_death_without_excluding_a_return_to_penance
    {R : Type}
    (passion baptism penance : R)
    (repeatable washing : R → Prop)
    (oneDeath : ¬ repeatable passion)
    (once : ¬ repeatable baptism)
    (remedy : repeatable penance)
    (titus : washing baptism)
    (interpretation : ∀ r, washing r → r = baptism) :
    (penance ≠ passion ∧ penance ≠ baptism) ∧ ¬ washing penance ∧ washing baptism := by
  have h := Lombard.the_absence_of_a_second_sacrifice_or_baptism_in_hebrews_does_not_exclude_another_act_of_penance passion baptism penance repeatable oneDeath once remedy
  exact ⟨⟨h.1,h.2.1⟩,fun hw => h.2.1 (interpretation _ hw),titus⟩

/-- III.84.10, arg. 2. The objection omits the immediately subsequent qualification about publicly enacted penance and reads the parallel with one baptism as governing every instance. -/
theorem the_parallel_with_one_baptism_would_forbid_all_repetition_if_ambroses_one_penance_had_the_same_unrestricted_scope
    {O : Type}
    (first later : O)
    (penitence : O → Prop)
    (firstOccasion : penitence first)
    (different : later ≠ first)
    (once : ∀ a b, penitence a → penitence b → a = b) :
    ¬ penitence later := fun second => different (once _ _ second firstOccasion)

/-- III.84.10, ad 2. The reply restricts the cited rule to solemn penance. Lombard IV.14 c.3 invokes Ambrose’s own immediately following public qualification. A later pardon therefore need not count as another solemn occasion. -/
theorem the_single_solemn_celebration_in_ambroses_text_leaves_a_later_pardon_outside_that_public_rite
    {O : Type}
    (first later : O)
    (solemn pardoned : O → Prop)
    (dates : first ≠ later)
    (original : solemn first)
    (ruleOnce : ∀ x, solemn x → x = first)
    (renewed : pardoned later) :
    (solemn first ∧ pardoned later ∧ ¬ solemn later) ∧ ¬ (∀ x, pardoned x → solemn x) := by
  have h := Lombard.a_limit_on_solemn_penance_does_not_limit_gods_pardons_to_one first later solemn pardoned dates original ruleOnce renewed
  exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

/-- III.84.10, arg. 3. The objection appeals to what is recorded about bodily healings. It needs the Gospel record of a repeated healing of one person to be necessary evidence for any repeated spiritual pardon. -/
theorem the_lack_of_a_repeated_healing_of_one_named_patient_would_bound_divine_pardon_only_on_an_exhaustive_reading_of_the_record
    {P : Type}
    (penitent : P)
    (twicePardoned twiceRecorded : P → Prop)
    (silence : ¬ twiceRecorded penitent)
    (exhaustive : ∀ p, twicePardoned p → twiceRecorded p) :
    ¬ twicePardoned penitent := fun h => silence (exhaustive _ h)

/-- III.84.10, ad 3. The quoted treatise draws one lesson from multiple patients with the same illness and another from the absence of a recorded duplication in one patient. Its physician argument tests the ability to treat recurrent illness without requiring an example of every cure in the narrative. -/
theorem a_physicians_ability_to_treat_a_new_attack_can_extend_to_a_patient_already_treated_on_a_prior_occasion
    {T : Type}
    (first recurrence : T)
    (treatable treated recorded : T → Prop)
    (occasions : first ≠ recurrence)
    (earlier : treated first)
    (laterCase : treatable recurrence)
    (physician : ∀ t, treatable t → treated t)
    (silence : ¬ recorded recurrence) :
    (treated first ∧ treated recurrence ∧ first ≠ recurrence) ∧ ¬ (∀ t, treated t → recorded t) := by
  have h := physician _ laterCase
  exact ⟨⟨earlier,h,occasions⟩,fun all => silence (all _ h)⟩

/-- III.84.10, arg. 4. The objection reads mourning evil and avoiding another offense in Gregory and Isidore as excluding any future contrary act. That temporal extension would retrospectively disqualify an earlier act upon any later lapse. -/
theorem the_rigorist_reading_extends_the_exclusion_of_a_present_contrary_purpose_to_every_later_action
    {T : Type}
    (first later : T)
    (genuine falls : T → Prop)
    (after : T → T → Prop)
    (laterThan : after later first)
    (lapse : falls later)
    (unlimited : ∀ a b, genuine a → after b a → ¬ falls b) :
    ¬ genuine first := fun h => unlimited _ _ h laterThan lapse

/-- III.84.10, ad 4. Aquinas’s example distinguishes truth about an earlier event from an incompatible later event. Lombard’s discussion of the same rigorist reading separates a contemporaneous intention from a subsequent lapse. -/
theorem one_can_have_run_before_sitting_down_just_as_one_can_have_truly_repented_before_forming_a_later_contrary_purpose
    {T : Type}
    (first later : T)
    (after : T → T → Prop)
    (genuine falls ran sitting : T → Prop)
    (sequence : after later first)
    (relapse : falls later)
    (purpose : genuine first)
    (postures : ran first ∧ sitting later) :
    (ran first ∧ sitting later) ∧ ¬ (∀ a b, after b a → falls b → ¬ genuine a) := by
  have h := Lombard.the_rigorist_contrapositive_requires_repentance_to_exclude_every_future_grave_fall first later after genuine falls sequence relapse purpose
  exact ⟨postures,h.2⟩

/-- III.84.10, arg. 5. Both rites receive their power from the Passion. The objection transfers the once-only character of baptism to penance by a rule based solely on that shared cause. -/
theorem the_singleness_of_the_passion_would_impose_one_occurrence_on_every_rite_only_if_its_effects_shared_its_frequency
    {R : Type}
    (baptism penance : R)
    (fromPassion repeatable : R → Prop)
    (origin : fromPassion baptism ∧ fromPassion penance)
    (baptismal : ¬ repeatable baptism)
    (uniformity : ∀ r s, fromPassion r → fromPassion s → ¬ repeatable r → ¬ repeatable s) :
    ¬ repeatable penance := uniformity _ _ origin.1 origin.2 baptismal

/-- III.84.10, ad 5. The two sacraments receive efficacy from the Passion under different modes. Aquinas compares the first to a birth and the second to medicine in response to a new illness. -/
theorem one_passion_can_ground_both_a_single_regeneration_and_a_repeatable_medicine
    {R : Type}
    (baptism penance : R)
    (fromPassion generation medicine repeatable : R → Prop)
    (common : fromPassion baptism ∧ fromPassion penance)
    (modes : generation baptism ∧ medicine penance)
    (birth : ∀ r, generation r → ¬ repeatable r)
    (repeatedIllness : ∀ r, medicine r → repeatable r) :
    ((fromPassion baptism ∧ ¬ repeatable baptism) ∧ (fromPassion penance ∧ repeatable penance)) ∧ ¬ (∀ r, fromPassion r → ¬ repeatable r) := by
  have renew := repeatedIllness _ modes.2
  exact ⟨⟨⟨common.1,birth _ modes.1⟩,common.2,renew⟩,fun all => all _ common.2 renew⟩

/-- III.84.10, arg. 6. The objector moves from ease of pardon to incentive and then to divine approval. The reply questions that account of the object of the act of pardoning. -/
theorem repeated_pardon_would_conflict_with_divine_goodness_if_it_implied_an_intention_to_encourage_new_offenses
    (recurrentPardon encourages approves : Prop)
    (incentive : recurrentPardon → encourages)
    (inference : encourages → approves)
    (goodness : ¬ approves) :
    ¬ recurrentPardon := fun h => goodness (inference (incentive h))

/-- III.84.10, ad 6. The author quoted as Augustine distinguishes the evil to be removed from the creature loved. Lombard IV.14 c.3 uses the same opposition in rejecting the inference from readiness to pardon to delight in sin. -/
theorem the_remedy_opposes_the_fault_while_preserving_the_created_person_from_despair
    {F P : Type}
    (fault : F)
    (person : P)
    (offersRemedy opposes approves : F → Prop)
    (loved preserved : P → Prop)
    (ready : offersRemedy fault)
    (purpose : ∀ f, offersRemedy f → opposes f)
    (moral : ∀ f, opposes f → ¬ approves f)
    (creature : loved person)
    (restorativeAim : ∀ p, loved p → preserved p) :
    (opposes fault ∧ ¬ approves fault) ∧ preserved person ∧ ¬ (∀ f, offersRemedy f → approves f) := by
  have h := Lombard.readiness_to_destroy_repeated_sins_contradicts_the_objection_that_repeated_pardon_shows_approval_of_them fault offersRemedy opposes approves ready purpose moral
  exact ⟨⟨h.1,h.2.1⟩,restorativeAim _ creature,h.2.2⟩

/-- III.84.10, s. c.. Matthew 18 imposes repeated forgiveness. Luke 6 directs imitation of the Father’s mercy and the Lord’s Prayer compares the petitioner’s forgiveness with the forgiveness requested. The inference uses the Father as the exemplar of the mandated generosity. -/
theorem the_precept_to_forgive_the_brother_again_and_the_invocation_of_the_fathers_example_exclude_a_once_only_model_of_divine_mercy
    {O : Type}
    (first later : O)
    (modelsDivine urgedToForgive divineMercy : O → Prop)
    (different : first ≠ later)
    (commands : urgedToForgive first ∧ urgedToForgive later)
    (exemplar : ∀ x, urgedToForgive x → modelsDivine x)
    (analogy : ∀ x, modelsDivine x → divineMercy x) :
    (divineMercy first ∧ divineMercy later) ∧ ¬ (∀ a b, divineMercy a → divineMercy b → a = b) := by
  have earlier := analogy _ (exemplar _ commands.1)
  have second := analogy _ (exemplar _ commands.2)
  exact ⟨⟨earlier,second⟩,fun h => different (h _ _ earlier second)⟩

/-- III.84.10, co.. Aquinas expressly reuses his earlier proof that charity can be lost. This defeats a claim about the impossibility of renewed fault. The distinct claim that a subsequent fault exceeds the power of pardon is met by the theological premise of unbounded mercy toward the penitent. -/
theorem the_loss_of_once_possessed_charity_and_the_absence_of_a_bound_on_mercy_undercut_two_different_objections_to_repeated_pardon
    {P F : Type}
    (former : P)
    (laterFault : F)
    (hadCharity laterLeft : P → Prop)
    (repentedFault forgivable : F → Prop)
    (firstLove : hadCharity former)
    (loss : laterLeft former)
    (turn : repentedFault laterFault)
    (mercy : ∀ f, repentedFault f → forgivable f) :
    ¬ (∀ p, hadCharity p → ¬ laterLeft p) ∧ forgivable laterFault := ⟨Aquinas.StagesAndLossOfCharityDisputed.the_charge_in_revelation_reports_former_charity_and_its_subsequent_abandonment hadCharity laterLeft former firstLove loss,mercy _ turn⟩

end Aquinas.OneRegenerationAndRepeatedHealing
