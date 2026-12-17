import Scholasticism.Aquinas.TheLimitsOfHumanAuthorityAndTheObjectOfACommandDisputed
import Scholasticism.Aquinas.FirstFaultAndPride

namespace Aquinas.ContemptImpossibilityAndTheGravityOfARefusalDisputed

/-- II-II.105.1, arg. 1. The objector observes that a universal statement about all sin would follow if Ambrose’s broad description and the strict sense classified as grave had exactly the same extension. -/
theorem ambroses_broad_identification_would_make_every_sin_grave_if_disobedience_kept_the_same_sense_throughout
    {A : Type}
    (sin disobedience grave : A → Prop)
    (ambrose : ∀ a, sin a → disobedience a)
    (undifferentiated : ∀ a, disobedience a → grave a) :
    ∀ a, sin a → grave a := fun a h => undifferentiated a (ambrose a h)

/-- II-II.105.1, arg. 2. The objection cites Gregory on the origin of disobedience in vainglory. Assigning the same gravity to the later act requires a relation between causal origin and moral grade. -/
theorem the_inference_from_vainglory_to_a_light_fault_assumes_that_an_effect_cannot_be_graver_than_its_disposition
    {A : Type}
    (disposesToward : A → A → Prop)
    (grave : A → Prop)
    (vainglory refusal : A)
    (gregory : disposesToward vainglory refusal)
    (lightCase : ¬ grave vainglory)
    (inheritance : ∀ a c, disposesToward a c → grave c → grave a) :
    ¬ grave refusal := fun h => lightCase (inheritance vainglory refusal gregory h)

/-- II-II.105.1, arg. 3. The objector considers a plurality of commands that cannot all be fulfilled. If every omission in that situation were grave, the inability to perform all would entail at least one grave fault. -/
theorem incompatible_commands_would_make_grave_fault_unavoidable_only_if_every_omission_incurred_it
    {A : Type}
    (commanded omitted graveFailure : A → Prop)
    (impossibility : ∃ a, commanded a ∧ omitted a)
    (everyOmission : ∀ a, commanded a → omitted a → graveFailure a) :
    ∃ a, graveFailure a := impossibility.elim (fun a h => ⟨a, everyOmission a h.1 h.2⟩)

/-- II-II.105.1, s. c.. Aquinas reads Romans 1 and 2 Timothy 3 as listing disobedience to parents among grave sins. That textual instance suffices against a universal claim of lightness. -/
theorem the_pauline_lists_give_an_instance_of_disobedience_counted_among_grave_sins
    {A : Type}
    (disobedienceToParents classedAsGrave : A → Prop)
    (listed : A)
    (description : disobedienceToParents listed)
    (reading : classedAsGrave listed) :
    ¬ (∀ a, disobedienceToParents a → ¬ classedAsGrave a) := fun h => h listed description reading

/-- II-II.105.1, ad 1. Aquinas distinguishes venial departure beside the command, material contravention, and strict disobedience directed to contempt. This result concerns the second and third members of that distinction. -/
theorem a_material_breach_under_a_different_intention_need_not_be_formal_contempt_for_a_command
    {A : Type}
    (breaksCommand contemnsCommand strictlyDisobedient : A → Prop)
    (otherMotive : A)
    (material : breaksCommand otherMotive)
    (intention : ¬ contemnsCommand otherMotive)
    (species : ∀ a, strictlyDisobedient a → contemnsCommand a) :
    breaksCommand otherMotive ∧ ¬ strictlyDisobedient otherMotive := ⟨material, fun h => intention (species otherMotive h)⟩

/-- II-II.105.1, ad 2. The reply says vainglory seeks display of excellence and can dispose a person to assert independence by rejecting a command. It expressly allows the resulting fault to have a graver grade than the disposition. -/
theorem a_venial_disposition_can_precede_a_grave_refusal_without_sharing_its_grade
    {A : Type}
    (disposesToward : A → A → Prop)
    (grave : A → Prop)
    (display refusal : A)
    (origin : disposesToward display refusal)
    (light : ¬ grave display)
    (graveCase : grave refusal) :
    ¬ (∀ a b, disposesToward a b → (grave a ↔ grave b)) := fun h => light ((h display refusal origin).mpr graveCase)

/-- II-II.105.1, ad 3. Aquinas applies the maxim to the whole burden where the superior multiplies precepts beyond the subject’s capacity. The argument distinguishes inability to discharge the set from contempt for a particular feasible command. -/
theorem the_principle_that_no_one_is_bound_to_the_impossible_limits_a_set_of_incompatible_commands
    {B : Type}
    (possibleAsWhole bindingAsWhole : B → Prop)
    (bundle : B)
    (excess : ¬ possibleAsWhole bundle)
    (obligationRequiresPossibility : ∀ b, bindingAsWhole b → possibleAsWhole b) :
    ¬ bindingAsWhole bundle := fun h => excess (obligationRequiresPossibility bundle h)

/-- II-II.105.2, arg. 1. The objection reads 1 Samuel 15 as a comparison of gravity. To infer that every refusal ranks with idolatry it requires more than the resemblance stated in the verse. -/
theorem samuels_comparison_with_idolatry_yields_an_equal_ranking_only_if_likeness_transfers_gravity
    {A : Type}
    (resembles : A → A → Prop)
    (gravest : A → Prop)
    (refusal idolatry : A)
    (samuel : resembles refusal idolatry)
    (theologicalRanking : gravest idolatry)
    (parity : ∀ a b, resembles a b → gravest b → gravest a) :
    gravest refusal := parity refusal idolatry samuel theologicalRanking

/-- II-II.105.2, arg. 2. The objection compares disobedience with sin against the Holy Spirit on the ground that a command restrains sin. The previous account concerns contempt that actually removes a restraint, and does not identify all restraints with direct remedies of repentance. -/
theorem rejecting_a_restraint_on_sin_only_counts_as_rejecting_a_remedy_under_a_further_identification
    {G A : Type}
    (restrains rejects : G → A → Prop)
    (choiceUnrestrainedBy : A → G → Prop)
    (command : G)
    (act : A)
    (restraint : restrains command act)
    (contempt : rejects command act)
    (removal : ∀ g a, restrains g a → rejects g a → choiceUnrestrainedBy a g) :
    ∃ g, restrains g act ∧ choiceUnrestrainedBy act g := Aquinas.FaithImpenitence.contempt_can_remove_a_restraint_given_by_the_spirit restrains rejects choiceUnrestrainedBy command act restraint contempt removal

/-- II-II.105.2, arg. 3. Paul speaks of many being made sinners through one person’s disobedience. To conclude that this is the gravest species requires identifying priority of cause with moral gravity. -/
theorem the_objection_from_romans_five_ranks_a_first_cause_above_later_faults_using_a_moral_reading_of_causal_priority
    {A : Type}
    (priorCause graver : A → A → Prop)
    (first later : A)
    (romans : priorCause first later)
    (evaluativeBridge : ∀ a b, priorCause a b → graver a b) :
    graver first later := evaluativeBridge first later romans

/-- II-II.105.2, s. c.. The contrary compares contempt for the command with a wrong directly against the one who commands. A strictly graver comparison refutes unconditional top rank for the former. -/
theorem contempt_for_the_person_giving_a_command_provides_a_comparison_that_limits_the_supremacy_claim
    {F : Type}
    (graver : F → F → Prop)
    (againstPerson againstCommand : F)
    (priority : graver againstPerson againstCommand) :
    ¬ (∀ f, ¬ graver f againstCommand) := fun h => h againstPerson priority

/-- II-II.105.2, ad 1. The reply gives resemblance in one respect and a strict ranking in another. It follows that the common property cannot suffice for equality of gravity. -/
theorem samuel_can_compare_disobedience_with_idolatry_for_their_shared_reference_to_contempt_without_equalizing_their_gravity
    {A : Type}
    (manifestsContempt : A → Prop)
    (graver : A → A → Prop)
    (refusal idolatry : A)
    (shared : manifestsContempt refusal ∧ manifestsContempt idolatry)
    (greater : graver idolatry refusal) :
    ¬ (∀ a b, manifestsContempt a → manifestsContempt b → ¬ graver a b) := fun h => h idolatry refusal shared.2 shared.1 greater

/-- II-II.105.2, ad 2. Aquinas identifies a special role for obstinacy and for despising goods directly leading to repentance and remission. A merely incidental restraint can resist wrongdoing without satisfying that added condition. -/
theorem the_direct_connection_with_repentance_restricts_which_rejected_goods_count_in_the_argument_about_the_spirit
    {G : Type}
    (restrainsWrong leadsDirectlyToRepentance sufficientAsRemedy : G → Prop)
    (incidental : G)
    (restraint : restrainsWrong incidental)
    (indirect : ¬ leadsDirectlyToRepentance incidental)
    (scope : ∀ g, sufficientAsRemedy g → leadsDirectlyToRepentance g) :
    restrainsWrong incidental ∧ ¬ sufficientAsRemedy incidental := ⟨restraint, fun h => indirect (scope incidental h)⟩

/-- II-II.105.2, ad 3. Aquinas reads Paul’s use of disobedience broadly. His more detailed treatment of the first fault in question 163 identifies an inward disorder of aspiration as pride prior to the outward act. This gives a reason for distinguishing the first sin’s formal species from its outward description. -/
theorem the_analysis_of_the_first_fault_places_inward_pride_before_the_outward_disobedience
    {A : Type}
    (inordinateAspiration pride precedes : A → Prop)
    (interiorMotion : A)
    (internal : inordinateAspiration interiorMotion)
    (objectRule : ∀ a, inordinateAspiration a → pride a)
    (sequence : precedes interiorMotion) :
    ∃ a, pride a ∧ precedes a := Aquinas.FirstFaultAndPride.an_inward_disorder_can_precede_the_outward_act_of_disobedience inordinateAspiration pride precedes interiorMotion internal objectRule sequence

end Aquinas.ContemptImpossibilityAndTheGravityOfARefusalDisputed
