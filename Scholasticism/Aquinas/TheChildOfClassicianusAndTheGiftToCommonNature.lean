import Scholasticism.Lombard.RemissionAndVisitationArguments
import Scholasticism.Aquinas.MoralOriginalTransmission
import Scholasticism.Aquinas.ACommonOriginAndAParticularSuggestion

namespace Aquinas.TheChildOfClassicianusAndTheGiftToCommonNature

/-- I-II.81.2, arg. 1. Exodus 20:5 and the civil example of forfeited inheritance supply cases where a child suffers a consequence. The objection assumes that every such consequence charges the child with the relevant personal fault. -/
theorem the_visitation_of_later_generations_and_the_loss_of_an_inheritance_prove_transmission_of_parental_guilt_only_with_an_unrestricted_rule_about_penalty
    {P : Type}
    (descendant : P)
    (suffersLoss inheritedFault : P → Prop)
    (illustration : suffersLoss descendant)
    (assumption : ∀ p, suffersLoss p → inheritedFault p) :
    (∃ p, suffersLoss p ∧ inheritedFault p) := ⟨descendant,illustration,assumption _ illustration⟩

/-- I-II.81.2, ad 1. The apostrophe to those who hate God supplies Lombard’s own restriction on the threat. Aquinas adds the juridical distinction of temporal loss from spiritual punishment in the case of a later parental offense. -/
theorem the_visitations_in_exodus_do_not_charge_an_unparticipating_child_with_a_parents_later_personal_offense
    {P : Type}
    (child : P)
    (descends hates visited personallyLiable sharesOffense bodilyLoss spiritualSentence : P → Prop)
    (birth : descends child)
    (refusal : ¬ hates child)
    (qualification : ∀ p, visited p → hates p)
    (culpability : ∀ p, hates p → personallyLiable p)
    (innocent : ¬ sharesOffense child)
    (temporal : bodilyLoss child)
    (sentence : ∀ p, spiritualSentence p → sharesOffense p) :
    (∀ p, visited p → personallyLiable p) ∧ (bodilyLoss child ∧ ¬ spiritualSentence child) ∧ ¬ (∀ p, descends p → visited p) := by
  have r := Lombard.the_exodus_qualification_reconciles_parental_visitation_with_personal_responsibility child descends hates visited personallyLiable birth refusal qualification culpability
  exact ⟨r.1,⟨temporal,fun s => innocent (sentence _ s)⟩,r.2⟩

/-- I-II.81.2, arg. 2. The objection uses a contrast of inherent and received heat to compare an acquired parental offense with the condition received from Adam. -/
theorem the_comparison_of_fire_and_heated_water_would_transfer_a_personal_offense_only_if_its_individual_origin_made_it_eligible_for_transmission
    {F : Type}
    (inherited personal : F)
    (possessedIntrinsically received transmitted : F → Prop)
    (prior : received inherited ∧ transmitted inherited)
    (own : possessedIntrinsically personal)
    (comparison : ∀ x y, received x → transmitted x → possessedIntrinsically y → transmitted y) :
    transmitted personal := comparison _ _ prior.1 prior.2 own

/-- I-II.81.2, ad 2. The reply restricts the heating analogy to the domain of what can be communicated. Knowing grammar through personal study illustrates what falls outside that domain. -/
theorem the_priority_of_what_a_person_has_from_themselves_presupposes_a_transmissible_feature_and_therefore_cannot_establish_the_transmissibility_of_a_personal_act
    {F : Type}
    (learned : F)
    (personalOnly eligible transmitted : F → Prop)
    (study : personalOnly learned)
    (scope : ∀ f, personalOnly f → ¬ eligible f)
    (transmission : ∀ f, transmitted f → eligible f) :
    (personalOnly learned ∧ ¬ transmitted learned) ∧ ¬ (∀ f, personalOnly f → transmitted f) := by
  have n := fun h => scope _ study (transmission _ h)
  exact ⟨⟨study,n⟩,fun all => n (all _ study)⟩

/-- I-II.81.2, arg. 3. The objection cites the Apocalypse’s imperative to the already unclean and treats proximate parents as further sources of a disorder in the shared nature. -/
theorem the_possibility_of_becoming_still_more_disordered_would_multiply_inherited_faults_only_if_each_personal_increase_also_changed_common_nature
    {F : Type}
    (further : F)
    (personalIncrease commonAlteration transmitted : F → Prop)
    (apocalypse : personalIncrease further)
    (extension : ∀ f, personalIncrease f → commonAlteration f)
    (inference : ∀ f, commonAlteration f → transmitted f) :
    transmitted further := inference _ (extension _ apocalypse)

/-- I-II.81.2, ad 3. The reply assigns the first loss to the common nature and further corruption to a person’s propensity for another act. -/
theorem a_new_personal_inclination_to_a_further_act_can_follow_the_first_loss_without_repeating_the_loss_of_the_gift_to_the_common_nature
    {F : Type}
    (original later : F)
    (removesCommonGift increasesPropensity : F → Prop)
    (first : removesCommonGift original)
    (laterFault : increasesPropensity later ∧ ¬ removesCommonGift later) :
    (original ≠ later ∧ increasesPropensity later) ∧ ¬ (∀ f, increasesPropensity f → removesCommonGift f) := ⟨⟨fun e => laterFault.2 (e ▸ first),laterFault.1⟩,fun all => laterFault.2 (all _ laterFault.1)⟩

/-- I-II.81.2, s. c.. The argument applies the greater diffusiveness attributed to good to two personal acts, a parent’s merit and a proximate parent’s offense. -/
theorem the_nontransmission_of_a_parents_merit_rules_out_the_transmission_of_the_same_persons_fault_only_under_the_stated_diffusiveness_comparison
    {F : Type}
    (merit offense : F)
    (transmitted : F → Prop)
    (personalMerit : ¬ transmitted merit)
    (comparison : transmitted offense → transmitted merit) :
    ¬ transmitted offense := fun h => personalMerit (comparison h)

/-- I-II.81.2, co.. Aquinas supplies a determinate answer where he finds a reservation in Augustine’s Enchiridion. Procreation transmits a nature, and original justice was entrusted to that nature. Grammar acquired by a person and later culpable choices remain personal. -/
theorem the_loss_of_a_gift_to_human_nature_and_a_later_fault_of_the_person_have_different_scope_in_transmission
    {F : Type}
    (first later : F)
    (personalOnly affectsNature transmits : F → Prop)
    (initial : affectsNature first)
    (gift : ∀ f, affectsNature f → transmits f)
    (individual : personalOnly later)
    (reason : ∀ f, personalOnly f → ¬ affectsNature f)
    (necessary : ∀ f, transmits f → affectsNature f) :
    (transmits first ∧ ¬ transmits later) ∧ first ≠ later := by
  have y := gift _ initial
  have n := Aquinas.MoralOriginalTransmission.a_fault_personal_to_a_parent_is_not_naturally_transmitted personalOnly affectsNature transmits later individual reason necessary
  exact ⟨⟨y,n⟩,fun e => n (e ▸ y)⟩

end Aquinas.TheChildOfClassicianusAndTheGiftToCommonNature
