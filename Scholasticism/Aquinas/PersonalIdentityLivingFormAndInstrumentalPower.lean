import Scholasticism.Aquinas.TheDeathOfTheHumanSubjectAndThePermanenceOfTheUnion

namespace Aquinas.PersonalIdentityLivingFormAndInstrumentalPower

/-- III.50.5, arg. 1. The objection argues from Christ’s true death like the death of others. It treats every feature of the ordinary loss of identity as following simply from death. The reply questions that transfer in the presence of the continuing hypostasis. -/
theorem the_inference_from_other_dead_bodies_requires_transfer_of_the_ordinary_identity_condition
    {B : Type}
    (christ : B)
    (trulyDied sameUnderSubject : B → Prop)
    (death : trulyDied christ)
    (transfer : ∀ b, trulyDied b → ¬ sameUnderSubject b) :
    ¬ sameUnderSubject christ := transfer _ death

/-- III.50.5, ad 1. Ordinarily the material underlying the living and dead body remains while the form is lost. Thomas gives the body of Christ the additional continuing personal subject. The contrast can be expressed by a case in which material continuity holds without the latter condition and a second case with both. -/
theorem the_same_matter_and_the_same_personal_hypostasis_are_distinct_grounds_of_continuity
    {B : Type}
    (usual christ : B)
    (sameMatter sameSubject : B → Prop)
    (ordinary : sameMatter usual ∧ ¬ sameSubject usual)
    (particular : sameMatter christ ∧ sameSubject christ) :
    (sameMatter christ ∧ sameSubject christ) ∧ ¬ (∀ b, sameMatter b → sameSubject b) := ⟨particular,fun all => ordinary.2 (all _ ordinary.1)⟩

/-- III.50.5, arg. 2. The objector appeals to Aristotle’s hand or eye after death as only equivocally so called. If identity in number universally required identity of living form, the stipulated formal difference would exclude identity in number. -/
theorem an_unrestricted_rule_from_specific_difference_to_numerical_difference_generates_the_second_objection
    {B : Type}
    (early late : B)
    (sameForm numericallySame : B → B → Prop)
    (difference : ¬ sameForm early late)
    (aristotelianRule : ∀ a b, numericallySame a b → sameForm a b) :
    ¬ numericallySame early late := fun h => difference (aristotelianRule _ _ h)

/-- III.50.5, ad 2. Aquinas restricts the inference drawn from a suppositum subsisting in only one nature. That condition fails in the Word. The article’s earlier distinction yields identity of subject and a difference between stages, defeating the proposed collapse of these two identity relations. -/
theorem one_suppositum_can_persist_where_the_condition_of_living_membership_in_the_species_changes
    {T H : Type}
    (early late : T)
    (subject : T → H)
    (animated : T → Prop)
    (word : subject early = subject late)
    (life : animated early)
    (death : ¬ animated late) :
    (subject early = subject late ∧ early ≠ late) ∧ ¬ (∀ a b, subject a = subject b → a = b) := by
  have pair := Aquinas.Tertia.one_hypostasis_can_persist_across_the_loss_of_living_organization T H early late subject animated word life death
  exact ⟨pair,fun ident => pair.2 (ident _ _ pair.1)⟩

/-- III.50.5, arg. 3. The objection defines substantial corruption as a passage from being to nonbeing. To infer loss of numerical identity one must take the lost being under that form as exhausting every available criterion of identity. -/
theorem ceasing_to_exist_under_a_substantial_form_would_exclude_identity_if_all_identity_required_retaining_it
    {T : Type}
    (earlier later : T)
    (underForm : T → Prop)
    (same : T → T → Prop)
    (old : underForm earlier)
    (lost : ¬ underForm later)
    (preservation : ∀ a b, same a b → underForm a → underForm b) :
    ¬ same earlier later := fun h => lost (preservation _ _ h old)

/-- III.50.5, ad 3. The reply assigns corruption to the human nature and persistent numerical unity to its subject. The proposition that the whole subject has ceased requires a further inference from the loss of life, refuted by the combination of predicates Aquinas permits. -/
theorem loss_of_the_form_of_life_does_not_entail_loss_of_the_one_personal_subject
    {T : Type}
    (dead : T)
    (livingForm sameSubject : T → Prop)
    (death : ¬ livingForm dead)
    (person : sameSubject dead) :
    (¬ livingForm dead ∧ sameSubject dead) ∧ ¬ (∀ t, ¬ livingForm t → ¬ sameSubject t) := ⟨⟨death,person⟩,fun all => all _ death person⟩

/-- III.50.5, s. c.. Athanasius Letter to Epictetus identifies the body involved in earlier living acts with the body put in the tomb. The identification allows one subject of the two time-indexed predicates without implying that the conditions of animation are identical. -/
theorem the_letter_to_epictetus_tracks_the_referent_of_the_body_from_its_life_to_burial
    {P : Type}
    (e b : P)
    (actedInLife layInTomb : P → Prop)
    (earlier : actedInLife e)
    (tomb : layInTomb b)
    (same : e = b) :
    ∃ p, actedInLife p ∧ layInTomb p := ⟨b,same ▸ earlier,tomb⟩

/-- III.50.5, co.. John Damascene III.28 gives two senses of corruption. Death in the first sense is affirmed and dissolution into elements in the second is denied. Those premises make it impossible to transfer either a universal denial or an equivalence indiscriminately between the two senses. -/
theorem separation_of_soul_and_body_and_resolution_into_elements_are_distinct_claims_about_corruption
    {B : Type}
    (body : B)
    (separated dissolved : B → Prop)
    (death : separated body)
    (preservation : ¬ dissolved body) :
    (separated body ∧ ¬ dissolved body) ∧ ¬ (∀ b, separated b ↔ dissolved b) := ⟨⟨death,preservation⟩,fun all => preservation ((all _).mp death)⟩

/-- III.50.6, arg. 1. The objection calls death the privation of life. A privation considered solely as the absence of something is denied positive agency. The conclusion is restricted to agency under that description. -/
theorem privation_viewed_in_isolation_lacks_a_positive_active_power
    {E : Type}
    (death : E)
    (mereAbsence actsByItself : E → Prop)
    (privation : mereAbsence death)
    (metaphysics : ∀ e, mereAbsence e → ¬ actsByItself e) :
    ¬ actsByItself death := metaphysics _ privation

/-- III.50.6, ad 1. Aquinas derives the efficacy from the united divinity. Joining absence of inherent active power to an effect derived from the principal gives a case in which the positive effect cannot be attributed to mere privation. -/
theorem the_united_instruments_effect_need_not_be_produced_by_the_privation_taken_in_itself
    {E : Type}
    (certainDeath : E)
    (inherent fromDivinity effective : E → Prop)
    (privation : ¬ inherent certainDeath)
    (union : fromDivinity certainDeath)
    (principle : ∀ e, fromDivinity e → effective e) :
    effective certainDeath ∧ ¬ (∀ e, effective e → inherent e) := by
  have effect := principle _ union
  exact ⟨effect,fun all => privation (all _ effect)⟩

/-- III.50.6, arg. 2. The objection observes that once body and soul are separate the bodily act of merit has ceased. Its extension to all efficacy would require meriting to be the only mode of causality. -/
theorem absence_of_the_animating_principle_excludes_further_merit_under_the_completed_state_of_death
    {T : Type}
    (afterDeath : T)
    (animated merits : T → Prop)
    (separation : ¬ animated afterDeath)
    (action : ∀ t, merits t → animated t) :
    ¬ merits afterDeath := fun h => separation (action _ h)

/-- III.50.6, ad 2. The author permits an act of merit while dying and retains efficient instrumental causation after separation. The latter state supplies a counterexample to taking merit as the necessary explanation of every salvific effect. -/
theorem soteriological_efficacy_is_predicated_in_different_ways_of_dying_and_of_being_dead
    {T : Type}
    (dying dead : T)
    (merits efficient : T → Prop)
    (willing : merits dying)
    (separation : ¬ merits dead)
    (union : efficient dead) :
    (merits dying ∧ efficient dead) ∧ ¬ (∀ t, efficient t → merits t) := ⟨⟨willing,union⟩,fun all => separation (all _ union)⟩

/-- III.50.6, arg. 3. The third objection again invokes the restriction of bodily causes to bodily effects. Combined with the corporeal character of the death and the spiritual good in question, its unrestricted version gives the objection. -/
theorem a_universal_exclusion_of_bodily_causes_would_bar_a_bodily_death_from_a_spiritual_effect
    {E : Type}
    (death good : E)
    (bodily spiritual : E → Prop)
    (effects : E → E → Prop)
    (deathKind : bodily death)
    (goodKind : spiritual good)
    (exclusion : ∀ e g, bodily e → spiritual g → ¬ effects e g) :
    ¬ effects death good := exclusion _ _ deathKind goodKind

/-- III.50.6, ad 3. Aquinas expressly says that the body remains an instrument in death. III.48.6 distinguished an instrument’s weakness from the principal’s power. Applying its rule with death as the condition of the body yields a derived effect and its principal cause together. -/
theorem bodily_death_does_not_cancel_the_instruments_relation_to_divine_efficacy
    {E : Type}
    (body divinity salvation : E)
    (instrumentOf produces : E → E → Prop)
    (dead : E → Prop)
    (union : instrumentOf body divinity)
    (power : produces divinity salvation)
    (agency : ∀ a b x, instrumentOf a b → produces b x → produces a x)
    (condition : dead body) :
    (produces body salvation ∧ produces divinity salvation) ∧ dead body := Aquinas.TheCreditorTheGiverOfThePriceAndTheInstrument.power_derived_from_the_principal_can_belong_to_a_weak_human_instrument body divinity salvation instrumentOf produces dead union power agency condition

/-- III.50.6, s. c.. Augustine On the Trinity IV.3.6 describes one bodily death of Christ and two deaths from which the beneficiary is saved, spiritual and bodily. Taking those effects as distinct excludes a one-effect restriction on a single cause. -/
theorem augustines_one_death_and_two_deaths_distinguish_the_number_of_causes_from_the_number_of_effects
    {E : Type}
    (death spiritual bodily : E)
    (overcomes : E → E → Prop)
    (inner : overcomes death spiritual)
    (outer : overcomes death bodily)
    (kinds : spiritual ≠ bodily) :
    (∃ a b, a ≠ b ∧ overcomes death a ∧ overcomes death b) ∧ ¬ (∀ a b, overcomes death a → overcomes death b → a = b) := ⟨⟨spiritual,bodily,kinds,inner,outer⟩,fun only => kinds (only _ _ inner outer)⟩

end Aquinas.PersonalIdentityLivingFormAndInstrumentalPower
