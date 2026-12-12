import Scholasticism.Aquinas.AppendixPurificationGrounds

namespace Aquinas.Supplement

/-- ST App. 1.3. Is material susceptibility the measure of pain? (objection 1). -/
theorem bodily_passibility_would_imply_greater_pain_if_passibility_alone_ordered_suffering
    (bodyPassibility soulPassibility bodyPain soulPain : Nat)
    (matter : soulPassibility < bodyPassibility)
    (comparison : soulPassibility < bodyPassibility → soulPain < bodyPain)
    : ¬ bodyPain ≤ soulPain := Nat.not_le_of_gt (comparison matter)

/-- ST App. 1.3. The least fault and the smallest penalty (objection 2). -/
theorem a_measure_tied_only_to_the_fault_would_make_the_lowest_fault_receive_the_lowest_pain
    (E : Type)
    (venial : E)
    (gravity duePain : E → Nat)
    (leastGravity : ∀ f, gravity venial ≤ gravity f)
    (proportional : ∀ f g, gravity f ≤ gravity g → duePain f ≤ duePain g)
    : ∀ f, duePain venial ≤ duePain f := fun f => proportional venial f (leastGravity f)

/-- ST App. 1.3. Can unchanged debt yield more intense suffering? (objection 3). -/
theorem unchanged_guilt_would_bound_later_pain_if_the_same_debt_fixed_its_experienced_severity
    (formerDebt laterDebt formerPain laterPain : Nat)
    (noNewGuilt : laterDebt ≤ formerDebt)
    (fixedMeasure : laterDebt ≤ formerDebt → laterPain ≤ formerPain)
    : ¬ formerPain < laterPain := Nat.not_lt_of_ge (fixedMeasure noNewGuilt)

/-- ST App. 1.3. A comparison reported under Augustine’s name (contrary argument 1). -/
theorem the_comparison_attributed_to_augustine_includes_each_suffering_earthly_witnesses_can_conceive
    (E : Type)
    (purgatorialPain ordinaryPain : E)
    (severity : E → Nat)
    (conceivableInLife : E → Prop)
    (inLife : conceivableInLife ordinaryPain)
    (testimony : ∀ x, conceivableInLife x → severity x < severity purgatorialPain)
    : severity ordinaryPain ≠ severity purgatorialPain := Nat.ne_of_lt (testimony ordinaryPain inLife)

/-- ST App. 1.3. Extent and intensity (contrary argument 2). -/
theorem the_argument_from_the_whole_soul_needs_a_rule_relating_extent_to_intensity
    (E : Type)
    (soulPain bodilyPain : E)
    (extent severity : E → Nat)
    (wholeSubject : extent bodilyPain < extent soulPain)
    (rule : ∀ x y, extent x < extent y → severity x < severity y)
    : severity bodilyPain < severity soulPain := rule bodilyPain soulPain wholeSubject

/-- ST App. 1.3. The sufferer’s knowledge of an affection (reply 1). -/
theorem increased_perception_can_reverse_the_ranking_based_on_passibility
    (E : Type)
    (separated embodied : E)
    (passibility perception pain : E → Nat)
    (lessPassive : passibility separated < passibility embodied)
    (moreAware : perception embodied < perception separated)
    (experiential : ∀ x y, perception x < perception y → pain x < pain y)
    : passibility separated < passibility embodied ∧ pain embodied < pain separated := ⟨lessPassive, experiential embodied separated moreAware⟩

/-- ST App. 1.3. The judge’s equal sentence (reply 2). -/
theorem equal_blows_can_yield_unequal_suffering_in_subjects_differently_disposed
    (E : Type)
    (first second : E)
    (blows pain susceptibility : E → Nat)
    (sameSentence : blows first = blows second)
    (differentDisposition : susceptibility first < susceptibility second)
    (sensitivity : ∀ x y, blows x = blows y → susceptibility x < susceptibility y → pain x < pain y)
    : blows first = blows second ∧ pain first < pain second := ⟨sameSentence, sensitivity first second sameSentence differentDisposition⟩

/-- ST App. 1.4. Rectitude and conformity of will (objection 1). -/
theorem the_objector_infers_acceptance_from_conformity_to_the_divine_will
    (E F : Type)
    (soul : E)
    (punishment : F)
    (wills : E → F → Prop)
    (divinelyWilled : F → Prop)
    (rightHeart : E → Prop)
    (rectitude : rightHeart soul)
    (justice : divinelyWilled punishment)
    (conforms : ∀ x y, rightHeart x → divinelyWilled y → wills x y)
    : wills soul punishment := conforms soul punishment rectitude justice

/-- ST App. 1.4. The necessary means to glory (objection 2). -/
theorem choice_of_an_end_can_extend_to_a_known_indispensable_means
    (E F : Type)
    (soul : E)
    (glory purification : F)
    (willsAccepts : E → F → Prop)
    (knowsIndispensable : E → F → F → Prop)
    (intends : willsAccepts soul glory)
    (necessity : knowsIndispensable soul purification glory)
    (practicalWisdom : ∀ x y z, willsAccepts x z → knowsIndispensable x y z → willsAccepts x y)
    : willsAccepts soul purification := practicalWisdom soul purification glory intends necessity

/-- ST App. 1.4. Requests for release (contrary argument 1). -/
theorem a_petition_for_release_counts_against_desiring_the_penalty_for_its_own_sake
    (E : Type)
    (petitioner : E)
    (asksRelease welcomesPainForItself : E → Prop)
    (report : asksRelease petitioner)
    (incompatibility : ∀ x, welcomesPainForItself x → ¬ asksRelease x)
    : ¬ welcomesPainForItself petitioner := fun h => incompatibility petitioner h report

/-- ST App. 1.5. The tempter as proposed tormentor (objection 1). -/
theorem the_objection_makes_an_instigator_the_later_executor_of_penalty
    (E F : Type)
    (demon : E)
    (venialFault : F)
    (instigates laterTormentsFor : E → F → Prop)
    (temptation : instigates demon venialFault)
    (proposedRule : ∀ x y, instigates x y → laterTormentsFor x y)
    : ∃ x, laterTormentsFor x venialFault := ⟨demon, proposedRule demon venialFault temptation⟩

/-- ST App. 1.5. Job’s trial as an analogy (objection 2). -/
theorem the_argument_from_job_requires_the_same_causes_before_and_after_death
    (E F : Type)
    (adversary : E)
    (trial : F)
    (causesInLife causesAfterDeath : E → F → Prop)
    (job : causesInLife adversary trial)
    (sharedOrder : ∀ x y, causesInLife x y → causesAfterDeath x y)
    : ∃ x, causesAfterDeath x trial := ⟨adversary, sharedOrder adversary trial job⟩

/-- ST App. 1.5. Justice after a victory (contrary argument 1). -/
theorem victory_is_incompatible_with_later_subjection_to_the_defeated_enemy_under_the_justice_premise
    (E : Type)
    (elect demon : E)
    (defeated subjectToForPunishment : E → E → Prop)
    (victory : defeated elect demon)
    (justice : ∀ x y, defeated x y → ¬ subjectToForPunishment x y)
    : ¬ subjectToForPunishment elect demon := justice elect demon victory

end Aquinas.Supplement
