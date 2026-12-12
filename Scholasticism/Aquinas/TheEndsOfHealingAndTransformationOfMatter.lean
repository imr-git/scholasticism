import Scholasticism.Aquinas.Creation
import Scholasticism.Aquinas.TheBeneficiariesOfSignsAndTheLimitsOfAnEclipseInference

namespace Aquinas.TheEndsOfHealingAndTransformationOfMatter

/-- III.44.3, arg. 1. The first objection compares the value of soul and body with their alleged visible works. Its denial of an inward work depends on treating all such work as externally observable in the same way as bodily restoration. -/
theorem absence_of_a_visible_change_of_mind_does_not_establish_absence_of_an_interior_work_without_a_visibility_premise
    {P : Type}
    (hearer : P)
    (innerWork observed : P → Prop)
    (visibleRecord : ¬ observed hearer)
    (visibility : ∀ p, innerWork p → observed p) :
    ¬ innerWork hearer := fun work => visibleRecord (visibility _ work)

/-- III.44.3, ad 1. Aquinas distinguishes inner justification as the end of signs from the visible acts of the apostles in Acts 4. He invokes the manner of moving a reasonable creature through its free judgment. I–II.113.3 yields free acceptance in the stated case and so excludes coercion. -/
theorem an_interior_justification_of_a_capable_person_need_not_coerce_the_will_to_be_effective
    {P : Type}
    (hearer : P)
    (justified capable moved accepts coerced : P → Prop)
    (grace : justified hearer)
    (adult : capable hearer)
    (mover : ∀ p, justified p → moved p)
    (rational : ∀ p, moved p → capable p → accepts p)
    (voluntary : ∀ p, accepts p → ¬ coerced p) :
    (justified hearer ∧ accepts hearer) ∧ ¬ coerced hearer := by
  have chosen := Aquinas.MoralJustification.a_capable_adult_is_moved_through_free_acceptance justified capable moved accepts hearer grace adult mover rational
  exact ⟨⟨grace,chosen⟩,voluntary hearer chosen⟩

/-- III.44.3, arg. 2. Mark 8 reports indistinct sight followed by clear sight. This precludes the assumption that the specific man already had the final degree of sight at the first stage. The further inference about divine power depends on requiring an instantaneous effect. -/
theorem the_two_stages_in_marks_report_are_a_counterexample_to_uniform_instantaneous_recovery
    {T : Type}
    (first later : T)
    (partialSight clearSight : T → Prop)
    (firstStage : partialSight first ∧ ¬ clearSight first)
    (finalStage : clearSight later) :
    (partialSight first ∧ clearSight later) ∧ first ≠ later := ⟨⟨firstStage.1,finalStage⟩,fun eq => firstStage.2 (eq ▸ finalStage)⟩

/-- III.44.3, ad 2. Bede reads Mark’s gradual cure as a sign of successive intellectual illumination through grace. The proof distinguishes the work’s chosen course from what would have been possible. Aquinas also uses touch as a sign of the operation of the incarnate Word. -/
theorem an_agent_able_to_restore_sight_in_one_act_may_choose_a_gradual_effect_to_signify_growth_in_understanding
    {E : Type}
    (cure : E)
    (canBeImmediate chosenGradual signifiesGrowth : E → Prop)
    (power : canBeImmediate cure)
    (course : chosenGradual cure)
    (bede : ∀ e, chosenGradual e → signifiesGrowth e) :
    (canBeImmediate cure ∧ signifiesGrowth cure) ∧ ¬ (∀ e, chosenGradual e → ¬ canBeImmediate e) := ⟨⟨power,bede _ course⟩,fun all => all _ course power⟩

/-- III.44.3, arg. 3. John 9 denies the proposed causal attribution to the man or his parents in that particular case. It defeats a universal inference by which each impairment would imply individual culpability. This leaves open Aquinas’s different reading of the paralytic. -/
theorem johns_man_born_blind_precludes_a_universal_attribution_of_bodily_illness_to_the_individuals_sin
    {P : Type}
    (man : P)
    (blind causedByPersonalSin : P → Prop)
    (john : blind man ∧ ¬ causedByPersonalSin man) :
    ¬ (∀ p, blind p → causedByPersonalSin p) := fun general => john.2 (general man john.1)

/-- III.44.3, ad 3. Aquinas uses a distinction between what is more readily seen and what is greater. The earlier principle that a particular bodily restoration can signify a spiritual end gives this sign relation. No rule identifying a patient’s illness with their moral fault is required. -/
theorem the_visible_cure_can_serve_as_evidence_for_unseen_forgiveness_even_if_forgiveness_is_the_greater_good
    {E P : Type}
    (work : E)
    (patient : P)
    (bodily : E → P → Prop)
    (signifies visible : E → Prop)
    (healing : bodily work patient)
    (endRule : ∀ e p, bodily e p → signifies e)
    (publicity : visible work) :
    ((∃ p, bodily work p) ∧ signifies work) ∧ visible work := ⟨Aquinas.Tertia.a_particular_bodily_healing_can_be_a_sign_of_a_universal_spiritual_end E P work patient bodily signifies healing endRule,publicity⟩

/-- III.44.3, arg. 4. The objection compares commands of silence with the commission in Mark 5. It supposes that confirmation of doctrine requires public reporting by every recipient. Such necessity is a further premise beyond the general evidential end. -/
theorem a_command_of_silence_conflicts_with_the_evidential_purpose_only_if_each_individual_cure_must_be_published
    {E : Type}
    (quiet : E)
    (servesTeaching mustReport : E → Prop)
    (purpose : servesTeaching quiet)
    (silence : ¬ mustReport quiet) :
    ¬ (∀ e, servesTeaching e → mustReport e) := fun every => silence (every _ purpose)

/-- III.44.3, ad 4. Chrysostom interprets Mark 5 and the injunctions to silence by the object of the praise. When one account directs thanks to God and another would seek personal acclaim, the same rule of purpose allows different instructions. -/
theorem a_report_ordered_to_divine_praise_and_an_attempt_to_glorify_a_person_for_his_own_sake_are_different_cases
    {E : Type}
    (home personal : E)
    (honorsGod merelyPersonal reportDue : E → Prop)
    (gratitude : honorsGod home)
    (vanity : merelyPersonal personal)
    (commission : ∀ e, honorsGod e → reportDue e)
    (reserve : ∀ e, merelyPersonal e → ¬ reportDue e) :
    (reportDue home ∧ ¬ reportDue personal) ∧ home ≠ personal := by
  have speak := commission home gratitude
  have quiet := reserve personal vanity
  exact ⟨⟨speak,quiet⟩,fun eq => quiet (eq ▸ speak)⟩

/-- III.44.3, s. c.. Mark 7:37 joins the acclamation concerning the goodness of the works to the restoration of hearing and speech. These are narrated instances from which the article begins its question about fittingness. -/
theorem marks_report_of_restored_hearing_and_speech_supplies_concrete_instances_of_the_acclamation
    {E : Type}
    (hearing speech : E)
    (restoresSense restoresSpeech praised : E → Prop)
    (mark : restoresSense hearing ∧ praised hearing)
    (second : restoresSpeech speech ∧ praised speech) :
    (∃ e, restoresSense e ∧ praised e) ∧ (∃ e, restoresSpeech e ∧ praised e) := ⟨⟨hearing,mark⟩,⟨speech,second⟩⟩

/-- III.44.4, arg. 1. The objection treats a work concerning plants and the greater dignity of animals as requiring a corresponding work concerning animals. Its inference requires a coverage principle based on rank. -/
theorem the_fig_tree_implies_a_required_work_on_every_nobler_animal_only_if_the_kinds_are_ranked_as_independent_demands
    {K : Type}
    (plant animal : K)
    (sign : K → Prop)
    (nobler : K → K → Prop)
    (fig : sign plant)
    (hierarchy : nobler animal plant)
    (extension : ∀ x y, nobler x y → sign y → sign x) :
    sign animal := extension _ _ hierarchy fig

/-- III.44.4, ad 1. The reply adduces the fish in Luke 5 and John 21 and distinguishes the destruction of the swine as permitted. The fish already provide an instance involving nonhuman animals. Permission concerning another event leaves direct agency there a distinct claim. -/
theorem an_abundant_catch_supplies_an_animal_example_without_classifying_the_swines_loss_as_a_direct_work_by_christ
    {E : Type}
    (catchEvent swine : E)
    (animal direct permitted : E → Prop)
    (fish : animal catchEvent ∧ direct catchEvent)
    (distinction : permitted swine ∧ ¬ direct swine) :
    (∃ e, animal e ∧ direct e) ∧ ¬ (∀ e, permitted e → direct e) := ⟨⟨catchEvent,fish⟩,fun all => distinction.2 (all _ distinction.1)⟩

/-- III.44.4, arg. 2. The objection treats the withering as punishment and observes that a tree is not blameworthy for failing to bear fruit out of season. Under the stated principle personal desert cannot explain the case. -/
theorem a_rule_requiring_fault_for_a_just_punishment_rules_out_punishing_the_fig_tree_for_its_own_fault
    {T : Type}
    (fig : T)
    (culpable justlyPunished : T → Prop)
    (season : ¬ culpable fig)
    (justice : ∀ t, justlyPunished t → culpable t) :
    ¬ justlyPunished fig := fun h => season (justice _ h)

/-- III.44.4, ad 2. Aquinas follows Chrysostom in excluding personal guilt of a nonsentient tree and Hilary in reading it as a figure. The object through which the sign is given and the subject to whom moral censure applies occupy different roles. -/
theorem an_event_involving_a_tree_can_signify_judgment_for_human_benefit_without_ascribing_guilt_to_the_tree
    {S P : Type}
    (tree : S)
    (hearer : P)
    (signFor : S → P → Prop)
    (culpableTree : S → Prop)
    (figure : signFor tree hearer)
    (nature : ¬ culpableTree tree) :
    (signFor tree hearer ∧ ¬ culpableTree tree) ∧ ¬ (∀ s p, signFor s p → culpableTree s) := ⟨⟨figure,nature⟩,fun all => nature (all _ _ figure)⟩

/-- III.44.4, arg. 3. The objection cites signs associated with Moses, Joshua and Elijah. Requiring an action concerning an element does not yet require the very mode in which an earlier biblical narrative described it. -/
theorem coverage_of_water_and_air_requires_repetition_of_ancient_signs_only_if_the_range_of_subjects_fixes_the_mode_of_action
    {E : Type}
    (calming parting : E)
    (concernsWater : E → Prop)
    (different : calming ≠ parting)
    (sea : concernsWater calming) :
    (∃ e, concernsWater e) ∧ ¬ (∀ e, concernsWater e → e = parting) := ⟨⟨calming,sea⟩,fun all => different (all _ sea)⟩

/-- III.44.4, ad 3. Matthew 8 narrates a calm at the command to the wind and sea. One work can therefore supply both examples sought in the objection. Its peaceful effect is also what Aquinas takes to suit Christ’s mission. -/
theorem stilling_the_water_and_wind_is_a_work_in_both_elements_and_fits_the_peacemaking_end
    {E : Type}
    (calming : E)
    (concernsAir concernsWater restoresPeace : E → Prop)
    (gospel : concernsAir calming ∧ concernsWater calming)
    (calm : restoresPeace calming) :
    ∃ e, concernsAir e ∧ concernsWater e ∧ restoresPeace e := ⟨calming,gospel.1,gospel.2,calm⟩

/-- III.44.4, arg. 4. The objection assumes that government of an existing world presupposes initial creation, then classifies the multiplication as another act of creating. The inference relies on this additional classification. -/
theorem the_bread_question_depends_on_identifying_multiplication_with_originating_matter_without_a_prior_subject
    {E : Type}
    (loaves : E)
    (multiplication creation presupposesMatter : E → Prop)
    (increase : multiplication loaves)
    (assimilation : ∀ e, multiplication e → creation e)
    (origin : ∀ e, creation e → ¬ presupposesMatter e) :
    ¬ presupposesMatter loaves := origin _ (assimilation _ increase)

/-- III.44.4, ad 4. Augustine’s grain analogy leads Aquinas to propose transformation of material when accounting for the loaves. The principle from I.45.8 separates such change from origination without material. The formal deduction is conditional on his explanatory premise and does not establish the physical source of the bread. -/
theorem conversion_of_prior_material_in_the_loaves_excludes_creation_from_nothing_in_that_operation
    {E M : Type}
    (loaves : E)
    (conversion creation : E → Prop)
    (changes uses : E → M → Prop)
    (interpretation : conversion loaves)
    (basis : ∀ e, conversion e → ∃ m, changes e m)
    (material : ∀ e m, changes e m → uses e m)
    (fromNothing : ∀ e m, creation e → ¬ uses e m) :
    conversion loaves ∧ ¬ creation loaves := ⟨interpretation,Aquinas.Prima.natural_generation_presupposes_created_material E M conversion creation changes uses basis material fromNothing loaves interpretation⟩

/-- III.44.4, s. c.. Aquinas identifies Christ with divine Wisdom and reads Wisdom 8:1 on wise governance as the contrary authority. Predicating the ordering of Wisdom thus carries over to Christ under that identification. -/
theorem the_identification_with_divine_wisdom_connects_wisdoms_ordering_to_the_fittingness_question
    {P : Type}
    (christ wisdom : P)
    (ordersWell : P → Prop)
    (identification : christ = wisdom)
    (scripture : ordersWell wisdom) :
    ordersWell christ := identification ▸ scripture

end Aquinas.TheEndsOfHealingAndTransformationOfMatter
