import Scholasticism.Lombard.CountingFaultsAndFinalImpenitenceArguments
import Scholasticism.Aquinas.RefusalAndRemedyDisputed
import Scholasticism.Aquinas.MoralEssenceOfGrace
import Scholasticism.Aquinas.TertiaRemission
import Scholasticism.Aquinas.DivineMotionAndTwoOrdersOfPriorityInConversion

namespace Aquinas.ThePowerToPardonAndTheChangeOfWill

/-- III.86.1, arg. 1. The objection juxtaposes Hebrews 12 and 2 Maccabees 9. It needs the outward tears or petition to constitute the penitence under which pardon is promised. -/
theorem the_tears_of_esau_and_the_prayer_of_antiochus_would_be_counterexamples_if_either_outward_response_sufficed_for_true_repentance
    {P : Type}
    (esau antiochus : P)
    (weeps prays genuine pardoned : P → Prop)
    (responses : weeps esau ∧ prays antiochus)
    (denied : ¬ pardoned esau ∧ ¬ pardoned antiochus)
    (outerTest : ∀ p, weeps p ∨ prays p → genuine p) :
    (genuine esau ∧ genuine antiochus) ∧ ¬ (∀ p, genuine p → pardoned p) := by
  have h := outerTest _ (Or.inl responses.1)
  exact ⟨⟨h,outerTest _ (Or.inr responses.2)⟩,fun all => denied.1 (all _ h)⟩

/-- III.86.1, ad 1. The exegesis tests Esau’s tears against his continued ill will toward Jacob in Genesis 27. In Antiochus the object of distress is illness. The reply denies that these conditions support the alleged true penitence. -/
theorem esaus_continued_hostility_and_antiochuss_distress_at_illness_distinguish_their_responses_from_repentance_for_offense_against_god
    {P : Type}
    (esau antiochus : P)
    (weeps prays keepsHostility regretsOnlyPain truePenance : P → Prop)
    (visible : weeps esau ∧ prays antiochus)
    (motives : keepsHostility esau ∧ regretsOnlyPain antiochus)
    (amendment : ∀ p, truePenance p → ¬ keepsHostility p ∧ ¬ regretsOnlyPain p) :
    (weeps esau ∧ ¬ truePenance esau) ∧ (prays antiochus ∧ ¬ truePenance antiochus) := ⟨⟨visible.1,fun h => (amendment _ h).1 motives.1⟩,visible.2,fun h => (amendment _ h).2 motives.2⟩

/-- III.86.1, arg. 2. The objection cites Augustine on malicious opposition to grace and fraternity. Knowing and declaring a fault can occur without petition in humility. The argument treats the inability as absolute. -/
theorem an_absolute_inability_to_humble_oneself_would_block_pardon_through_penitence_even_if_the_fault_were_consciously_acknowledged
    {P : Type}
    (envious : P)
    (knows canHumble canRepent : P → Prop)
    (conscience : knows envious)
    (inability : ¬ canHumble envious)
    (contrition : ∀ p, canRepent p → canHumble p) :
    (knows envious ∧ ¬ canRepent envious) ∧ ¬ (∀ p, knows p → canRepent p) := by
  have no : ¬ canRepent envious := fun h => inability (contrition _ h)
  exact ⟨⟨conscience,no⟩,fun h => no (h _ conscience)⟩

/-- III.86.1, ad 2. The comparison with a patient difficult to cure restricts the claim of inability. Lombard II.43 gives a converted case against the broad impossibility, using the same Psalm on reaching into the sea. Aquinas assigns this further possibility to grace. -/
theorem an_exceptional_conversion_refutes_the_claim_that_a_difficult_to_heal_offense_cannot_be_healed_at_all
    {P : Type}
    (convert : P)
    (obstinate turned pardoned broadSense difficult : P → Prop)
    (past : obstinate convert)
    (newWill : turned convert)
    (description : ∀ p, obstinate p → broadSense p)
    (grace : ∀ p, turned p → pardoned p)
    (obstacle : ∀ p, broadSense p → difficult p) :
    (∃ p, difficult p ∧ pardoned p) ∧ ¬ (∀ p, difficult p → ¬ pardoned p) := by
  obtain ⟨p,h,forgiven⟩ := Lombard.a_converted_obstinate_person_disproves_universal_irremissibility_in_the_broad_sense convert obstinate turned pardoned broadSense past newWill description grace
  have hard := obstacle _ h
  exact ⟨⟨p,hard,forgiven⟩,fun all => all _ hard forgiven⟩

/-- III.86.1, arg. 3. The objection invokes the temporal scope of Matthew 12. It gives an apparent counterexample to unrestricted remission, leaving the identification of the offense to the reply. -/
theorem matthews_denial_of_pardon_in_both_ages_would_exclude_remission_if_the_offense_were_identified_without_further_qualification
    {F : Type}
    (offense : F)
    (forgivenNow forgivenLater remissible : F → Prop)
    (matthew : ¬ forgivenNow offense ∧ ¬ forgivenLater offense)
    (alternatives : ∀ f, remissible f → forgivenNow f ∨ forgivenLater f) :
    ¬ remissible offense := fun h => (alternatives _ h).elim matthew.1 matthew.2

/-- III.86.1, ad 3. Aquinas recapitulates the interpretations established in II–II.14.3. Final impenitence is unremitted. Deliberate malice lacks an ordinary ground of excuse, while extraordinary divine healing is still possible during life. -/
theorem the_final_refusal_of_penance_and_the_loss_of_an_ordinary_remedy_in_a_living_person_do_not_have_the_same_extension
    {P : Type}
    (living finalCase : P)
    (ordinary available healed finalRefusal : P → Prop)
    (ruleOrdinary : ∀ p, ordinary p → available p)
    (loss : ¬ available living)
    (exceptional : healed living)
    (endState : finalRefusal finalCase)
    (exclusion : ∀ p, finalRefusal p → ¬ healed p) :
    (¬ ordinary living ∧ healed living) ∧ ¬ healed finalCase := ⟨Aquinas.RefusalAndRemedyDisputed.a_case_of_divine_healing_can_coexist_with_the_loss_of_an_ordinary_remedy ordinary available healed living ruleOrdinary loss exceptional,exclusion _ endState⟩

/-- III.86.1, s. c.. Ezekiel 18 promises that the converted person’s iniquities will be remembered no more. An arbitrarily chosen offense of that person falls within the stated scope. -/
theorem ezekiels_promise_concerns_all_the_offenses_of_the_person_who_turns
    {P F : Type}
    (person : P)
    (fault : F)
    (turns : P → Prop)
    (committed heldAgainst : P → F → Prop)
    (conversion : turns person)
    (past : committed person fault)
    (promise : ∀ p f, turns p → committed p f → ¬ heldAgainst p f) :
    ¬ heldAgainst person fault := promise _ _ conversion past

/-- III.86.1, co.. Aquinas distinguishes failure of the subject to repent from insufficiency of the remedy. Mutable choice and divine action on the heart oppose the first in this life. Joel and 1 John 2 supply the premises of mercy and the sufficiency of the Passion. Fixed aversion after death has different conditions. -/
theorem a_wayfarers_fault_is_remissible_when_neither_the_capacity_for_conversion_nor_the_efficacy_of_the_passion_is_exhausted
    {F : Type}
    (fault fixedCase : F)
    (wayfarer canRepent efficacy remissible : F → Prop)
    (liberty : ∀ f, wayfarer f → canRepent f)
    (passion : ∀ f, wayfarer f → efficacy f)
    (barriers : ∀ f, ¬ remissible f → ¬ canRepent f ∨ ¬ efficacy f)
    (here : wayfarer fault)
    (fixedWill : ¬ canRepent fixedCase) :
    (remissible fault ∧ canRepent fault) ∧ ¬ wayfarer fixedCase := ⟨⟨Aquinas.Tertia.remissibility_follows_from_the_possibility_of_repentance_and_the_sufficiency_of_the_passion F wayfarer canRepent efficacy remissible liberty passion barriers fault here,liberty _ here⟩,fun h => fixedWill (liberty _ h)⟩

/-- III.86.2, arg. 1. The objection invokes the forgiveness of infants in the absence of actual repentance. Equal divine power is taken to require the same absence of an act for a voluntarily committed fault. -/
theorem a_transfer_from_infant_to_adult_would_follow_if_equal_divine_power_implied_identical_recipient_conditions
    {P : Type}
    (infant adult : P)
    (pardoned repents : P → Prop)
    (baptism : pardoned infant ∧ ¬ repents infant)
    (transfer : pardoned infant → ¬ repents infant → pardoned adult ∧ ¬ repents adult) :
    ¬ (∀ p, pardoned p → repents p) ∧ (pardoned adult ∧ ¬ repents adult) := ⟨fun h => baptism.2 (h _ baptism.1),transfer baptism.1 baptism.2⟩

/-- III.86.2, ad 1. Aquinas distinguishes the inherited condition from an adult’s own mortal choice. Infusion of grace supplies habitual change in the infant. Pardon of the latter involves an actual change of the will, including in adult baptism. -/
theorem habitual_disorder_in_the_infant_and_actual_voluntary_disorder_in_the_adult_require_distinct_modes_of_change
    {P : Type}
    (infant adult : P)
    (inheritedOnly actualFault pardoned habitualChange actualChange : P → Prop)
    (infantCase : inheritedOnly infant ∧ pardoned infant ∧ ¬ actualChange infant)
    (adultCase : actualFault adult ∧ pardoned adult)
    (inheritedRule : ∀ p, inheritedOnly p → pardoned p → habitualChange p)
    (actualRule : ∀ p, actualFault p → pardoned p → actualChange p) :
    (habitualChange infant ∧ ¬ actualChange infant) ∧ actualChange adult := ⟨⟨inheritedRule _ infantCase.1 infantCase.2.1,infantCase.2.2⟩,actualRule _ adultCase.1 adultCase.2⟩

/-- III.86.2, arg. 2. The objection appeals to God’s freedom from the external rites. It reaches its stronger claim only if the word penance has a single exclusively sacramental sense. -/
theorem freedom_from_external_sacramental_means_would_exclude_interior_repentance_only_by_identifying_it_with_external_administration
    {P : Type}
    (penitent : P)
    (remitted receivesRite repents : P → Prop)
    (exceptional : remitted penitent ∧ ¬ receivesRite penitent)
    (identityClaim : ∀ p, repents p → receivesRite p) :
    remitted penitent ∧ ¬ repents penitent := ⟨exceptional.1,fun h => exceptional.2 (identityClaim _ h)⟩

/-- III.86.2, ad 2. The answer limits the argument to penance as a sacrament. III.84.5 had already distinguished Christ’s exceptional grant of remission from the interior movement he gave the woman of John 8. -/
theorem dispensing_with_the_exterior_rite_does_not_prevent_a_graced_interior_conversion_in_the_gospel_case
    {P : Type}
    (woman : P)
    (forgiven received moved repents : P → Prop)
    (pardon : forgiven woman)
    (noExterior : ¬ received woman)
    (inward : moved woman)
    (grace : ∀ p, moved p → repents p) :
    (repents woman ∧ ¬ received woman) ∧ ¬ (∀ p, forgiven p → received p) := Aquinas.TheGestureOfFullnessAndTheNeedForARemedy.the_exterior_rite_can_be_absent_in_christs_exceptional_pardon_while_an_interior_act_of_repentance_is_present woman forgiven received moved repents pardon noExterior inward grace

/-- III.86.2, arg. 3. The objection compares human forgiveness of an enemy with divine mercy. An inference to absence of conversion in the second case needs a premise about how greater mercy acts on the one forgiven. -/
theorem the_human_capacity_to_pardon_an_unrepentant_enemy_supports_the_objection_only_if_greater_mercy_preserves_the_same_lack_of_effect_on_the_other_will
    {P : Type}
    (enemy : P)
    (pardonedByPerson turns pardonedByGod : P → Prop)
    (human : pardonedByPerson enemy ∧ ¬ turns enemy)
    (extension : ∀ p, pardonedByPerson p → ¬ turns p → pardonedByGod p) :
    pardonedByGod enemy ∧ ¬ turns enemy := ⟨extension _ human.1 human.2,human.2⟩

/-- III.86.2, ad 3. The reply identifies a causal power of divine mercy which the human act of forgiveness does not possess. One can pardon another as a human act without producing a changed will in that person. -/
theorem the_power_to_move_the_other_will_to_repentance_is_the_comparison_under_which_divine_mercy_exceeds_human_mercy
    {A P : Type}
    (god human : A)
    (enemy : P)
    (pardons movesToRepent : A → P → Prop)
    (humanCase : pardons human enemy ∧ ¬ movesToRepent human enemy)
    (divinePardon : pardons god enemy)
    (efficacy : ∀ p, pardons god p → movesToRepent god p) :
    (movesToRepent god enemy ∧ ¬ movesToRepent human enemy) ∧ ¬ (∀ a p, pardons a p → movesToRepent a p) := ⟨⟨efficacy _ divinePardon,humanCase.2⟩,fun h => humanCase.2 (h _ _ humanCase.1)⟩

/-- III.86.2, s. c.. Jeremiah 18 gives the direction from turning to the withdrawal of judgment. Aquinas presents the converse as an apparent inference. His determination supplies the further account of restored divine favor needed to conclude necessity. -/
theorem the_promise_of_withdrawing_judgment_if_a_nation_repents_does_not_by_its_conditional_form_alone_establish_the_converse
    {P : Type}
    (people : P)
    (turns relieved : P → Prop)
    (jeremiah : ∀ p, turns p → relieved p)
    (possibleConverseFailure : relieved people ∧ ¬ turns people) :
    (∀ p, turns p → relieved p) ∧ ¬ (∀ p, relieved p → turns p) := ⟨jeremiah,fun h => possibleConverseFailure.2 (h _ possibleConverseFailure.1)⟩

/-- III.86.2, co.. Aquinas expressly recalls the difference between divine and human favor in I–II.110.1. The supernatural good produced by restored friendship in this instance includes turning away from the aversion expressed by the earlier deliberate choice. -/
theorem the_causal_character_of_divine_favor_requires_an_interior_change_when_a_deliberate_aversion_is_forgiven
    {P : Type}
    (person : P)
    (speciallyLoved willsGood receivesGood turnsFromFault intendsAmendment : P → Prop)
    (favor : speciallyLoved person)
    (divineWill : ∀ p, speciallyLoved p → willsGood p)
    (produces : ∀ p, willsGood p → receivesGood p)
    (newDirection : ∀ p, receivesGood p → turnsFromFault p)
    (purpose : ∀ p, turnsFromFault p → intendsAmendment p) :
    receivesGood person ∧ turnsFromFault person ∧ intendsAmendment person := by
  have h := Aquinas.MoralEssenceOfGrace.divine_love_produces_a_good_in_the_recipient speciallyLoved willsGood receivesGood person favor divineWill produces
  have turn := newDirection _ h
  exact ⟨h,turn,purpose _ turn⟩

end Aquinas.ThePowerToPardonAndTheChangeOfWill
