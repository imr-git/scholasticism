import Scholasticism.Lombard.PassibilityAndFourStatesArguments
import Scholasticism.Aquinas.SinDisorderedAppetiteAndPrivativeIgnorance

namespace Aquinas.PassibilityBodilyPainAndSorrow

/-- III.15.4, arg. 1. The objection joins the superiority of the agent in the act to unqualified superiority over the patient. This excludes being acted upon by creatures only under that strong interpretation. -/
theorem a_soul_superior_to_every_creature_cannot_be_acted_upon_if_every_acting_cause_must_be_superior_simpliciter
    {P : Type}
    (christ : P)
    (creature : P → Prop)
    (affects superior : P → P → Prop)
    (office : ∀ p, creature p → ¬ superior p christ)
    (causalRank : ∀ p q, affects p q → superior p q) :
    ¬ (∃ p, creature p ∧ affects p christ) := fun ⟨p,c,a⟩ => office p c (causalRank p christ a)

/-- III.15.4, ad 1. The reply distinguishes the possibility of resisting from the exercise of that possibility. The soul can voluntarily submit to an affect it could have resisted. -/
theorem the_ability_to_resist_a_passion_can_coexist_with_freely_admitting_it
    {E : Type}
    (affect : E)
    (canResist allows undergoes : E → Prop)
    (freedom : canResist affect ∧ allows affect)
    (reception : ∀ e, allows e → undergoes e) :
    (canResist affect ∧ undergoes affect) ∧ ¬ (∀ e, canResist e → ¬ undergoes e) := by
  have h := reception affect freedom.2
  exact ⟨⟨freedom.1,h⟩,fun all => all affect freedom.1 h⟩

/-- III.15.4, arg. 2. Cicero’s vocabulary and the psalm about healing the soul are conjoined. The exclusion requires every affect to fall under the cited word for illness. -/
theorem calling_all_passions_diseases_would_exclude_them_from_christ_if_soul_sickness_requires_sin
    {M : Type}
    (passion sickness sinful : M → Prop)
    (stoicReading : ∀ m, passion m → sickness m)
    (psalm : ∀ m, sickness m → sinful m)
    (innocence : ∀ m, ¬ sinful m) :
    ∀ m, ¬ passion m := fun m h => innocence m (psalm m (stoicReading m h))

/-- III.15.4, ad 2. Aquinas reads Cicero as reporting the Stoics’ restricted use of passion. A human sensitive movement can then fall outside the class they call a disease. -/
theorem the_stoic_ban_on_disordered_perturbations_can_hold_without_removing_an_ordered_sensitive_movement
    {M : Type}
    (movement : M)
    (sensitive disordered stoicPassion : M → Prop)
    (affect : sensitive movement)
    (ordered : ¬ disordered movement)
    (usage : ∀ m, stoicPassion m → disordered m) :
    (sensitive movement ∧ ¬ stoicPassion movement) ∧ ¬ (∀ m, sensitive m → stoicPassion m) := by
  have h := fun s => ordered (usage movement s)
  exact ⟨⟨affect,h⟩,fun all => h (all movement affect)⟩

/-- III.15.4, arg. 3. Romans 7 describes passions of sins. The objection reads this qualified expression as a universal claim about sensitive movements. -/
theorem pauls_passions_of_sins_exclude_every_passion_only_if_all_sensory_affects_are_movements_of_the_fomes
    {M : Type}
    (passion fomes : M → Prop)
    (reading : ∀ m, passion m → fomes m)
    (order : ∀ m, ¬ fomes m) :
    ¬ (∃ m, passion m) := fun ⟨m,h⟩ => order m (reading m h)

/-- III.15.4, s. c.. Lombard’s reading of Psalm 87 distinguishes human grief and personal fault. The further inference to passibility rests on a truly borne human sorrow being an instance of undergoing passion. -/
theorem the_psalms_human_evils_give_a_ground_for_passibility_without_attributing_moral_vice
    {A : Type}
    (sorrow : A)
    (borne sufferedEvil vice : A → Prop)
    (apparentOnly passible : Prop)
    (testimony : borne sorrow)
    (gloss : sufferedEvil sorrow)
    (innocent : ¬ vice sorrow)
    (appearance : apparentOnly → (∀ s, sufferedEvil s → ¬ borne s))
    (reception : (∃ s, borne s ∧ sufferedEvil s ∧ ¬ vice s) → passible) :
    passible ∧ ¬ apparentOnly ∧ ¬ (∀ s, sufferedEvil s → vice s) := by
  have witness := Lombard.the_psalms_evils_include_human_sorrows_without_entailing_moral_vices sorrow borne sufferedEvil vice apparentOnly testimony gloss innocent appearance
  exact ⟨reception witness.1,witness.2⟩

/-- III.15.5, arg. 1. Hilary’s wording about the blow supplies a distinction between what assaults the body and a further claim about sensed pain. The objection takes the latter to be excluded. -/
theorem hilarys_distinction_of_the_impact_of_a_blow_and_the_pain_of_it_leaves_a_blow_without_inferred_pain
    {E : Type}
    (blow : E)
    (strikes bringsPain : E → Prop)
    (contact : strikes blow)
    (hilaryReading : ¬ bringsPain blow) :
    ¬ (∀ e, strikes e → bringsPain e) := fun all => hilaryReading (all blow contact)

/-- III.15.5, ad 1. Aquinas reads Hilary’s denial of necessity as concerning origin. The proximate natural constitution and a perceived injury can still ground pain. The inherited comparison distinguishes pain from desert and domination. -/
theorem genuine_bodily_pain_can_have_a_proximate_natural_cause_in_the_absence_of_a_penal_debt_from_sinful_origin
    {P : Type}
    (christ : P)
    (naturallyAffected feels suffers owesPain ruledByPassion : P → Prop)
    (body : naturallyAffected christ)
    (sensitive : feels christ)
    (pain : ∀ p, naturallyAffected p → feels p → suffers p)
    (origin : ¬ owesPain christ)
    (freedom : ¬ ruledByPassion christ) :
    suffers christ ∧ ¬ (∀ p, suffers p → owesPain p) ∧ ¬ (∀ p, suffers p → ruledByPassion p) := by
  have h := pain christ body sensitive
  exact ⟨h,Lombard.excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone christ suffers owesPain ruledByPassion h origin freedom⟩

/-- III.15.5, arg. 2. The objection runs from a virginal conception by the Spirit to the exclusion of pain on a unique-source premise. -/
theorem exemption_from_sinful_conception_removes_all_necessity_of_pain_if_sinful_conception_is_its_only_source
    {P : Type}
    (christ : P)
    (conceivedInFault necessitated : P → Prop)
    (conception : ¬ conceivedInFault christ)
    (exclusive : ∀ p, necessitated p → conceivedInFault p) :
    ¬ necessitated christ := fun h => conception (exclusive christ h)

/-- III.15.5, ad 2. For the reply, an assumed natural constitution suffices for one necessity, while liability arising from personal sin would require a different premise. -/
theorem natural_necessity_and_obligation_arising_from_guilt_have_distinct_grounds_for_pain
    {P : Type}
    (christ : P)
    (passible naturallyLiable penalDebt guilty : P → Prop)
    (body : passible christ)
    (nature : ∀ p, passible p → naturallyLiable p)
    (innocent : ¬ guilty christ)
    (debt : ∀ p, penalDebt p → guilty p) :
    (naturallyLiable christ ∧ ¬ penalDebt christ) ∧ ¬ (∀ p, naturallyLiable p → penalDebt p) := by
  have n := nature christ body
  have h := fun d => innocent (debt christ d)
  exact ⟨⟨n,h⟩,fun all => h (all christ n)⟩

/-- III.15.5, arg. 3. Aquinas’s objector appeals to the martyrs’ increased ability to bear pain. Suppression of every sensation of pain needs a stronger premise than its alleviation. -/
theorem the_martyrs_example_eliminates_all_pain_only_if_relief_by_contemplation_at_its_maximum_is_complete
    {P : Type}
    (christ : P)
    (highestLove maximumRelief feelsPain : P → Prop)
    (contemplation : highestLove christ)
    (martyrs : ∀ p, highestLove p → maximumRelief p)
    (threshold : ∀ p, maximumRelief p → ¬ feelsPain p) :
    ¬ feelsPain christ := threshold christ (martyrs christ contemplation)

/-- III.15.5, ad 3. The reply places the relevant limit between the mind and sensitive powers. The natural perception of an injury can persist with contemplative enjoyment. -/
theorem mental_fruition_need_not_cancel_sensory_pain_when_the_delight_does_not_overflow_to_the_senses
    (joy injury overflow pain : Prop)
    (mind : joy)
    (sensation : injury)
    (dispensation : ¬ overflow)
    (ordinaryEffect : injury → ¬ overflow → pain) :
    (joy ∧ pain) ∧ ¬ (joy → ¬ pain) := by
  have p := ordinaryEffect sensation dispensation
  exact ⟨⟨mind,p⟩,fun all => all mind p⟩

/-- III.15.5, s. c.. Isaiah 53 describes taking infirmities and bearing pains. The counterauthority depends on interpreting this burden as genuinely felt. -/
theorem isaiahs_sorrow_bearing_attests_real_pain_on_the_reading_that_the_burden_was_truly_understood_as_felt
    {E : Type}
    (burden : E)
    (borne painOfOthers trulyFelt : E → Prop)
    (isaiah : borne burden ∧ painOfOthers burden)
    (reading : ∀ e, borne e → painOfOthers e → trulyFelt e) :
    ∃ e, trulyFelt e ∧ borne e := ⟨burden,reading burden isaiah.1 isaiah.2,isaiah.1⟩

/-- III.15.6, arg. 1. The objector reads Isaiah 42 as an unqualified negation. Whether it denies an affective beginning or domination by the passion is the question in the reply. -/
theorem a_denial_of_all_sorrow_follows_from_isaiah_only_if_the_predicate_ranges_over_every_sensitive_beginning_of_sorrow
    {M : Type}
    (sorrow troubling : M → Prop)
    (isaiah : ∀ m, ¬ troubling m)
    (reading : ∀ m, sorrow m → troubling m) :
    ¬ (∃ m, sorrow m) := fun ⟨m,h⟩ => isaiah m (reading m h)

/-- III.15.6, ad 1. Jerome distinguishes the beginning of sorrow in Matthew 26 from developed passion governing the mind. The two predicates can differ in the same episode. -/
theorem a_beginning_of_sorrow_in_matthew_can_be_true_without_its_domination_of_rational_judgment
    {M : Type}
    (garden : M)
    (beginning affect dominates : M → Prop)
    (matthew : beginning garden)
    (actual : ∀ m, beginning m → affect m)
    (order : ¬ dominates garden) :
    (affect garden ∧ ¬ dominates garden) ∧ ¬ (∀ m, beginning m → dominates m) := ⟨⟨actual garden matthew,order⟩,fun all => order (all garden matthew)⟩

/-- III.15.6, arg. 2. The Stoic argument appealed to in reading Proverbs excludes loss of any good of the wise person. This requires treating virtue as his only good. -/
theorem the_just_person_can_never_grieve_if_only_inalienable_virtue_counts_as_his_good
    {G : Type}
    (loss good virtue : G → Prop)
    (grieves : Prop)
    (grief : grieves → ∃ g, good g ∧ loss g)
    (soleGood : ∀ g, good g → virtue g)
    (secure : ∀ g, virtue g → ¬ loss g) :
    ¬ grieves := fun h => (grief h).elim fun g v => secure g (soleGood g v.1) v.2

/-- III.15.6, ad 2. Aquinas reports the three good Stoic affects and their exclusion of sadness. He adds bodily and external goods as secondary objects of grief in the sensitive appetite. -/
theorem the_loss_of_a_secondary_bodily_good_can_be_grieved_while_the_primary_good_of_reason_is_undisturbed
    {G : Type}
    (bodily : G)
    (secondary lost : G → Prop)
    (sensoryGrief disturbsReason : Prop)
    (good : secondary bodily ∧ lost bodily)
    (response : ∀ g, secondary g → lost g → sensoryGrief)
    (ruleOfReason : ¬ disturbsReason) :
    (sensoryGrief ∧ ¬ disturbsReason) ∧ ¬ (sensoryGrief → disturbsReason) := by
  have h := response bodily good.1 good.2
  exact ⟨⟨h,ruleOfReason⟩,fun all => ruleOfReason (all h)⟩

/-- III.15.6, arg. 3. The objection takes Aristotle’s claim about sorrow and the exclusion of evil in Christ to share the same sense of evil. -/
theorem calling_every_sorrow_an_evil_excludes_it_from_christ_only_if_the_evil_is_of_the_sort_excluded
    {M : Type}
    (sorrow evil admitted : M → Prop)
    (aristotle : ∀ m, sorrow m → evil m)
    (exclusion : ∀ m, evil m → ¬ admitted m) :
    ∀ m, sorrow m → ¬ admitted m := fun m h => exclusion m (aristotle m h)

/-- III.15.6, ad 3. Aquinas distinguishes pain as an evil suffered from the fault of an inordinate affection. He reads Augustine’s evaluation relative to right reason, occasion and time. -/
theorem a_sorrow_that_follows_right_reason_can_be_an_affliction_without_being_a_fault
    {M : Type}
    (grief : M)
    (sorrow fitting affliction fault : M → Prop)
    (event : sorrow grief ∧ fitting grief)
    (painful : ∀ m, sorrow m → affliction m)
    (rectitude : ∀ m, fitting m → ¬ fault m) :
    (affliction grief ∧ ¬ fault grief) ∧ ¬ (∀ m, sorrow m → fault m) := by
  have h := rectitude grief event.2
  exact ⟨⟨painful grief event.1,h⟩,fun all => h (all grief event.1)⟩

/-- III.15.6, arg. 4. The objector reads the offering described in Isaiah 53 as excluding what happens against the will in Augustine’s account of sorrow. The link requires identity of the respect in which it is willed. -/
theorem willing_the_passion_excludes_sorrow_if_the_same_respect_determines_every_relevant_volition
    {E : Type}
    (passion : E)
    (offeredWillingly unwilled sorrow : E → Prop)
    (isaiah : offeredWillingly passion)
    (exclusive : ∀ e, offeredWillingly e → ¬ unwilled e)
    (augustine : ∀ e, sorrow e → unwilled e) :
    ¬ sorrow passion := fun h => exclusive passion isaiah (augustine passion h)

/-- III.15.6, ad 4. The comparison is with taking bitter medicine for health. The willed end and the immediately harmful quality give different respects to the same event. -/
theorem the_passion_can_be_willed_for_redemption_while_in_itself_a_natural_object_of_aversion_and_sorrow
    {E G : Type}
    (passion : E)
    (redemption : G)
    (harmful recoils grieves : E → Prop)
    (leadsTo chosenFor : E → G → Prop)
    (harm : harmful passion)
    (nature : ∀ e, harmful e → recoils e)
    (sorrow : ∀ e, recoils e → grieves e)
    (endOfPassion : leadsTo passion redemption)
    (choice : ∀ e, leadsTo e redemption → chosenFor e redemption) :
    grieves passion ∧ chosenFor passion redemption := ⟨sorrow passion (nature passion harm),choice passion endOfPassion⟩

/-- III.15.6, s. c.. Matthew 26 gives the first-person saying. Ambrose supplies the interpretation according to humanity. The two premises specify both the affect and the nature in which it belongs. -/
theorem the_garden_saying_and_ambroses_human_attribution_support_a_real_sorrow_in_the_assumed_soul
    {P : Type}
    (christ : P)
    (testifiesSorrow sorrowAsMan trulySorrowful : P → Prop)
    (gospel : testifiesSorrow christ)
    (ambrose : ∀ p, testifiesSorrow p → sorrowAsMan p)
    (reality : ∀ p, sorrowAsMan p → trulySorrowful p) :
    sorrowAsMan christ ∧ trulySorrowful christ := ⟨ambrose christ gospel,reality christ (ambrose christ gospel)⟩

end Aquinas.PassibilityBodilyPainAndSorrow
