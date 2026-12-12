import Scholasticism.Aquinas.HatredItsGravityAndItsCausesDisputed
import Scholasticism.Aquinas.CharityAndAcedia

namespace Aquinas.SorrowAndTheDivineGoodDisputed

/-- II-II.35.1, arg. 1. The objection combines Damascene’s treatment of acedia as sorrow with Aristotle on praise and blame. It takes the latter to concern every qualified episode. -/
theorem treating_aristotles_judgment_on_passions_as_unrestricted_would_exclude_blame_for_acedia
    {A : Type}
    (passion blameworthy : A → Prop)
    (acedia : A)
    (damascene : passion acedia)
    (unrestrictedReading : ∀ a, passion a → ¬ blameworthy a) :
    ¬ blameworthy acedia := unrestrictedReading acedia damascene

/-- II-II.35.1, arg. 2. A regular hour for the onset of a monk’s disturbance is taken as establishing that the disturbance is wholly bodily. -/
theorem the_objection_from_cassians_noonday_observation_depends_on_reducing_the_episode_to_a_bodily_defect
    {E : Type}
    (atFixedHour purelyBodily culpable : E → Prop)
    (episode : E)
    (cassian : atFixedHour episode)
    (reduction : ∀ e, atFixedHour e → purelyBodily e)
    (bodilyDefect : ∀ e, purelyBodily e → ¬ culpable e) :
    ¬ culpable episode := bodilyDefect episode (reduction episode cassian)

/-- II-II.35.1, arg. 3. Cassian’s discontented monk admires distant communities. The objection treats the comparison as humble and the act proceeding from it as blameless. -/
theorem the_objection_from_other_monasteries_takes_discontent_with_local_goods_as_a_mark_of_humility
    {A : Type}
    (admiresDistant fromHumility culpable : A → Prop)
    (comparison : A)
    (exampleOfPraise : admiresDistant comparison)
    (proposedRoot : ∀ a, admiresDistant a → fromHumility a)
    (principle : ∀ a, fromHumility a → ¬ culpable a) :
    ¬ culpable comparison := principle comparison (proposedRoot comparison exampleOfPraise)

/-- II-II.35.1, arg. 4. Sirach 21 urges flight from sin, and Cassian urges resistance to acedia. The apparent conflict depends on interpreting both as directives about the same withdrawal. -/
theorem the_objection_from_resisting_acedia_identifies_avoiding_sin_with_withdrawing_from_its_assault
    {T : Type}
    (sinful requiresWithdrawal : T → Prop)
    (temptation : T)
    (sirachReading : ∀ t, sinful t → requiresWithdrawal t)
    (cassian : ¬ requiresWithdrawal temptation) :
    ¬ sinful temptation := fun h => cassian (sirachReading temptation h)

/-- II-II.35.1, s. c.. The opposing text reads Sirach 6 as forbidding acedia in bearing the bonds of spiritual wisdom and takes what Scripture forbids as sinful. -/
theorem sirachs_command_to_bear_the_bonds_of_wisdom_locates_sorrow_at_that_good_under_a_prohibition
    {A : Type}
    (forbidden sinful : A → Prop)
    (rejectsWisdom : A)
    (readingOfSirach : forbidden rejectsWisdom)
    (precept : ∀ a, forbidden a → sinful a) :
    sinful rejectsWisdom := precept rejectsWisdom readingOfSirach

/-- II-II.35.1, ad 1. Aquinas distinguishes a passion as such from its object and measure. Sorrow about a real evil may still be excessive through its disabling effect. -/
theorem a_fitting_object_of_sorrow_does_not_suffice_if_its_weight_disables_good_action
    {S : Type}
    (appropriateObject preventsGood properlyMeasured : S → Prop)
    (sorrow : S)
    (objectOfGrief : appropriateObject sorrow)
    (burden : preventsGood sorrow)
    (measure : ∀ s, properlyMeasured s → ¬ preventsGood s) :
    appropriateObject sorrow ∧ ¬ properlyMeasured sorrow := Aquinas.CharityAndAcedia.sorrow_can_fail_by_its_object_or_by_disabling_good_action appropriateObject preventsGood properlyMeasured sorrow objectOfGrief burden measure

/-- II-II.35.1, ad 2. Aquinas explains Cassian’s example by hunger and heat affecting bodily organs, increasing susceptibility to sorrow. The conclusion concerns a disposition. -/
theorem the_regular_incidence_of_a_bodily_condition_can_explain_susceptibility_through_the_sensitive_appetite
    {T : Type}
    (fastingInHeat bodilyBurden susceptibleToSorrow : T → Prop)
    (noon : T)
    (hoursOfTheFast : fastingInHeat noon)
    (bodilyOrgan : ∀ t, fastingInHeat t → bodilyBurden t)
    (sensitiveAppetite : ∀ t, bodilyBurden t → susceptibleToSorrow t) :
    susceptibleToSorrow noon := sensitiveAppetite noon (bodilyOrgan noon hoursOfTheFast)

/-- II-II.35.1, ad 3. The reply grants the humble acknowledgment of a defect. It attributes disparagement of one’s own God-given goods to ingratitude and permits esteem for goods given to others. -/
theorem recognizing_ones_limit_and_esteeming_anothers_gift_can_coexist_with_gratitude_for_ones_own
    {P : Type}
    (recognizesLimit esteemsAnother thanksForOwn despisesOwn : P → Prop)
    (monk : P)
    (selfKnowledge : recognizesLimit monk)
    (esteem : esteemsAnother monk)
    (gratitude : thanksForOwn monk)
    (incompatible : ∀ p, thanksForOwn p → ¬ despisesOwn p) :
    ∃ p, recognizesLimit p ∧ esteemsAnother p ∧ ¬ despisesOwn p := ⟨monk, selfKnowledge, esteem, incompatible monk gratitude⟩

/-- II-II.35.1, ad 4. The reply distinguishes temptations in which continued attention increases the incentive from those in which sustained attention to a spiritual good weakens it. This difference explains flight or resistance. -/
theorem the_effect_of_sustained_attention_can_call_for_different_responses_to_different_temptations
    {T : Type}
    (weakens strengthens withdraw persist : T → Prop)
    (acedia other : T)
    (contemplation : weakens acedia)
    (contraryCase : strengthens other)
    (resistance : ∀ t, weakens t → persist t)
    (flight : ∀ t, strengthens t → withdraw t) :
    persist acedia ∧ withdraw other := ⟨resistance acedia contemplation, flight other contraryCase⟩

/-- II-II.35.2, arg. 1. The objection points to sorrow over continence or abstinence. Aversion to a spiritual good in general cannot uniquely identify a particular vice. -/
theorem a_feature_shared_by_two_distinct_vices_cannot_identify_one_of_them_by_itself
    {V : Type}
    (avoidsSomeSpiritualGood : V → Prop)
    (lust gluttony : V)
    (continence : avoidsSomeSpiritualGood lust)
    (abstinence : avoidsSomeSpiritualGood gluttony)
    (distinct : lust ≠ gluttony) :
    ¬ (∀ v w, avoidsSomeSpiritualGood v → avoidsSomeSpiritualGood w → v = w) := fun h => distinct (h lust gluttony continence abstinence)

/-- II-II.35.2, arg. 2. The objection supposes that a distinct vice would require a distinct virtue named for joy and invokes the absence of such a habit. -/
theorem the_objection_from_joy_transfers_distinct_habit_status_across_the_contrary_pair
    {V A : Type}
    (specialVice : V → Prop)
    (specialVirtue : A → Prop)
    (opposed : V → A → Prop)
    (acedia : V)
    (joy : A)
    (opposition : opposed acedia joy)
    (accompanyingHabit : ∀ v a, opposed v a → specialVice v → specialVirtue a)
    (absence : ¬ specialVirtue joy) :
    ¬ specialVice acedia := fun h => absence (accompanyingHabit acedia joy opposition h)

/-- II-II.35.2, arg. 3. The objection reasons that an aversion specified by toil would coincide with laziness and notes that laziness and acedia have different opposites. -/
theorem the_objection_from_bodily_rest_requires_labor_to_exhaust_the_ways_of_specifying_spiritual_sorrow
    {V O : Type}
    (opposite : V → O)
    (sloth acedia : V)
    (diligence joy : O)
    (specifiedOnlyByToil : V → Prop)
    (laziness : opposite sloth = diligence)
    (acediaOpposite : opposite acedia = joy)
    (diverse : joy ≠ diligence)
    (reduction : ∀ v, specifiedOnlyByToil v → v = sloth) :
    ¬ specifiedOnlyByToil acedia := fun h => diverse (acediaOpposite.symm.trans ((congrArg opposite (reduction acedia h)).trans laziness))

/-- II-II.35.2, s. c.. The opposing authority relies on the kind of distinction intended in Gregory’s separate enumeration of acedia. -/
theorem gregorys_distinction_supports_separate_classification_given_his_enumeration_of_kinds_of_vice
    {V : Type}
    (listedSeparately distinctKind : V → Prop)
    (acedia : V)
    (gregory : listedSeparately acedia)
    (division : ∀ v, listedSeparately v → distinctKind v) :
    distinctKind acedia := division acedia gregory

/-- II-II.35.2, ad arg.. The joint reply uses the previous account of a specific object. Acedia and discomfort have distinct objects even if both can keep a person from the same difficult task. -/
theorem the_divine_good_and_the_bodily_burden_distinguish_the_acts_invoked_in_the_joint_reply
    {S G : Type}
    (saddens : S → G)
    (acedia discomfort : S)
    (divineGood toil : G)
    (acediaObject : saddens acedia = divineGood)
    (discomfortObject : saddens discomfort = toil)
    (distinct : divineGood ≠ toil) :
    acedia ≠ discomfort := Aquinas.CharityAndAcedia.sorrow_at_the_divine_good_has_a_distinctive_object saddens acedia discomfort divineGood toil acediaObject discomfortObject distinct

end Aquinas.SorrowAndTheDivineGoodDisputed
