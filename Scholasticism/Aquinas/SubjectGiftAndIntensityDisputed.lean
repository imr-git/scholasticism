import Scholasticism.Aquinas.CharityAsFormDisputed
import Scholasticism.Aquinas.CharityAndGrowth

namespace Aquinas.SubjectGiftAndIntensityDisputed

/-- II-II.24.1, arg. 1. The objection generalizes Aristotle’s attribution of love to the concupiscible appetite. -/
theorem assigning_every_love_to_sense_appetite_would_put_charity_there
    {A : Type}
    (love isSensitive : A → Prop)
    (charity : A)
    (loveOfGod : love charity)
    (broadAssignment : ∀ a, love a → isSensitive a) :
    isSensitive charity := broadAssignment charity loveOfGod

/-- II-II.24.1, arg. 2. The objector invokes the excellence of charity as virtue and identifies the subject of virtue with reason. -/
theorem the_objection_about_reason_presumes_all_virtue_to_be_seated_in_reason_in_one_sense
    {V : Type}
    (eminentVirtue virtue seatedInReason : V → Prop)
    (charity : V)
    (rank : eminentVirtue charity)
    (genus : ∀ v, eminentVirtue v → virtue v)
    (uniformSubject : ∀ v, virtue v → seatedInReason v) :
    seatedInReason charity := uniformSubject charity (genus charity rank)

/-- II-II.24.1, arg. 3. First Corinthians 16 commands that everything be done in charity. The objection identifies a habit directing every act with the power from which free choices proceed. -/
theorem general_direction_of_acts_fixes_a_subject_only_if_it_identifies_the_power_ordering_them
    {V A P : Type}
    (directs : V → A → Prop)
    (seatedIn : V → P → Prop)
    (charity : V)
    (freeChoice : P)
    (paul : ∀ a, directs charity a)
    (subjectInference : ∀ v, (∀ a, directs v a) → seatedIn v freeChoice) :
    seatedIn charity freeChoice := subjectInference charity paul

/-- II-II.24.1, s. c.. The sed contra compares the good sought by charity with the good as object of will. -/
theorem the_common_good_as_object_places_charity_in_will_under_an_appropriate_power_rule
    {A G : Type}
    (objectOf : A → G)
    (intellectualGood : G → Prop)
    (inWill : A → Prop)
    (charity : A)
    (goodObject : intellectualGood (objectOf charity))
    (appropriateAppetite : ∀ a, intellectualGood (objectOf a) → inWill a) :
    inWill charity := appropriateAppetite charity goodObject

/-- II-II.24.1, ad 1. The reply excludes a sensible appetite from the intelligible divine good. The proof applies precisely the range argument used for hope at II–II.18.1. -/
theorem the_range_limitation_applied_to_hope_also_excludes_sensory_appetite_as_subject_of_charity
    {P G : Type}
    (reaches : P → G → Prop)
    (sensible : G → Prop)
    (concupiscible : P)
    (divineGood : G)
    (rangeOfSense : ∀ g, reaches concupiscible g → sensible g)
    (transcendence : ¬ sensible divineGood) :
    ¬ reaches concupiscible divineGood := Aquinas.HopeInItsSubjects.divine_good_exceeds_the_scope_of_sense_appetite reaches sensible concupiscible divineGood rangeOfSense transcendence

/-- II-II.24.1, ad 2. The reply distinguishes will’s kinship with reason from reason as subject or regulating norm and invokes Ephesians 3 on surpassing knowledge. -/
theorem a_relation_to_reason_through_the_will_does_not_make_human_reason_the_measure_of_charity
    {V : Type}
    (inWill relatedToReason measuredByHumanReason : V → Prop)
    (charity : V)
    (subjectOfCharity : inWill charity)
    (affinity : ∀ v, inWill v → relatedToReason v)
    (divineMeasure : ¬ measuredByHumanReason charity) :
    ¬ (∀ v, relatedToReason v → measuredByHumanReason v) := fun h => divineMeasure (h charity (affinity charity subjectOfCharity))

/-- II-II.24.1, ad 3. The reply accepts the unity of free choice and will as a power while distinguishing their acts by object in the language of Ethics III. -/
theorem one_power_can_have_an_act_regarding_the_end_and_an_act_choosing_means
    {A P : Type}
    (powerOf : A → P)
    (concernsMeans : A → Prop)
    (choice willingEnd : A)
    (onePower : powerOf choice = powerOf willingEnd)
    (differingObjects : concernsMeans choice ∧ ¬ concernsMeans willingEnd) :
    ¬ (∀ a b, powerOf a = powerOf b → (concernsMeans a ↔ concernsMeans b)) := fun h => differingObjects.2 ((h choice willingEnd onePower).1 differingObjects.1)

/-- II-II.24.2, arg. 1. Dionysius describes divine good as lovable by every creature. The objection assimilates this common love to the theological virtue. -/
theorem the_dionysian_premise_gives_natural_charity_only_if_natural_love_is_identified_with_charity
    {P : Type}
    (naturalLove charityFromNature : P → Prop)
    (person : P)
    (dionysius : naturalLove person)
    (identification : ∀ p, naturalLove p → charityFromNature p) :
    charityFromNature person := identification person dionysius

/-- II-II.24.2, arg. 2. The objection ranks God as supremely good and takes greater lovableness to imply greater ease of love by the human agent. -/
theorem supreme_lovableness_makes_divine_love_easiest_only_if_the_objects_rank_determines_a_finite_lovers_ease
    {G : Type}
    (moreLovable easierForPerson : G → G → Prop)
    (god finiteGood : G)
    (supremeGood : moreLovable god finiteGood)
    (transfer : ∀ x y, moreLovable x y → easierForPerson x y) :
    easierForPerson god finiteGood := transfer god finiteGood supremeGood

/-- II-II.24.2, arg. 3. The objection reads the pure heart, good conscience and unfeigned faith in First Timothy 1 as acts from which charity is acquired. -/
theorem the_inference_from_first_timothy_to_acquired_charity_needs_to_make_a_preceding_act_the_cause_of_the_habit
    {A H : Type}
    (precedes accountsForHabit : A → H → Prop)
    (preparation : A)
    (charity : H)
    (paulineSequence : precedes preparation charity)
    (strongerReading : ∀ a h, precedes a h → accountsForHabit a h) :
    accountsForHabit preparation charity := strongerReading preparation charity paulineSequence

/-- II-II.24.2, s. c.. Romans 5 supplies the attribution of charity in the heart to the Holy Spirit who is given. -/
theorem the_gift_of_the_spirit_is_the_source_of_the_charity_poured_into_hearts_in_romans
    {P : Type}
    (spiritGiven charityPouredIntoHeart : P → Prop)
    (recipient : P)
    (gift : spiritGiven recipient)
    (romans : ∀ p, spiritGiven p → charityPouredIntoHeart p) :
    ∃ p, spiritGiven p ∧ charityPouredIntoHeart p := ⟨recipient, gift, romans recipient gift⟩

/-- II-II.24.2, ad 1. Aquinas restricts Dionysius’s universal attribution to the sharing of natural goods and places charity on the plane of supernatural communication. -/
theorem a_supernatural_fellowship_requires_an_explanation_beyond_natural_love_of_the_divine_good
    {E : Type}
    (withinNature producedByNature divineParticipation : E → Prop)
    (charity : E)
    (fellowship : divineParticipation charity)
    (supernatural : ∀ e, divineParticipation e → ¬ withinNature e)
    (proportion : ∀ e, producedByNature e → withinNature e) :
    ¬ producedByNature charity := Aquinas.CharityAndGrowth.a_supernatural_effect_exceeds_unaided_natural_causation withinNature producedByNature divineParticipation charity fellowship supernatural proportion

/-- II-II.24.2, ad 2. The reply compares our knowledge through sensibles with our appetitive inclination to visible goods. -/
theorem the_object_most_lovable_in_itself_can_exceed_what_is_easiest_for_a_limited_recipient
    {G : Type}
    (mostLovableInItself easiestForRecipient reachesWithoutHelp : G → Prop)
    (god : G)
    (supreme : mostLovableInItself god)
    (finiteAffect : ¬ reachesWithoutHelp god)
    (ease : ∀ g, easiestForRecipient g → reachesWithoutHelp g) :
    ¬ (∀ g, mostLovableInItself g → easiestForRecipient g) := fun h => finiteAffect (ease god (h god supreme))

/-- II-II.24.2, ad 3. Aquinas offers preparation for infusion as one reading of First Timothy and distinguishes other texts about preceding faith, hope and fear in the same way. -/
theorem an_act_can_prepare_for_a_habit_without_producing_the_habit_by_its_own_power
    {A H : Type}
    (preparesFor producesUnaided : A → H → Prop)
    (act : A)
    (charity : H)
    (disposition : preparesFor act charity)
    (infusion : ¬ producesUnaided act charity) :
    ¬ (∀ a h, preparesFor a h → producesUnaided a h) := fun h => infusion (h act charity disposition)

/-- II-II.24.3, arg. 1. Matthew 25 assigns talents according to capacity. The objection equates the relevant measure with the recipient’s natural capacity. -/
theorem the_argument_from_the_talents_assumes_that_the_capacity_named_in_the_parable_is_purely_natural
    {P D : Type}
    (given measuredInParable naturalCapacity : P → D)
    (recipient : P)
    (matthewReading : given recipient = measuredInParable recipient)
    (identification : measuredInParable recipient = naturalCapacity recipient) :
    given recipient = naturalCapacity recipient := matthewReading.trans identification

/-- II-II.24.3, arg. 2. The objection compares form with matter and glory with grace and extends their proportionality to charity and nature. -/
theorem transferring_the_material_analogy_requires_a_common_measure_for_nature_and_charity
    {K : Type}
    (isCompletionOf sharesMeasure : K → K → Prop)
    (charity nature : K)
    (perfection : isCompletionOf charity nature)
    (unrestrictedAnalogy : ∀ x y, isCompletionOf x y → sharesMeasure x y) :
    sharesMeasure charity nature := unrestrictedAnalogy charity nature perfection

/-- II-II.24.3, arg. 3. The objection appeals to Lombard II.3 on angelic gifts and to the shared description of beatitude in Matthew 22 and Luke 20. -/
theorem the_analogy_with_angels_needs_to_transfer_the_measure_of_a_gift_from_one_kind_of_recipient_to_another
    {K : Type}
    (sharesBeatitude : K → K → Prop)
    (fixedByNaturalCapacity : K → Prop)
    (angels humans : K)
    (lombardReading : fixedByNaturalCapacity angels)
    (scripturalComparison : sharesBeatitude angels humans)
    (transfer : ∀ x y, sharesBeatitude x y → fixedByNaturalCapacity x → fixedByNaturalCapacity y) :
    fixedByNaturalCapacity humans := transfer angels humans scripturalComparison lombardReading

/-- II-II.24.3, s. c.. John 3 and First Corinthians 12 are read as affirming the Spirit’s freedom in giving. The proof makes explicit the case that rules out fixation by unaided natural capacity. -/
theorem different_distributions_to_equally_endowed_recipients_refute_an_exclusive_natural_capacity_test
    {P N D : Type}
    (naturalCapacity : P → N)
    (gift : P → D)
    (first second : P)
    (sameCapacity : naturalCapacity first = naturalCapacity second)
    (distribution : gift first ≠ gift second) :
    ¬ (∀ x y, naturalCapacity x = naturalCapacity y → gift x = gift y) := Aquinas.CharityAndGrowth.the_measure_of_a_gift_need_not_be_fixed_by_natural_capacity naturalCapacity gift first second sameCapacity distribution

/-- II-II.24.3, ad 1. The reply interprets capacity as a preparation already moved by the Spirit and refers to Colossians 1 on being made fit. -/
theorem a_gift_measured_by_preparation_can_vary_when_the_preparation_itself_is_given
    {P D : Type}
    (gift preparation : P → D)
    (first second : P)
    (preparedDifferently : preparation first ≠ preparation second)
    (measure : ∀ p, gift p = preparation p) :
    gift first ≠ gift second := fun h => preparedDifferently ((measure first).symm.trans (h.trans (measure second)))

/-- II-II.24.3, ad 2. Aquinas situates material form with matter and the beginning of glory with glory while treating charity as beyond the natural order. -/
theorem a_proportionality_rule_restricted_to_one_order_does_not_apply_to_nature_and_charity_when_the_orders_differ
    {K O : Type}
    (orderOf : K → O)
    (proportionateUnderAnalogy : K → K → Prop)
    (charity nature : K)
    (differentOrders : orderOf charity ≠ orderOf nature)
    (sameOrderRequired : ∀ x y, proportionateUnderAnalogy x y → orderOf x = orderOf y) :
    ¬ proportionateUnderAnalogy charity nature := fun h => differentOrders (sameOrderRequired charity nature h)

/-- II-II.24.3, ad 3. The reply distinguishes the wholeheartedness ascribed to angelic action from a human person’s varying exercise of natural endowment. -/
theorem a_difference_of_human_exertion_can_break_the_angelic_analogy_from_capacity_to_acts
    {P : Type}
    (betterEndowed exertsMore : P → P → Prop)
    (first second : P)
    (endowment : betterEndowed first second)
    (effort : ¬ exertsMore first second) :
    ¬ (∀ x y, betterEndowed x y → exertsMore x y) := fun h => effort (h first second endowment)

/-- II-II.24.4, arg. 1. The objection grants that the least charity already extends to all who should be loved and measures spiritual quantity solely by the number of objects. -/
theorem unchanged_scope_excludes_growth_only_if_every_increase_requires_a_new_object_of_love
    {S O : Type}
    (loves : S → O → Prop)
    (increases : S → S → Prop)
    (earlier later : S)
    (scope : ∀ x, loves later x → loves earlier x)
    (extensionalMeasure : ∀ s t, increases s t → ∃ x, loves s x ∧ ¬ loves t x) :
    ¬ increases later earlier := fun h => let ⟨x, now, before⟩ := extensionalMeasure later earlier h; before (scope x now)

/-- II-II.24.4, arg. 2. The objection treats charity’s highest object and rank among virtues as the highest possible intensity of an individual instance. -/
theorem being_highest_in_every_respect_would_exclude_a_higher_degree_of_charity
    {S : Type}
    (hasHighestObject maximalDegree : S → Prop)
    (risesAbove : S → S → Prop)
    (current : S)
    (object : hasHighestObject current)
    (transfer : ∀ s, hasHighestObject s → maximalDegree s)
    (maximum : ∀ s, maximalDegree s → ∀ t, ¬ risesAbove t s) :
    ∀ t, ¬ risesAbove t current := maximum current (transfer current object)

/-- II-II.24.4, arg. 3. The objection treats increase as a change of essence and assimilates such change to generation or corruption. -/
theorem requiring_every_essential_change_to_replace_the_form_would_rule_out_growth_of_the_same_charity
    {S F : Type}
    (formOf : S → F)
    (essentialGrowth : S → S → Prop)
    (earlier later : S)
    (continuity : formOf earlier = formOf later)
    (replacement : ∀ x y, essentialGrowth x y → formOf x ≠ formOf y) :
    ¬ essentialGrowth earlier later := fun h => replacement earlier later h continuity

/-- II-II.24.4, s. c.. Augustine’s commentary on John describes charity as meriting increase and, when increased, tending toward perfection. -/
theorem augustines_sequence_of_increase_and_perfection_includes_a_stage_after_an_initial_charity
    {S : Type}
    (advancesToward : S → S → Prop)
    (beginning increased completeStage : S)
    (growth : advancesToward beginning increased)
    (perfection : advancesToward increased completeStage) :
    ∃ s, advancesToward beginning s ∧ advancesToward s completeStage := ⟨increased, growth, perfection⟩

/-- II-II.24.4, ad 1. The reply distinguishes how many objects are loved from how intensely they are loved. The comparison preserves every object while changing the ordering by intensity. -/
theorem constant_extension_of_love_can_coexist_with_stronger_intensity
    {S O : Type}
    (loves : S → O → Prop)
    (stronger : S → S → Prop)
    (earlier later : S)
    (sameScope : ∀ x, loves earlier x ↔ loves later x)
    (intensity : stronger later earlier) :
    ¬ (∀ s t, (∀ x, loves s x ↔ loves t x) → ¬ stronger t s) := fun h => h earlier later sameScope intensity

/-- II-II.24.4, ad 2. The reply distinguishes the comparative rank of charity’s object from the intensity of a particular act. -/
theorem a_common_highest_object_need_not_make_every_act_of_charity_maximal_in_intensity
    {S G : Type}
    (objectOf : S → G)
    (stronger : S → S → Prop)
    (earlier later : S)
    (highest : G)
    (sameObject : objectOf earlier = highest ∧ objectOf later = highest)
    (increased : stronger later earlier) :
    ∃ s t, objectOf s = objectOf t ∧ stronger t s := ⟨earlier, later, sameObject.1.trans sameObject.2.symm, increased⟩

/-- II-II.24.4, ad 3. Aquinas identifies greater rootedness and power of fervent operation with charity’s own more intense presence, distinguishing that change from beginning to exist. -/
theorem greater_presence_in_a_subject_can_preserve_the_identity_of_what_is_present
    {S F : Type}
    (formOf : S → F)
    (moreDeeplyPresent : S → S → Prop)
    (earlier later : S)
    (oneForm : formOf earlier = formOf later)
    (rootedMoreDeeply : moreDeeplyPresent later earlier) :
    ¬ (∀ s t, moreDeeplyPresent t s → formOf s ≠ formOf t) := fun h => h earlier later rootedMoreDeeply oneForm

end Aquinas.SubjectGiftAndIntensityDisputed
