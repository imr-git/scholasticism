import Scholasticism.Aquinas.BenedictsTwelveDegreesTheirReversalAndTheDifferentMeasuresOfHumilityDisputed

namespace Aquinas.ThePromiseToZionAndTheSpeakerInThePrideObjectionDisputed

/-- II-II.162.1, arg. 1. The objection argues from God’s promises and divine authorship. The inference establishes innocence of what is actually promised. Its extension to an inordinate aspiration additionally requires identifying that aspiration with the promised good. -/
theorem the_isaian_promise_would_exclude_fault_only_on_a_common_referent_of_the_promised_and_disordered_good
    {G : Type}
    (promised divineWork sinful : G → Prop)
    (zionGood desire : G)
    (isaiah : promised zionGood)
    (fidelity : ∀ g, promised g → divineWork g)
    (divineGood : ∀ g, divineWork g → ¬ sinful g) :
    (¬ sinful zionGood) ∧ (desire = zionGood → ¬ sinful desire) := ⟨divineGood _ (fidelity _ isaiah),fun e => e ▸ divineGood _ (fidelity _ isaiah)⟩

/-- II-II.162.1, arg. 2. The objection draws on the image of God, the saying in Prosper’s collection, and Augustine’s Confessions. A broadly natural object may still be sought beyond the agent’s due measure, as Aquinas argues again from the desire for food. -/
theorem pursuing_a_likeness_to_god_under_some_description_does_not_make_each_mode_of_seeking_excellence_proportionate
    {A : Type}
    (seeksLikeness exceedsDue proportional ordered : A → Prop)
    (desire : A)
    (objectOfAspiration : seeksLikeness desire)
    (excess : exceedsDue desire)
    (defect : ∀ a, exceedsDue a → ¬ proportional a)
    (measure : ∀ a, ordered a → proportional a) :
    ∃ a, seeksLikeness a ∧ ¬ ordered a := ⟨desire,objectOfAspiration,Aquinas.PrideAndItsCausality.aspiration_above_ones_due_measure_conflicts_with_right_reason exceedsDue proportional ordered desire excess defect measure⟩

/-- II-II.162.1, arg. 3. The objector expects an opposed vice from Aristotle and reports that none is found. Failure to find one only warrants its absence under a completeness premise about the search. -/
theorem the_argument_from_an_absent_opposite_requires_a_complete_search_for_the_relevant_kind_of_deficiency
    {V : Type}
    (opposes found : V → Prop)
    (negative : ∀ v, ¬ found v)
    (complete : ∀ v, opposes v → found v) :
    ¬ (∃ v, opposes v) := fun ⟨v,h⟩ => negative v (complete v h)

/-- II-II.162.1, s. c.. Tobit tells his son to keep pride from ruling thought or speech in the Latin cited. Applying its prohibition to two distinct fields does not forbid possessing the abundance promised to Zion. -/
theorem tobits_instruction_about_pride_extends_to_both_inward_thought_and_outward_speech
    {F : Type}
    (forbiddenToDominate : F → Prop)
    (thought speech : F)
    (inward : forbiddenToDominate thought)
    (outward : forbiddenToDominate speech)
    (distinction : thought ≠ speech) :
    ∃ a b, forbiddenToDominate a ∧ forbiddenToDominate b ∧ a ≠ b := ⟨thought,speech,inward,outward,distinction⟩

/-- II-II.162.1, ad 1. Aquinas distinguishes positive preeminence, and alternatively an abundance of goods which can occasion pride, from a desire that exceeds reason. Giving such goods can be represented without giving the disordered desire itself. -/
theorem the_excess_of_goods_promised_to_zion_does_not_entail_an_excess_in_the_recipients_will
    {G A : Type}
    (gives : G → Prop)
    (canOccasion : G → A → Prop)
    (wills : A → Prop)
    (riches : G)
    (pride : A)
    (promise : gives riches)
    (occasion : canOccasion riches pride)
    (freedom : ¬ wills pride) :
    ¬ (∀ g a, gives g → canOccasion g a → wills a) := fun h => freedom (h riches pride promise occasion)

/-- II-II.162.1, ad 2. The appetite for food supplies Aquinas’s analogy. Desire for nourishment can exceed its proper amount, which blocks the inference from a naturally good object to the right order of every appetite for it. -/
theorem natural_hunger_illustrates_how_a_good_object_and_an_excessive_desire_can_coincide
    {A : Type}
    (naturalObject exceeds proportional reasonable : A → Prop)
    (appetite : A)
    (food : naturalObject appetite)
    (excess : exceeds appetite)
    (defect : ∀ a, exceeds a → ¬ proportional a)
    (order : ∀ a, reasonable a → proportional a) :
    ¬ (∀ a, naturalObject a → reasonable a) := fun h => Aquinas.PrideAndItsCausality.aspiration_above_ones_due_measure_conflicts_with_right_reason exceeds proportional reasonable appetite excess defect order (h appetite food)

theorem aspiration_at_the_due_level_avoids_both_excess_in_pride_and_the_deficiency_related_to_smallness_of_soul (aspiration due : Nat) (rightMeasure : aspiration = due) :
    ¬ aspiration < due ∧ ¬ due < aspiration :=
  Aquinas.InvoluntaryHumiliationTheChosenGoodAndTheHopeOfAssistanceDisputed.a_single_rational_measure_can_check_both_overreaching_and_refusal_of_a_due_good aspiration due rightMeasure

/-- II-II.162.2, arg. 1. The objection joins a dictum quoted by Augustine to one attributed to Prosper. If every fault is labeled proud and that label always implies inward contempt, the universal conclusion follows. Augustine disputes the universal premise in his own voice. -/
theorem extending_pride_to_every_fault_depends_on_taking_the_universal_claim_as_an_endorsed_premise
    {A : Type}
    (fault labeledProud inwardContempt : A → Prop)
    (reported : ∀ a, fault a → labeledProud a)
    (univocal : ∀ a, labeledProud a → inwardContempt a) :
    ∀ a, fault a → inwardContempt a := fun a h => univocal a (reported a h)

/-- II-II.162.2, arg. 2. The gloss and the definition of sin supply transgression in every fault. The conclusion extends to every inward attitude only when the equation of outward transgression and chosen contempt is supplied. -/
theorem the_gloss_on_job_yields_universal_pride_if_transgression_is_always_contempt_inwardly_willed
    {A : Type}
    (fault breaches proud : A → Prop)
    (lapse : A)
    (decision : fault lapse)
    (law : ∀ a, fault a → breaches a) :
    breaches lapse ∧ ((∀ a, breaches a → proud a) → proud lapse) := ⟨law lapse decision,fun h => h lapse (law lapse decision)⟩

/-- II-II.162.2, arg. 3. Gregory’s image of a disease and Isidore’s description of ruin concern breadth of damage. Direct opposition and damage by misuse have different extensions when even a virtue directed toward a different good can furnish an occasion for pride. -/
theorem a_fault_can_endanger_every_virtue_in_some_case_without_being_its_direct_contrary_in_every_case
    {V : Type}
    (canBeMisused directContrary : V → Prop)
    (other : V)
    (reach : canBeMisused other)
    (special : ¬ directContrary other) :
    ¬ (∀ v, canBeMisused v → directContrary v) := fun h => special (h other reach)

/-- II-II.162.2, arg. 4. Gregory’s examples range from possessions and eloquence to spiritual virtues. Two different materials can be sought under the same description, one’s own excellence, so material diversity alone does not imply a different formal object. -/
theorem a_broad_range_of_materials_does_not_preclude_one_formal_ground_for_pride
    {M F : Type}
    (ground : M → F)
    (gold eloquence : M)
    (excellence : F)
    (different : gold ≠ eloquence)
    (wealth : ground gold = excellence)
    (speech : ground eloquence = excellence) :
    ∃ m n, m ≠ n ∧ ground m = ground n := ⟨gold,eloquence,different,wealth.trans speech.symm⟩

/-- II-II.162.2, s. c.. The contrary takes Augustine’s distinction of pride from other faults seriously. An acknowledged fault from weakness that lacks pride defeats the inclusion required if pride were the genus of all faults. -/
theorem augustines_example_of_a_wrong_act_without_pride_excludes_pride_as_the_genus_of_all_wrong_acts
    {A : Type}
    (fault proud weakness : A → Prop)
    (lapse : A)
    (actualFault : fault lapse)
    (cause : weakness lapse)
    (otherMotive : ∀ a, weakness a → ¬ proud a) :
    ¬ (∀ a, fault a → proud a) := fun h => otherMotive lapse cause (h lapse actualFault)

/-- II-II.162.2, ad 1. Aquinas observes that Augustine introduces another speaker’s claim and subsequently contests it. A writer can transmit a universal claim and expressly give an exception. The exception also distinguishes external transgression from inward contempt. -/
theorem quoting_an_adversarys_universal_claim_can_be_distinguished_from_asserting_it_in_ones_own_voice
    {P A : Type}
    (reports : P → Prop)
    (content : P → A → Prop)
    (fault : A → Prop)
    (dictum : P)
    (lapse : A)
    (text : reports dictum)
    (exampleGiven : fault lapse)
    (exceptionGiven : ¬ content dictum lapse) :
    reports dictum ∧ ¬ (∀ a, fault a → content dictum a) := ⟨text,fun h => exceptionGiven (h lapse exampleGiven)⟩

/-- II-II.162.2, ad 2. Aquinas’s historical example turns on acting in ignorance of a family relationship. An effect with a true description does not establish that the agent intended it under that description. The same distinction applies to an outward breach and inward contempt. -/
theorem an_external_description_of_a_transgression_can_outstrip_what_the_person_intended_under_that_description
    {A D : Type}
    (effects intends : A → D → Prop)
    (deed : A)
    (description : D)
    (effect : effects deed description)
    (ignorance : ¬ intends deed description) :
    ¬ (∀ a d, effects a d → intends a d) := fun h => ignorance (h deed description effect)

/-- II-II.162.2, ad 3. Aquinas reserves direct opposition to humility and allows pride to corrupt the exercise of other virtues through misuse. Choosing a virtue distinct from humility discriminates the two relations. -/
theorem indirect_corruption_by_using_a_virtue_as_an_occasion_does_not_make_pride_its_proper_contrary
    {V : Type}
    (misused directlyOpposed : V → Prop)
    (humility other : V)
    (difference : other ≠ humility)
    (occasion : misused other)
    (directScope : ∀ v, directlyOpposed v → v = humility) :
    ∃ v, misused v ∧ ¬ directlyOpposed v := ⟨other,occasion,fun h => difference (directScope other h)⟩

/-- II-II.162.2, ad 4. Aquinas distinguishes a special formal object from the many things in which a person can seek it. The earlier argument from gold and eloquence gives two distinct occasions with a shared formal ground. -/
theorem two_materially_different_goods_can_both_be_pursued_as_signs_of_personal_superiority
    {M F : Type}
    (ground : M → F)
    (wealth skill : M)
    (distinctionOfSelf : F)
    (different : wealth ≠ skill)
    (first : ground wealth = distinctionOfSelf)
    (second : ground skill = distinctionOfSelf) :
    ∃ m n, m ≠ n ∧ ground m = ground n := a_broad_range_of_materials_does_not_preclude_one_formal_ground_for_pride ground wealth skill distinctionOfSelf different first second

end Aquinas.ThePromiseToZionAndTheSpeakerInThePrideObjectionDisputed
