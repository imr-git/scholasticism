import Scholasticism.Aquinas.LegalJusticeAndTheGoodOfTheCommunityDisputed

namespace Aquinas.ImmediateClaimsAndTheReachOfJusticeDisputed

/-- II-II.58.7, arg. 1. The objection assumes the sufficiency of the general virtue for the entirety of the relevant work and appeals to the absence of superfluity in nature and virtue. -/
theorem if_general_justice_met_every_interpersonal_need_immediately_a_second_habit_for_that_whole_task_would_be_redundant
    {A : Type}
    (interpersonal servedImmediately : A → Prop)
    (sufficiency : ∀ a, interpersonal a → servedImmediately a) :
    ¬ (∃ a, interpersonal a ∧ ¬ servedImmediately a) := fun ⟨a,ha,hn⟩ => hn (sufficiency a ha)

/-- II-II.58.7, arg. 2. The objection presumes both cases have one formal account and invokes the insufficiency of number to differentiate a virtue. -/
theorem distinguishing_one_person_from_a_community_by_number_alone_would_fail_to_supply_a_new_formal_object
    {V O : Type}
    (formalObject : V → O)
    (particularJustice legalJustice : V)
    (numericOnly : formalObject particularJustice = formalObject legalJustice)
    (proposedCriterion : ∀ x y, formalObject x = formalObject y → x = y) :
    particularJustice = legalJustice := proposedCriterion particularJustice legalJustice numericOnly

/-- II-II.58.7, arg. 3. The objection interpolates the household between individual and city and tests unrestricted application of a rule about scale. -/
theorem if_each_social_scale_required_its_own_unqualified_justice_the_household_would_also_require_one
    {S : Type}
    (scale needsDistinctJustice : S → Prop)
    (household : S)
    (intermediate : scale household)
    (uniformRule : ∀ s, scale s → needsDistinctJustice s) :
    needsDistinctJustice household := uniformRule household intermediate

/-- II-II.58.7, s. c.. The contrary cites the commentary attributed in the text to Chrysostom on Matthew 5. Two readings are introduced, the second by opposition to avarice. -/
theorem the_commentary_on_the_beatitude_distinguishes_a_particular_justice_contrary_to_avarice_from_universal_virtue
    {R : Type}
    (possibleReading opposesAvarice : R → Prop)
    (universalReading particularReading : R)
    (gloss : possibleReading universalReading ∧ possibleReading particularReading)
    (particularSense : opposesAvarice particularReading)
    (distinction : universalReading ≠ particularReading) :
    ∃ r, possibleReading r ∧ opposesAvarice r ∧ r ≠ universalReading := ⟨particularReading, gloss.2, particularSense, Ne.symm distinction⟩

inductive TermOfDirection where
  | legalAct | commonGood | personGood
  deriving DecidableEq

def immediateDirection : TermOfDirection → TermOfDirection → Prop
  | .legalAct, .commonGood => True
  | .commonGood, .personGood => True
  | _, _ => False

/-- II-II.58.7, ad 1. A two-step route can reach the personal good with no immediate edge from the legal act. -/
theorem an_ordering_to_the_community_can_reach_a_person_through_an_intermediate_end :
    (∃ middle, immediateDirection .legalAct middle ∧ immediateDirection middle .personGood) ∧
    ¬ immediateDirection .legalAct .personGood :=
  ⟨⟨.commonGood, True.intro, True.intro⟩, id⟩

/-- II-II.58.7, ad 2. The individual and common goods differ in formal account. The preceding article-level counterexample makes the individual claim vary while the common aim stays fixed. -/
theorem one_common_aim_leaves_undetermined_which_person_holds_an_individual_claim
    {A P G : Type}
    (dueTo : A → P)
    (commonAim : A → G)
    (first second : A)
    (sharedGood : commonAim first = commonAim second)
    (individualClaims : dueTo first ≠ dueTo second) :
    ¬ (∀ a b, commonAim a = commonAim b → dueTo a = dueTo b) := Aquinas.JusticeAsVirtue.the_good_of_one_other_person_has_a_distinct_relation_to_action dueTo commonAim first second sharedGood individualClaims

/-- II-II.58.7, ad 3. Aquinas invokes Aristotle’s household divisions to qualify the sense of domestic justice. The selected inference concerns the difference of orders and presupposes no entitlement grounded in slavery. -/
theorem a_domestic_relation_and_civic_standing_can_be_distinguished_by_the_formal_order_considered
    {R O : Type}
    (orderOf : R → O)
    (domestic civic : R)
    (ordersDiffer : orderOf domestic ≠ orderOf civic) :
    domestic ≠ civic := fun h => ordersDiffer (congrArg orderOf h)

/-- II-II.58.8, arg. 1. The objection invokes the gloss on Genesis 2. Its inference treats extension to all parts of the soul as equal inherence in them. -/
theorem reading_the_euphrates_gloss_as_assigning_justice_to_every_faculty_would_challenge_a_unique_faculty_as_its_subject
    {P : Type}
    (containsJustice : P → Prop)
    (first second : P)
    (universalReading : ∀ p, containsJustice p)
    (distinctParts : first ≠ second) :
    ¬ (∀ x y, containsJustice x → containsJustice y → x = y) := fun h => distinctParts (h first second (universalReading first) (universalReading second))

/-- II-II.58.8, arg. 2. The objection reads diffusion among the virtues as precluding special matter in the cardinal virtue of justice. -/
theorem augustines_language_about_justice_spreading_through_all_virtues_excludes_special_matter_only_under_a_further_inference
    {V : Type}
    (diffusesThroughAll hasSpecialMatter : V → Prop)
    (justice : V)
    (augustine : diffusesThroughAll justice)
    (proposedIncompatibility : ∀ v, diffusesThroughAll v → ¬ hasSpecialMatter v) :
    ¬ hasSpecialMatter justice := proposedIncompatibility justice augustine

/-- II-II.58.8, arg. 3. The objection moves from possible reference to another to the proposed absence of special matter in particular justice. -/
theorem ordering_every_matter_of_life_to_others_would_give_particular_justice_universal_scope_if_all_such_ordering_were_immediate
    {A : Type}
    (matterOfLife referableToOthers particularJustice : A → Prop)
    (extension : ∀ a, matterOfLife a → referableToOthers a)
    (proposedScope : ∀ a, referableToOthers a → particularJustice a) :
    ∀ a, matterOfLife a → particularJustice a := fun a h => proposedScope a (extension a h)

/-- II-II.58.8, s. c.. The contrary invokes Aristotle on the exchanges of common life and applies the prior account of external operations. -/
theorem goods_transferred_in_shared_life_supply_the_interpersonal_matter_mentioned_in_the_ethics
    {A P : Type}
    (transfersTo ordersToOther : A → P → Prop)
    (transaction : A)
    (recipient : P)
    (transfer : transfersTo transaction recipient)
    (relation : ∀ a p, transfersTo a p → ordersToOther a p) :
    ∃ a, transfersTo a recipient ∧ ordersToOther a recipient := Aquinas.JusticeAsVirtue.external_operations_can_order_one_person_immediately_to_another transfersTo ordersToOther transaction recipient transfer relation

/-- II-II.58.8, ad 1. Aquinas distinguishes the subject of the habit from powers moved by the will’s command, explaining the gloss on the Euphrates. -/
theorem justice_in_the_will_can_direct_other_powers_without_inhering_in_each_power
    {P : Type}
    (subjectOfHabit directedByWill : P → Prop)
    (will sense : P)
    (seat : subjectOfHabit will)
    (command : directedByWill sense)
    (inherence : ∀ p, subjectOfHabit p → p = will)
    (powers : sense ≠ will) :
    subjectOfHabit will ∧ directedByWill sense ∧ ¬ subjectOfHabit sense := ⟨seat, command, fun h => powers (inherence sense h)⟩

/-- II-II.58.8, ad 2. Aquinas invokes the earlier two senses of cardinal virtue. The theorem on general firmness and distinct proper objects supplies an instance of the distinction used to interpret Augustine. -/
theorem a_general_condition_can_be_shared_by_cardinal_virtues_whose_special_matters_differ
    {H O : Type}
    (firm : H → Prop)
    (matter : H → O)
    (courage temperance : H)
    (first : firm courage)
    (second : firm temperance)
    (formalObjects : matter courage ≠ matter temperance) :
    firm courage ∧ firm temperance ∧ courage ≠ temperance := Aquinas.MoralCardinalVirtues.special_matter_distinguishes_cardinal_habits firm matter courage temperance first second formalObjects

/-- II-II.58.8, ad 3. Aquinas distinguishes the interior passion from its outward effects which can be directly ordered to another. -/
theorem an_interior_passion_can_have_an_interpersonal_effect_without_itself_constituting_an_external_operation
    {A : Type}
    (immediatelyInterpersonal : A → Prop)
    (causes : A → A → Prop)
    (passion operation : A)
    (causation : causes passion operation)
    (externalEffect : immediatelyInterpersonal operation)
    (interiority : ¬ immediatelyInterpersonal passion) :
    causes passion operation ∧ passion ≠ operation := ⟨causation, fun h => interiority (h ▸ externalEffect)⟩

end Aquinas.ImmediateClaimsAndTheReachOfJusticeDisputed
