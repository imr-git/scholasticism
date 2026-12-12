import Scholasticism.Aquinas.TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed

namespace Aquinas.ConsentToInjusticeAndTheRelativeGravityOfAngerDisputed

/-- II-II.158.3, arg. 1. Job 5 supplies the image of a fool ruined by anger. The objector needs a scope shift from a restricted class to every angry person. A model with an angry person outside the fatal outcome defeats that move. -/
theorem jobs_warning_about_the_spiritual_death_of_the_fool_is_not_a_universal_claim_about_anger
    {P : Type}
    (angry spiritualDeath : P → Prop)
    (fool other : P)
    (job : angry fool ∧ spiritualDeath fool)
    (countercase : angry other ∧ ¬ spiritualDeath other) :
    (∃ p, angry p ∧ spiritualDeath p) ∧ ¬ (∀ p, angry p → spiritualDeath p) := ⟨⟨fool,job⟩,fun h => countercase.2 (h other countercase.1)⟩

/-- II-II.158.3, arg. 2. The objection interprets all three judgments in Matthew 5 as degrees of eternal condemnation. It also takes every angry movement to be one of the cases judged in this sense. The explicit scope assumption supplies the disputed universal conclusion. -/
theorem the_gloss_on_judgment_council_and_gehenna_ranks_the_cases_brought_under_its_judicial_reading
    {A : Type}
    (angry underJudgment eternal mortal : A → Prop)
    (scope : ∀ a, angry a → underJudgment a)
    (gloss : ∀ a, underJudgment a → eternal a)
    (gravity : ∀ a, eternal a → mortal a) :
    ∀ a, angry a → mortal a := fun a h => gravity a (gloss a (scope a h))

/-- II-II.158.3, arg. 3. The objection cites Jerome on anger against one’s brother. The inference to grave disorder is available in the article’s case of deliberately willing grave injustice under the principle of charity. -/
theorem jeromes_argument_applies_where_the_angry_intention_in_fact_opposes_neighbor_love
    {A : Type}
    (willsGraveInjustice contraryToCharity mortal : A → Prop)
    (act : A)
    (consent : willsGraveInjustice act)
    (injury : ∀ a, willsGraveInjustice a → contraryToCharity a)
    (gravity : ∀ a, contraryToCharity a → mortal a) :
    mortal act := Aquinas.AngerAndItsMeasure.unjust_intention_and_excessive_intensity_supply_different_grounds_of_gravity willsGraveInjustice contraryToCharity mortal act consent injury gravity

/-- II-II.158.3, s. c.. The contrary cites a gloss on the Psalm describing anger that does not reach its effect as venial. Aquinas’s response permits lack of deliberation to qualify an act whose object is of a grave kind. The proof captures this case, leaving the further question about deliberate inward consent to the reply. -/
theorem the_psalm_gloss_allows_an_incomplete_movement_short_of_full_mortal_imputation
    {A : Type}
    (graveKind deliberate fullyMortal : A → Prop)
    (initialMovement : A)
    (objectClass : graveKind initialMovement)
    (sudden : ¬ deliberate initialMovement)
    (agency : ∀ a, fullyMortal a → deliberate a) :
    graveKind initialMovement ∧ ¬ fullyMortal initialMovement := Aquinas.MoralVenialMortal.lack_of_deliberation_prevents_full_mortal_imputation graveKind deliberate fullyMortal initialMovement objectClass sudden agency

/-- II-II.158.3, ad 1. Aquinas reads Job as describing what happens to fools who leave an impulse ungoverned and fall into grave wrong. The causal statement is satisfied by a distinct subsequent fault and does not identify the initial state with that fault. -/
theorem jobs_warning_can_concern_a_causal_course_from_unrestrained_anger_to_a_further_grave_fault
    {E : Type}
    (unrestrained grave : E → Prop)
    (leadsTo : E → E → Prop)
    (first later : E)
    (impulse : unrestrained first)
    (development : leadsTo first later)
    (fault : grave later)
    (order : first ≠ later) :
    ∃ a b, unrestrained a ∧ leadsTo a b ∧ grave b ∧ a ≠ b := ⟨first,later,impulse,development,fault,order⟩

/-- II-II.158.3, ad 2. Aquinas reads the verse alongside the earlier prohibition and singles out willing grave injury to a neighbor. Mere occurrence of an impulse and rational consent to it are distinct. A grave imputation in his example uses both the object and the consent. -/
theorem the_reading_of_matthew_adds_rational_consent_to_a_desire_for_serious_injury
    {A : Type}
    (graveObject consents willsGraveInjustice opposed mortal : A → Prop)
    (episode : A)
    (objectOfAct : graveObject episode)
    (choice : consents episode)
    (formation : ∀ a, graveObject a → consents a → willsGraveInjustice a)
    (violation : ∀ a, willsGraveInjustice a → opposed a)
    (gravity : ∀ a, opposed a → mortal a) :
    mortal episode := Aquinas.AngerAndItsMeasure.unjust_intention_and_excessive_intensity_supply_different_grounds_of_gravity willsGraveInjustice opposed mortal episode (formation episode objectOfAct choice) violation gravity

/-- II-II.158.3, ad 3. The reply accepts the criterion in the precise case in which charity is opposed and denies that this occurs in every anger. A case outside mortal fault consistent with regulated anger is enough to show why a conditional cannot be generalized. -/
theorem the_conditional_link_between_anger_opposed_to_charity_and_mortal_fault_leaves_other_anger_open
    {A : Type}
    (anger contrary mortal : A → Prop)
    (zeal fault : A)
    (regulated : anger zeal ∧ ¬ mortal zeal)
    (disorder : contrary fault)
    (criterion : ∀ a, contrary a → mortal a) :
    mortal fault ∧ ¬ (∀ a, anger a → mortal a) := ⟨criterion fault disorder,fun h => regulated.2 (h zeal regulated.1)⟩

/-- II-II.158.4, arg. 1. The objector invokes the ugliness ascribed to the countenance of anger. The inference from visible expression to universal moral ranking requires the two measurements always to agree. Opposite comparisons expose that additional requirement. -/
theorem the_conspicuousness_of_an_angry_expression_does_not_supply_the_unqualified_order_of_faults
    {A : Type}
    (moreVisible moreGrave : A → A → Prop)
    (anger hatred : A)
    (appearance : moreVisible anger hatred)
    (order : ¬ moreGrave anger hatred) :
    ¬ (∀ a b, moreVisible a b → moreGrave a b) := fun h => order (h anger hatred appearance)

/-- II-II.158.4, arg. 2. The objector combines Augustine on harm with Chrysostom on anger’s disturbance of reason. The earlier account validates the conditional inference to impaired judgment. To order all faults by that effect alone would require a further rule. -/
theorem a_passion_may_severely_disturb_free_judgment_without_that_single_effect_furnishing_an_absolute_ranking
    {P : Type}
    (agitated sensoryImpediment freeJudgment : P → Prop)
    (person : P)
    (passion : agitated person)
    (effect : ∀ p, agitated p → sensoryImpediment p)
    (need : ∀ p, freeJudgment p → ¬ sensoryImpediment p) :
    ¬ freeJudgment person := Aquinas.MoralAngerEffects.anger_can_disturb_judgment_indirectly agitated sensoryImpediment freeJudgment person passion effect need

/-- II-II.158.4, arg. 3. The objection ranks a passion through the gravity of a possible outward wrong. The same harm can also follow hatred or envy. Two distinct sources of one harm defeat a uniqueness inference from the effect to the passion. -/
theorem that_one_grave_effect_can_follow_anger_does_not_show_that_it_has_no_other_source
    {P E : Type}
    (canIssueIn : P → E → Prop)
    (anger hatred : P)
    (graveHarm : E)
    (first : canIssueIn anger graveHarm)
    (second : canIssueIn hatred graveHarm)
    (difference : anger ≠ hatred) :
    ¬ (∀ p q e, canIssueIn p e → canIssueIn q e → p = q) := fun h => difference (h anger hatred graveHarm first second)

/-- II-II.158.4, s. c.. The contrary uses Augustine’s contrast between a mote and a beam. The earlier account differentiates wishing a person harm as such from wishing a response under the appearance of justice. That distinction allows a progression from anger to hatred. -/
theorem augustines_warning_about_anger_growing_into_hatred_presupposes_distinct_objects_of_intention
    {A : Type}
    (asEvil asJust unqualified : A → Prop)
    (hatred anger : A)
    (illWill : asEvil hatred)
    (redress : asJust anger)
    (simple : ∀ a, asEvil a → unqualified a)
    (condition : ∀ a, asJust a → ¬ unqualified a) :
    hatred ≠ anger := Aquinas.MoralAnger.hatred_and_anger_differ_in_formal_reason asEvil asJust unqualified hatred anger illWill redress simple condition

/-- II-II.158.4, ad 1. The reply confines the judgment about ugliness to outward gesture. A comparison by visible vehemence can have a different order from a comparison by the object of the will. -/
theorem chrysostoms_description_applies_to_exterior_gestures_as_a_measure_in_its_own_right
    {A : Type}
    (moreVehement graverObject : A → A → Prop)
    (angry hateful : A)
    (gesture : moreVehement angry hateful)
    (willOrder : graverObject hateful angry)
    (asymmetric : ∀ x y, graverObject x y → ¬ graverObject y x) :
    moreVehement angry hateful ∧ ¬ graverObject angry hateful := ⟨gesture,asymmetric hateful angry willOrder⟩

/-- II-II.158.4, ad 2. Aquinas accepts the point about a disorderly and impetuous movement. An instance may include this fault of mode even where its object has the appearance of justice. The earlier distinction gives a counterexample to judging the entire movement by its object alone. -/
theorem the_objection_from_impairment_of_reason_evaluates_the_impetus_and_not_the_desired_end
    {A : Type}
    (justObject undueIntensity wellOrdered : A → Prop)
    (episode : A)
    (objectOfAct : justObject episode)
    (impetus : undueIntensity episode)
    (restraint : ∀ a, wellOrdered a → ¬ undueIntensity a) :
    ¬ (∀ a, justObject a → wellOrdered a) := Aquinas.AngerAndItsMeasure.a_just_object_does_not_by_itself_secure_a_due_mode_of_anger justObject undueIntensity wellOrdered episode objectOfAct impetus restraint

/-- II-II.158.4, ad 3. Aquinas assigns a possible grave harm to hatred, envy or anger, and compares the motives separately. On his order of objects, ill will aims at harm itself, envy at a rival good of glory and anger at apparent justice. The strict ordering is conditional on his comparisons. -/
theorem the_same_serious_harm_is_compatible_with_different_intended_ends_and_a_distinct_ranking_by_object
    {P E : Type}
    (canYield : P → E → Prop)
    (graverByObject : P → P → Prop)
    (hatred envy anger : P)
    (loss : E)
    (common : canYield hatred loss ∧ canYield anger loss)
    (first : graverByObject hatred envy)
    (second : graverByObject envy anger)
    (order : ∀ x y z, graverByObject x y → graverByObject y z → graverByObject x z) :
    canYield hatred loss ∧ canYield anger loss ∧ graverByObject hatred anger := ⟨common.1,common.2,order hatred envy anger first second⟩

end Aquinas.ConsentToInjusticeAndTheRelativeGravityOfAngerDisputed
