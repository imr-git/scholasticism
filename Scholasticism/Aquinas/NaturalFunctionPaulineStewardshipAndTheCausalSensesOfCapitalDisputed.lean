import Scholasticism.Aquinas.TheScopesOfANameAndTheDifferenceBetweenSensibleIntensityAndFaultDisputed

namespace Aquinas.NaturalFunctionPaulineStewardshipAndTheCausalSensesOfCapitalDisputed

/-- II-II.153.3, arg. 1. The objector reasons by analogy from other bodily residues. The category applied by Aristotle’s historical physiology does not establish identity of purpose for every member of that category. -/
theorem aristotles_designation_of_a_residue_of_nutrition_does_not_decide_whether_it_serves_another_function
    {G : Type}
    (residue servesGeneration : G → Prop)
    (first other : G)
    (shared : residue first ∧ residue other)
    (different : servesGeneration first ∧ ¬ servesGeneration other) :
    ¬ (∀ a b, residue a → residue b → (servesGeneration a ↔ servesGeneration b)) := fun h => different.2 ((h first other shared.1 shared.2).1 different.1)

/-- II-II.153.3, arg. 2. The objection assumes unrestricted permission for what a person calls their own, while itself making exceptions for wrongs against others. A case subject to a duty shows the premise needs qualification. -/
theorem a_claim_of_bodily_ownership_does_not_alone_settle_every_question_of_obligation
    {A : Type}
    (usesOwn owesDuty unrestricted : A → Prop)
    (action : A)
    (own : usesOwn action)
    (duty : owesDuty action)
    (accountability : ∀ a, owesDuty a → ¬ unrestricted a) :
    ¬ (∀ a, usesOwn a → unrestricted a) := fun h => accountability action duty (h action own)

/-- II-II.153.3, arg. 3. The objection appeals to the apparent lack of an opposed vice. One rare case shows why a universal denial does not follow from ordinary observation. -/
theorem the_absence_of_a_widely_observed_contrary_does_not_establish_the_absence_of_every_contrary
    {A : Type}
    (common contrary : A → Prop)
    (rareCase : A)
    (ordinary : ∀ a, common a → ¬ contrary a)
    (rareWitness : contrary rareCase) :
    ¬ common rareCase ∧ ¬ (∀ a, ¬ contrary a) := ⟨fun h => ordinary rareCase h rareWitness,fun h => h rareCase rareWitness⟩

/-- II-II.153.3, s. c. 1. The first contrary reads Ephesians 5 as warning against drunkenness because of its relation to excess. Its conclusion about the associated end needs the interpretive premise that the prohibited means is being rejected for that end. -/
theorem the_ephesians_prohibition_supports_the_further_judgment_only_under_a_rule_about_what_the_prohibition_aims_to_prevent
    {A : Type}
    (prohibited : A → Prop)
    (prohibitedFor : A → A → Prop)
    (drunkenness disorder : A)
    (text : prohibited drunkenness)
    (reading : prohibitedFor drunkenness disorder)
    (reason : ∀ a b, prohibited a → prohibitedFor a b → prohibited b) :
    prohibited disorder := reason drunkenness disorder text reading

/-- II-II.153.3, s. c. 2. The second contrary appeals directly to inclusion in Paul’s works of the flesh. The inference uses the normative reading of that list as naming disordered practices. -/
theorem pauls_list_in_galatians_five_supplies_a_distinct_scriptural_ground_for_the_judgment
    {A : Type}
    (listed disordered : A → Prop)
    (conduct : A)
    (galatians : listed conduct)
    (interpretation : ∀ a, listed a → disordered a) :
    disordered conduct := interpretation conduct galatians

/-- II-II.153.3, ad 1. Aquinas interprets Aristotle’s premise functionally, distinguishing nutritional remainder from what he takes to be entirely superfluous. Participation in one function defeats the inference that every such remainder has no further function. -/
theorem what_aquinas_calls_a_residue_of_one_process_may_still_have_a_role_in_another
    {G F : Type}
    (residue : G → Prop)
    (serves : G → F → Prop)
    (item : G)
    (generation : F)
    (nutrition : residue item)
    (further : serves item generation) :
    ¬ (∀ g, residue g → ∀ f, ¬ serves g f) := fun h => h item nutrition generation further

/-- II-II.153.3, ad 2. Aquinas reads 1 Corinthians 6 as grounding obligations to God about the use of one’s own body. The consequence depends on accepting that reading and on identifying a use contrary to the obligation. It grants no human being possession of another’s body. -/
theorem pauls_language_of_being_bought_at_a_price_introduces_a_theological_premise_of_stewardship
    {A : Type}
    (bodilyUse contraryToDueOrder violatesDuty : A → Prop)
    (act : A)
    (matter : bodilyUse act)
    (disorder : contraryToDueOrder act)
    (paulinePremise : ∀ a, bodilyUse a → contraryToDueOrder a → violatesDuty a) :
    violatesDuty act := paulinePremise act matter disorder

/-- II-II.153.3, ad 3. Aquinas points to a contrary under the heading of insensibility and gives an example framed by his medieval account of marital duties. The selected result establishes that rarity is distinct from nonexistence. It supplies no entitlement to an act without another person’s consent. -/
theorem the_relative_rarity_of_insensibility_is_compatible_with_its_being_a_contrary_in_the_authors_classification
    {A : Type}
    (commonlySeen contrary : A → Prop)
    (caseAtIssue : A)
    (exampleCase : contrary caseAtIssue)
    (infrequent : ¬ commonlySeen caseAtIssue) :
    (∃ a, contrary a) ∧ ¬ (∀ a, contrary a → commonlySeen a) := ⟨⟨caseAtIssue,exampleCase⟩,fun h => infrequent (h caseAtIssue exampleCase)⟩

/-- II-II.153.4, arg. 1. The objector equates impurity with lust through the gloss on Ephesians and invokes Gregory on gluttony. Even if the former supplies an antecedent it does not follow that what arises from it can never be an antecedent in turn. -/
theorem a_fault_can_have_an_origin_in_another_vice_without_losing_its_ability_to_supply_a_further_motive
    {V : Type}
    (motivates : V → V → Prop)
    (first intermediate later : V)
    (received : motivates first intermediate)
    (supplied : motivates intermediate later) :
    ∃ v, (∃ p, motivates p v) ∧ (∃ q, motivates v q) := Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed.the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one motivates first intermediate later received supplied

/-- II-II.153.4, arg. 2. The objection infers noncapital status from Isidore’s claim about pride. The earlier analysis of vainglory identifies the extra universal premise needed for precisely this inference. -/
theorem isidores_origin_in_pride_would_exclude_a_capital_vice_only_if_no_capital_vice_had_an_origin
    {V : Type}
    (arisesFrom : V → V → Prop)
    (capital : V → Prop)
    (lust pride : V)
    (isidore : arisesFrom lust pride)
    (additional : ∀ v w, capital v → ¬ arisesFrom v w) :
    ¬ capital lust := Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed.an_origin_in_pride_excludes_capital_status_only_if_capital_causes_must_themselves_have_no_origin arisesFrom capital lust pride isidore additional

/-- II-II.153.4, arg. 3. The objector cites Ephesians on despair preceding an act. Removing a source of restraint and specifying the end sought are distinct roles. A case in which one is present without the other blocks the inference. -/
theorem a_noncapital_vice_may_remove_a_restraint_without_becoming_the_end_for_which_the_later_choice_is_made
    {V : Type}
    (removesRestraint suppliesEnd : V → V → Prop)
    (despair later : V)
    (prior : removesRestraint despair later)
    (otherMotive : ¬ suppliesEnd despair later) :
    ¬ (∀ x y, removesRestraint x y → suppliesEnd x y) := fun h => otherMotive (h despair later prior)

/-- II-II.153.4, s. c.. Gregory lists the vice among the capital vices. Given that classification and a deed chosen for its end, the earlier general account of a capital vice explains its direction of that deed. -/
theorem gregorys_capital_classification_takes_effect_through_the_end_for_which_the_associated_act_is_chosen
    {V A : Type}
    (forEndOf guidedBy : A → V → Prop)
    (capital : V → Prop)
    (vice : V)
    (act : A)
    (gregory : capital vice)
    (motive : forEndOf act vice)
    (finalDirection : ∀ a v, capital v → forEndOf a v → guidedBy a v) :
    guidedBy act vice := Aquinas.MoralCapitalVices.a_capital_vice_directs_other_faults_by_the_end forEndOf guidedBy capital vice act gregory motive finalDirection

/-- II-II.153.4, ad 1. Aquinas offers alternative readings of impurity. If it refers to bodily uncleanness, the text concerns a different matter. If it refers to lust, gluttony is described as supplying a material occasion, while capital vice explains other acts through their end. -/
theorem a_material_occasion_from_gluttony_and_an_end_sought_in_a_further_fault_are_distinct_causal_relations
    {V : Type}
    (occasion finalMotive : V → V → Prop)
    (gluttony lust further : V)
    (material : occasion gluttony lust)
    (finalCause : finalMotive lust further) :
    ∃ v, (∃ x, occasion x v) ∧ (∃ y, finalMotive v y) := ⟨lust,⟨gluttony,material⟩,⟨further,finalCause⟩⟩

/-- II-II.153.4, ad 2. Aquinas expressly appeals to the earlier discussion of vainglory. Pride can supply a motive for a vice whose end subsequently supplies a motive for another wrongdoing. The middle term has both relations. -/
theorem aquinas_applies_his_account_of_prides_general_role_to_a_further_capital_vice
    {V : Type}
    (motivates : V → V → Prop)
    (pride lust further : V)
    (fromPride : motivates pride lust)
    (motivatesFurther : motivates lust further) :
    ∃ v, (∃ p, motivates p v) ∧ (∃ q, motivates v q) := Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed.the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one motivates pride lust further fromPride motivatesFurther

/-- II-II.153.4, ad 3. Aquinas treats despair as removing an impediment. The earlier argument on hope applies to a person whose persistence depends on that hope. It does not infer an inevitable later act when the motive is absent. -/
theorem where_a_persons_restraint_relies_on_hope_despair_can_remove_that_motive_to_refrain
    {P : Type}
    (persists reliesOnHope despairs : P → Prop)
    (person : P)
    (loss : despairs person)
    (removes : ∀ p, despairs p → ¬ reliesOnHope p)
    (dependence : persists person → reliesOnHope person) :
    ¬ persists person := Aquinas.HopeDespair.despair_can_remove_a_motive_to_persist_in_good_work persists reliesOnHope despairs person loss removes dependence

end Aquinas.NaturalFunctionPaulineStewardshipAndTheCausalSensesOfCapitalDisputed
