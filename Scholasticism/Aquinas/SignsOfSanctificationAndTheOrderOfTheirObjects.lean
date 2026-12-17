import Scholasticism.Lombard.EucharisticSignsAndParticipationArguments
import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Aquinas.TertiaSacramentalSigns
import Scholasticism.Aquinas.TheScopeTimesAndRecipientsOfJudgment

namespace Aquinas.SignsOfSanctificationAndTheOrderOfTheirObjects

/-- III.60.1, arg. 1. The objection moves from medicine named for healing to sacrament named for sanctifying. It presupposes that the grammatical parallel preserves efficient causality. -/
theorem an_analogy_between_naming_medicine_and_naming_a_sacrament_would_yield_causality_only_if_the_names_had_the_same_relation_to_their_end
    {N : Type}
    (medicine rite : N)
    (efficient : N → Prop)
    (healing : efficient medicine)
    (analogy : efficient medicine → efficient rite) :
    efficient rite := analogy healing

/-- III.60.1, ad 1. Medicine is named for a principal agent. Holiness supplies formal or final denomination. A thing named by its relation to that end as a sign suffices to block the inference to efficiency for every use of the word. -/
theorem a_name_taken_from_holiness_as_end_does_not_require_each_thing_named_to_be_an_efficient_cause
    {E : Type}
    (sign : E)
    (orderedToHoly producesHoly : E → Prop)
    (relation : orderedToHoly sign)
    (signAlone : ¬ producesHoly sign) :
    ¬ (∀ x, orderedToHoly x → producesHoly x) := fun all => signAlone (all _ relation)

/-- III.60.1, arg. 2. Tobit and Ephesians use the word of a secret. Augustine’s sign leads from an offered appearance to something else. If the hidden object itself lacks such an appearance then it is not a sensible sign in that use. -/
theorem a_hidden_reality_itself_would_fail_the_sensible_sign_criterion_if_it_were_presented_as_the_sign
    {E : Type}
    (secret : E)
    (offersAppearance sensibleSign : E → Prop)
    (hidden : ¬ offersAppearance secret)
    (augustine : ∀ e, sensibleSign e → offersAppearance e) :
    ¬ sensibleSign secret := fun h => hidden (augustine _ h)

/-- III.60.1, ad 2. Aquinas distinguishes a divine or royal secret protected from disclosure and a rite signifying a holy reality. Lombard IV.1 c.2 had already separated the thing signified from the signifying use of the same word. Its relation can terminate in something that is not in turn being used as a sign. -/
theorem the_holy_secret_and_the_sign_directing_us_to_it_need_not_be_signs_in_the_same_sense
    {E : Type}
    (rite secret : E)
    (signifies : E → E → Prop)
    (sacred : E → Prop)
    (sign : signifies rite secret)
    (holy : sacred secret)
    (terminus : ¬ (∃ x, signifies secret x)) :
    (∃ x, signifies rite x ∧ sacred x) ∧ rite ≠ secret := by
  have prior := Lombard.a_sacramental_sign_can_name_a_sacred_reality_without_making_every_sacred_reality_a_sign_in_that_use rite secret signifies sacred sign holy terminus
  exact ⟨prior.1,prior.2.2⟩

/-- III.60.1, arg. 3. The cited canon uses sacrament of an oath. The objector takes that use as another instance of the same sense defined here and treats the oath as lacking the corresponding signification. -/
theorem the_canonical_use_of_sacrament_for_an_oath_would_exclude_a_sign_definition_if_every_use_were_univocal
    {E : Type}
    (oath : E)
    (named sacramentalSign : E → Prop)
    (canon : named oath)
    (differentUse : ¬ sacramentalSign oath) :
    ¬ (∀ e, named e → sacramentalSign e) := fun all => differentUse (all _ canon)

/-- III.60.1, ad 3. Aquinas offers an analogical account. The oath invokes a sacred witness and the rite signifies a sacred object. Relations to a common term explain related naming without identifying the acts in their respective formal roles. -/
theorem an_oath_can_invoke_the_same_sacred_referent_that_a_rite_signifies_under_a_different_relation
    {E : Type}
    (oath rite holy : E)
    (invokes signifies : E → E → Prop)
    (testimony : invokes oath holy)
    (ritual : signifies rite holy)
    (differentActs : oath ≠ rite) :
    ∃ h, invokes oath h ∧ signifies rite h ∧ oath ≠ rite := ⟨holy,testimony,ritual,differentActs⟩

/-- III.60.1, s. c.. Augustine, City of God X.5, interprets the visible sacrifice as a sacred sign of invisible sacrifice. The instance shows that the signifying use of sacrament already belongs to this authority. -/
theorem augustines_visible_sacrifice_is_an_instance_of_a_sacred_sign_of_the_invisible_sacrifice
    {E : Type}
    (outward inward : E)
    (visible invisible : E → Prop)
    (signifies : E → E → Prop)
    (offering : visible outward)
    (interior : invisible inward)
    (augustine : signifies outward inward) :
    ∃ s t, visible s ∧ invisible t ∧ signifies s t := ⟨outward,inward,offering,interior,augustine⟩

/-- III.60.2, arg. 1. The objection reads Romans 1 as giving created things a sign relation to invisible divine goodness and wisdom. A sensible creature that is no sacrament then refutes the extension of the technical name to every such sign. -/
theorem the_sensible_creature_signifying_divine_wisdom_provides_a_counterexample_to_the_unrestricted_definition
    {E : Type}
    (creature : E)
    (signifiesHoly sacrament : E → Prop)
    (romans : signifiesHoly creature)
    (distinction : ¬ sacrament creature) :
    ¬ (∀ e, signifiesHoly e → sacrament e) := fun all => distinction (all _ romans)

/-- III.60.2, ad 1. Aquinas accepts that creatures indicate divine goodness. His distinction is in the formal aspect under which the object is signified. A sign of the sacred as such need not signify it in relation to human sanctification. -/
theorem signifying_what_is_sacred_in_itself_and_signifying_it_as_sanctifying_us_have_different_extensions
    {E : Type}
    (creature : E)
    (signifiesHoly signifiesAsSanctifying : E → Prop)
    (romans : signifiesHoly creature)
    (respect : ¬ signifiesAsSanctifying creature) :
    (∃ e, signifiesHoly e ∧ ¬ signifiesAsSanctifying e) ∧ ¬ (∀ e, signifiesHoly e → signifiesAsSanctifying e) := ⟨⟨creature,romans,respect⟩,fun all => respect (all _ romans)⟩

/-- III.60.2, arg. 2. Paul’s figure and shadow language can extend to numerous events that are not all counted among the sacraments of the Old Law. That is a further counterexample to the unrestricted definition. -/
theorem the_typology_of_the_older_law_does_not_make_every_prefiguring_deed_a_sacrament
    {E : Type}
    (deed : E)
    (prefigures sacrament : E → Prop)
    (paul : prefigures deed)
    (limitation : ¬ sacrament deed) :
    ¬ (∀ e, prefigures e → sacrament e) := fun all => limitation (all _ paul)

/-- III.60.2, ad 2. Aquinas distinguishes signs of Christ’s holiness in itself from signs of the sanctifying Passion. The slain paschal lamb is his positive example of the latter. Applying the formal-object rule produces an object both holy and sanctifying. -/
theorem the_paschal_lamb_qualifies_under_the_aspect_of_the_offering_through_which_humans_are_sanctified
    {R E : Type}
    (lamb : R)
    (passion : E)
    (signifies : R → E → Prop)
    (sanctifies holy : E → Prop)
    (figure : signifies lamb passion)
    (saving : sanctifies passion)
    (relation : ∀ e, sanctifies e → holy e) :
    ∃ e, signifies lamb e ∧ holy e ∧ sanctifies e := Aquinas.Tertia.the_object_of_a_sacramental_sign_is_holy_as_sanctifying R E lamb passion signifies sanctifies holy figure saving relation

/-- III.60.2, arg. 3. The objector names the sprinkling of holy water and the consecration of an altar. These instances show that the general class of sacred ritual signs extends further than the sacraments counted in the question. -/
theorem a_sign_used_in_a_christian_rite_can_fall_outside_the_technical_class_of_sacraments
    {R : Type}
    (sprinkling : R)
    (sacredSign enumerated : R → Prop)
    (rite : sacredSign sprinkling)
    (scope : ¬ enumerated sprinkling) :
    ¬ (∀ r, sacredSign r → enumerated r) := fun all => scope (all _ rite)

/-- III.60.2, ad 3. Aquinas names things from their end and completion. Within the article’s use of sacrament, indicating a disposition toward holiness does not by itself indicate the perfection of holiness. -/
theorem a_preparation_for_holiness_can_be_signified_without_the_completion_of_holiness_being_signified
    {R : Type}
    (preparatory : R)
    (indicatesDisposition indicatesCompletion sacrament : R → Prop)
    (prepares : indicatesDisposition preparatory)
    (incomplete : ¬ indicatesCompletion preparatory)
    (criterion : ∀ r, sacrament r → indicatesCompletion r) :
    indicatesDisposition preparatory ∧ ¬ sacrament preparatory := ⟨prepares,fun h => incomplete (criterion _ h)⟩

/-- III.60.2, s. c.. The counterauthority invokes convertibility of definition and defined. If sign of a holy thing were a full unqualified definition, the reverse implication would follow. The determination supplies the omitted respect. -/
theorem convertibility_yields_the_broad_classification_only_if_the_definition_is_given_without_a_restriction_of_respect
    {R : Type}
    (signOfHoly sacrament : R → Prop)
    (definitionRule : ∀ r, sacrament r ↔ signOfHoly r) :
    ∀ r, signOfHoly r → sacrament r := fun r => (definitionRule r).mpr

/-- III.60.3, arg. 1. The objection transfers the danger of misleading equivocation to every case in which more than one thing is signified. Without that universal transfer, Colossians 2 does not establish single-reference signification. -/
theorem a_prohibition_of_ambiguity_would_require_a_single_referent_if_every_plural_signification_were_ambiguous
    {R : Type}
    (rite : R)
    (hasMany ambiguous : R → Prop)
    (clarity : ¬ ambiguous rite)
    (bridge : ∀ r, hasMany r → ambiguous r) :
    ¬ hasMany rite := fun h => clarity (bridge _ h)

/-- III.60.3, ad 1. Aquinas uses the soul and body included in a single human nature to distinguish an ordered whole from unrelated alternatives. The sacrament’s references can be distinct in object yet belong to one order of sanctification. -/
theorem one_ordered_composition_can_include_two_distinct_signified_components_without_two_unrelated_meanings
    {E W : Type}
    (cause effect : E)
    (orderTerm : W)
    (denotes : E → Prop)
    (orderOf : E → W)
    (first : denotes cause)
    (second : denotes effect)
    (difference : cause ≠ effect)
    (order1 : orderOf cause = orderTerm)
    (order2 : orderOf effect = orderTerm) :
    (∃ a b, a ≠ b ∧ denotes a ∧ denotes b) ∧ orderOf cause = orderOf effect := ⟨⟨cause,effect,difference,first,second⟩,order1.trans order2.symm⟩

/-- III.60.3, arg. 2. The objection cites the blood of Christ in Hebrews. Its conclusion would follow if the cause named there alone could enter the signification, so excluding a present effect or a future end. -/
theorem a_unique_sanctifying_cause_would_entail_a_unique_signified_object_if_all_its_objects_were_causes_in_that_sense
    {O : Type}
    (passion : O)
    (denoted causal : O → Prop)
    (restriction : ∀ o, denoted o → causal o)
    (sole : ∀ o, causal o → o = passion) :
    ∀ o, denoted o → o = passion := fun o h => sole o (restriction o h)

/-- III.60.3, ad 2. On the reply’s intensional reading the sign identifies a cause precisely in relation to the effect it brings about. Thus the distinct effect can be included in what the sacrament makes known. -/
theorem signifying_the_passion_under_its_sanctifying_description_also_indicates_its_effect
    {O : Type}
    (passion grace : O)
    (signifies : O → Prop)
    (causes : O → O → Prop)
    (sign : signifies passion)
    (efficacy : causes passion grace)
    (description : ∀ c e, signifies c → causes c e → signifies e)
    (difference : passion ≠ grace) :
    ∃ c e, c ≠ e ∧ signifies c ∧ signifies e := ⟨passion,grace,difference,sign,description _ _ sign efficacy⟩

/-- III.60.3, arg. 3. Romans 6 names eternal life the end of sanctification. Inferring that eternal life is the only signified object requires assigning that one meaning of perfection to every referent. -/
theorem the_final_end_would_be_the_only_object_if_perfection_always_referred_only_to_the_last_end
    {O : Type}
    (life : O)
    (signifies finalEnd : O → Prop)
    (restriction : ∀ x, signifies x → finalEnd x)
    (uniqueness : ∀ x, finalEnd x → x = life) :
    ∀ x, signifies x → x = life := fun x h => uniqueness x (restriction x h)

/-- III.60.3, ad 3. Aquinas distinguishes perfection as form from perfection as final end. The form of present sanctification therefore can itself be signified in a rite also directed toward a future completion. -/
theorem present_formal_perfection_and_future_final_perfection_can_both_be_objects_of_one_sign
    {O : Type}
    (grace glory : O)
    (signifies : O → Prop)
    (present : signifies grace)
    (future : signifies glory)
    (difference : grace ≠ glory) :
    (signifies grace ∧ signifies glory) ∧ ¬ (∀ x, signifies x → x = glory) := ⟨⟨present,future⟩,fun all => difference (all _ present)⟩

/-- III.60.3, s. c.. Aquinas invokes the altar’s true and mystical body. In Lombard IV.8 c.7 the personal body is contained while ecclesial unity is signified without that sacramental containment. This distinction establishes a pair of distinct referents for the one altar sign. -/
theorem the_altar_signifies_both_the_personal_body_and_the_ecclesial_body_as_two_distinguishable_referents
    {E : Type}
    (body unity : E)
    (signifies contains : E → Prop)
    (sign1 : signifies body)
    (present : contains body)
    (sign2 : signifies unity)
    (limit : ¬ contains unity) :
    ∃ a b, a ≠ b ∧ signifies a ∧ signifies b := by
  have pair := Lombard.the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment body unity signifies contains sign1 present sign2 limit
  exact ⟨body,unity,pair.2.2,pair.1.1,pair.2.1.1⟩

/-- III.60.4, arg. 1. The objection takes every effect as a sign of its cause, including acquired knowledge as a sign of demonstration. Under that definition the general notion of a sign includes intelligible cases. -/
theorem intellectual_knowledge_as_an_effect_of_demonstration_supplies_an_intelligible_sign_in_the_broader_sense
    {E : Type}
    (knowledge demonstration : E)
    (effectOf signOf : E → E → Prop)
    (sensible : E → Prop)
    (acquired : effectOf knowledge demonstration)
    (aristotle : ∀ a b, effectOf a b → signOf a b)
    (intellectual : ¬ sensible knowledge) :
    signOf knowledge demonstration ∧ ¬ sensible knowledge := ⟨aristotle _ _ acquired,intellectual⟩

/-- III.60.4, ad 1. Aquinas assigns primacy for human learners to the sensible sign. An intelligible effect can also lead to further knowledge once a perceptible sign first makes it known. The proof displays both steps and their endpoint. -/
theorem a_derived_intelligible_sign_can_point_to_its_cause_after_being_made_known_by_a_sensible_sign
    {E : Type}
    (visible effect cause : E)
    (makesKnown : E → E → Prop)
    (mediated : E → E → Prop)
    (first : makesKnown visible effect)
    (second : makesKnown effect cause)
    (inference : ∀ a b c, makesKnown a b → makesKnown b c → mediated a c) :
    (∃ b, makesKnown visible b ∧ makesKnown b cause) ∧ mediated visible cause := ⟨⟨effect,first,second⟩,inference _ _ _ first second⟩

/-- III.60.4, arg. 2. John 4 and Romans 14 identify worship and the kingdom with spiritual goods. The objection would exclude all sensible things only if a sign used in worship had itself to be the spiritual good signified. -/
theorem worship_in_spirit_would_exclude_bodily_things_if_all_objects_of_use_in_worship_had_to_be_spirit_in_themselves
    {E : Type}
    (water : E)
    (spiritual usedInWorship : E → Prop)
    (nature : ¬ spiritual water)
    (identity : ∀ e, usedInWorship e → spiritual e) :
    ¬ usedInWorship water := fun h => nature (identity _ h)

/-- III.60.4, ad 2. Aquinas restricts the objection to the natural item considered alone. As a sign pointing to a spiritual good, its relation to worship depends upon that good. -/
theorem a_sensible_element_can_be_ordered_to_worship_through_what_it_signifies
    {E : Type}
    (water good : E)
    (signifies : E → E → Prop)
    (spiritual servesWorship : E → Prop)
    (sign : signifies water good)
    (object : spiritual good)
    (use : ∀ s o, signifies s o → spiritual o → servesWorship s)
    (nature : ¬ spiritual water) :
    servesWorship water ∧ water ≠ good := ⟨use _ _ sign object,fun same => nature (same ▸ object)⟩

/-- III.60.4, arg. 3. The objection invokes Augustine’s ranking of sensible goods and the possibility of upright life without one. It extends that assessment to all instituted roles for such a thing. -/
theorem a_low_ranked_sensible_good_would_be_dispensable_in_every_role_if_its_natural_value_exhausted_its_ritual_role
    {E : Type}
    (element : E)
    (lesser neededInRite : E → Prop)
    (augustine : lesser element)
    (transfer : ∀ e, lesser e → ¬ neededInRite e) :
    ¬ neededInRite element := transfer _ augustine

/-- III.60.4, ad 3. A lower natural good can signify an excellent spiritual reality. Augustine’s ranking of the material element then leaves the worth of the signified good untouched. -/
theorem the_natural_value_of_a_sensible_thing_does_not_fix_the_value_of_the_spiritual_good_for_which_it_stands
    {E : Type}
    (element grace : E)
    (signifies : E → E → Prop)
    (higher : E → Prop)
    (sign : signifies element grace)
    (order : higher grace)
    (lower : ¬ higher element) :
    (∃ s o, signifies s o ∧ higher o ∧ ¬ higher s) ∧ element ≠ grace := ⟨⟨element,grace,sign,order,lower⟩,fun same => lower (same ▸ order)⟩

/-- III.60.4, s. c.. In Tractate 80 on John Augustine speaks about water to which the word is joined. The article takes baptism as an explicit instance of a sacrament constituted with a sensible element. -/
theorem the_element_in_augustines_account_of_baptism_is_a_sensible_element_of_the_sign
    {R E : Type}
    (baptism : R)
    (water : E)
    (sensible : E → Prop)
    (uses : R → E → Prop)
    (element : uses baptism water)
    (perceptible : sensible water) :
    ∃ e, uses baptism e ∧ sensible e := ⟨water,element,perceptible⟩

end Aquinas.SignsOfSanctificationAndTheOrderOfTheirObjects
