import Scholasticism.Aquinas.TheColumnAndTheNewRelation

namespace Aquinas.Prima

/-- ST I. 13.8, arg. 1 Running, burning and seeing. -/
theorem damascenes_three_explanations_suggest_an_operation_but_do_not_settle_what_the_name_denotes
    (Kind : Type)
    (divineName : Kind)
    (operationalOrigin denotesOperation : Kind → Prop)
    (explanations : operationalOrigin divineName)
    (transfer : ∀ k, operationalOrigin k → denotesOperation k)
    : denotesOperation divineName := transfer _ explanations

/-- ST I. 13.8, arg. 2 How can an unknown nature be named?. -/
theorem the_ignorance_of_a_definition_excludes_naming_nature_only_under_a_direct_acquaintance_requirement
    (Kind : Type)
    (god : Kind)
    (signifiable knownInItself : Kind → Prop)
    (limitation : ¬ knownInItself god)
    (requirement : ∀ k, signifiable k → knownInItself k)
    : ¬ signifiable god := fun h => limitation (requirement _ h)

/-- ST I. 13.8, s. c. Ambrose and the name of nature. -/
theorem a_name_ascribed_to_a_nature_can_apply_to_multiple_persons_under_one_nature
    (Person Kind : Type)
    (father son : Person)
    (divineNature : Kind)
    (nature : Person → Kind)
    (titleOf : Kind → Prop)
    (one : nature father = divineNature ∧ nature son = divineNature)
    (ambrose : titleOf divineNature)
    : titleOf (nature father) ∧ titleOf (nature son) ∧ nature father = nature son := ⟨one.1.symm ▸ ambrose,one.2.symm ▸ ambrose,one.1.trans one.2.symm⟩

/-- ST I. 13.8, co. The two relations of a name. -/
theorem an_operation_can_ground_a_names_imposition_while_the_term_designates_the_agent
    (Kind : Type)
    (name operationDescription natureDescription : Kind)
    (imposedFrom signifies : Kind → Kind → Prop)
    (occasion : imposedFrom name operationDescription)
    (meaning : signifies name natureDescription)
    (distinction : operationDescription ≠ natureDescription)
    : (∃ x y, imposedFrom name x ∧ signifies name y ∧ x ≠ y) := ⟨operationDescription,natureDescription,occasion,meaning,distinction⟩

/-- ST I. 13.8, ad 1 The common point of Damascene’s explanations. -/
theorem attributing_the_three_word_explanations_to_providence_gives_them_a_common_reference
    (Kind : Type)
    (running burning seeing providence : Kind)
    (pointsTo : Kind → Kind → Prop)
    (readings : pointsTo running providence ∧ pointsTo burning providence ∧ pointsTo seeing providence)
    : ∃ p, pointsTo running p ∧ pointsTo burning p ∧ pointsTo seeing p := ⟨providence,readings⟩

/-- ST I. 13.8, ad 2 Reference through causality, excellence and removal. -/
theorem an_effect_derived_description_can_refer_to_a_nature_that_it_does_not_define
    (Kind : Type)
    (name : Kind)
    (signifiesCause signifiesExcellence signifiesRemoval definesNature : Kind → Prop)
    (ways : signifiesCause name ∧ signifiesExcellence name ∧ signifiesRemoval name)
    (limitation : ¬ definesNature name)
    : ∃ n, signifiesCause n ∧ signifiesExcellence n ∧ signifiesRemoval n ∧ ¬ definesNature n := ⟨name,ways.1,ways.2.1,ways.2.2,limitation⟩

/-- ST I. 13.9, arg. 1 Partakers of the divine nature. -/
theorem peters_promise_would_distribute_the_name_in_its_full_sense_if_participation_meant_possession_by_nature
    (Person : Type)
    (recipient : Person)
    (participates possessesStrictly receivesName : Person → Prop)
    (epistle : participates recipient)
    (assimilation : ∀ p, participates p → possessesStrictly p)
    (convention : ∀ p, possessesStrictly p → receivesName p)
    : possessesStrictly recipient ∧ receivesName recipient := ⟨assimilation _ epistle,convention _ (assimilation _ epistle)⟩

/-- ST I. 13.9, arg. 2 You are gods. -/
theorem the_psalms_plural_supports_grammatical_shareability_but_strict_communication_requires_another_premise
    (Kind : Type)
    (title : Kind)
    (hasPlural appellative shareableStrictly : Kind → Prop)
    (psalm : hasPlural title)
    (grammar : ∀ k, hasPlural k → appellative k)
    (strengthening : ∀ k, appellative k → shareableStrictly k)
    : shareableStrictly title := strengthening _ (grammar _ psalm)

/-- ST I. 13.9, arg. 3 The comparison with good and wise. -/
theorem an_operational_origin_settles_shareability_only_if_all_names_drawn_from_effects_have_the_same_referential_scope
    (Kind : Type)
    (goodness divineName : Kind)
    (derived shareable : Kind → Prop)
    (examples : derived goodness ∧ shareable goodness ∧ derived divineName)
    (parallelRule : ∀ x y, derived x → shareable x → derived y → shareable y)
    : shareable divineName := parallelRule _ _ examples.1 examples.2.1 examples.2.2

/-- ST I. 13.9, s. c. Wisdom on an incommunicable name. -/
theorem applying_the_title_to_wood_or_stone_is_compatible_with_its_incommunicability_in_truth
    (Person : Type)
    (idol : Person)
    (calledDivine divineByNature : Person → Prop)
    (assignment : calledDivine idol)
    (creature : ¬ divineByNature idol)
    : ¬ (∀ p, calledDivine p → divineByNature p) := fun all => creature (all _ assignment)

/-- ST I. 13.9, co. Lions, Achilles and the sun. -/
theorem the_achilles_analogy_separates_receiving_a_name_for_courage_from_being_that_individual
    (Person : Type)
    (achilles soldier : Person)
    (courageous calledAchilles : Person → Prop)
    (model : courageous achilles ∧ courageous soldier ∧ soldier ≠ achilles)
    (likeness : ∀ p, courageous p → calledAchilles p)
    : calledAchilles soldier ∧ ¬ (∀ p, calledAchilles p → p = achilles) := ⟨likeness _ model.2.1,fun all => model.2.2 (all _ (likeness _ model.2.1))⟩

/-- ST I. 13.9, co. What is incommunicable in reality. -/
theorem the_one_divine_nature_can_be_predicated_of_distinct_persons_without_becoming_two_divinities
    (Person Kind : Type)
    (father son : Person)
    (godhead : Kind)
    (nature : Person → Kind)
    (byNature : Person → Prop)
    (persons : father ≠ son ∧ byNature father ∧ byNature son)
    (oneNature : ∀ p, byNature p → nature p = godhead)
    : (∃ p q, p ≠ q ∧ byNature p ∧ byNature q) ∧ ¬ (∃ p q, byNature p ∧ byNature q ∧ nature p ≠ nature q) := ⟨⟨father,son,persons⟩,fun ⟨p,q,h,j,d⟩ => d ((oneNature _ h).trans (oneNature _ j).symm)⟩

/-- ST I. 13.9, ad 1 A likeness shared, a nature unmultiplied. -/
theorem the_conferred_title_of_moses_and_the_words_natural_title_have_different_grounds
    (Person : Type)
    (moses word : Person)
    (titled natural bestowed bornOfDivineNature : Person → Prop)
    (names : titled moses ∧ titled word)
    (office : bestowed moses)
    (merelyConferred : ∀ x, bestowed x → ¬ natural x)
    (generation : bornOfDivineNature word)
    (birth : ∀ x, bornOfDivineNature x → natural x)
    : (titled moses ∧ ¬ natural moses) ∧ (titled word ∧ natural word ∧ ¬ bestowed word) ∧ ¬ (∀ x, titled x → bestowed x) := Lombard.a_divine_name_bestowed_on_moses_does_not_reduce_the_words_divinity_by_birth_to_a_bestowed_title moses word titled natural bestowed bornOfDivineNature names office merelyConferred generation birth

/-- ST I. 13.9, ad 2 Appellative in grammar and unique in reality. -/
theorem plural_grammar_and_real_uniqueness_can_coexist_in_a_nature_name
    (Kind Person : Type)
    (name : Kind)
    (uniqueBearer : Person)
    (grammaticallyCommon : Kind → Prop)
    (bears : Person → Kind → Prop)
    (form : grammaticallyCommon name)
    (unique : ∀ p, bears p name → p = uniqueBearer)
    : grammaticallyCommon name ∧ ¬ (∃ p q, bears p name ∧ bears q name ∧ p ≠ q) := ⟨form,fun ⟨p,q,h,j,d⟩ => d ((unique _ h).trans (unique _ j).symm)⟩

/-- ST I. 13.9, ad 3 The referent controls communication. -/
theorem a_shared_origin_in_effects_does_not_make_every_such_word_a_name_of_a_shareable_perfection
    (Kind : Type)
    (good divineName : Kind)
    (fromEffects strictlyShareable : Kind → Prop)
    (perfection : fromEffects good ∧ strictlyShareable good)
    (nature : fromEffects divineName ∧ ¬ strictlyShareable divineName)
    : (∃ n, fromEffects n ∧ strictlyShareable n) ∧ ¬ (∀ n, fromEffects n → strictlyShareable n) := ⟨⟨good,perfection⟩,fun all => nature.2 (all _ nature.1)⟩

end Aquinas.Prima
