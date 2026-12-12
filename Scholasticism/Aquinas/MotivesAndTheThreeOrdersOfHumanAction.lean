import Scholasticism.Lombard.CountingFaultsAndFinalImpenitenceArguments
import Scholasticism.Aquinas.TheFormalObjectOfFaultAndGregorysDivisionOfVices

namespace Aquinas.MotivesAndTheThreeOrdersOfHumanAction

/-- I-II.72.3, arg. 1. The objection identifies the principle of being with that of specification, so two distinct kinds cannot derive their kind from identical causes under that identification. -/
theorem deriving_specific_difference_from_the_cause_of_being_requires_that_the_cause_fix_one_species
    {A C K : Type}
    (x y : A)
    (causeOf : A → C)
    (kind : A → K)
    (classFrom : C → K)
    (specification : ∀ a, kind a = classFrom (causeOf a))
    (different : kind x ≠ kind y) :
    causeOf x ≠ causeOf y := fun eq => different ((specification x).trans ((congrArg classFrom eq).trans (specification y).symm))

/-- I-II.72.3, ad 1. The reference to Metaphysics IX concerns a power directed to more than one effect. The intended end settles which voluntary operation is performed. -/
theorem openness_of_one_active_power_to_two_incompatible_ends_excludes_its_determining_the_end_without_further_direction
    {A P G : Type}
    (x y : A)
    (powerOf : A → P)
    (endOf : A → G)
    (samePower : powerOf x = powerOf y)
    (diverseEnds : endOf x ≠ endOf y) :
    ¬ (∃ f : P → G, ∀ a, endOf a = f (powerOf a)) := by
  rintro ⟨f,h⟩
  exact diverseEnds ((h x).trans ((congrArg f samePower).trans (h y).symm))

/-- I-II.72.3, arg. 2. The objection makes the material cause least relevant and treats the object as matter. Its extension to another cause uses both assumptions. -/
theorem an_a_fortiori_inference_from_the_matter_of_a_sin_to_its_other_causes_requires_a_comparison_of_their_specifying_power
    {C : Type}
    (objectCause other : C)
    (determinesKind : C → Prop)
    (atLeastAsSpecific : C → C → Prop)
    (objectDetermines : determinesKind objectCause)
    (comparison : atLeastAsSpecific other objectCause)
    (monotone : ∀ x y, atLeastAsSpecific x y → determinesKind y → determinesKind x) :
    determinesKind other := monotone other objectCause comparison objectDetermines

/-- I-II.72.3, ad 2. The object is the matter about which the outward act occurs and the end to which the inner will tends. A movement also takes its species from its terminus under the aspect of an end. -/
theorem the_same_object_can_be_the_matter_of_an_outward_deed_and_the_end_that_specifies_the_inward_choice
    {A O K : Type}
    (act : A)
    (matterAbout endWilled : A → O)
    (classify : O → K)
    (kind : A → K)
    (sameObject : matterAbout act = endWilled act)
    (intention : ∀ a, kind a = classify (endWilled a)) :
    kind act = classify (matterAbout act) := (intention act).trans (congrArg classify sameObject.symm)

/-- I-II.72.3, arg. 3. The objection uses the Augustinian, Johannine and Gregorian lists as divisions by cause. Lombard narrows his report of the vineyard image to mortal sins. Augustine himself uses the image of digging in a second favorable sense. -/
theorem augustines_vineyard_distinguishes_wrongful_fear_and_desire_without_counting_every_instance_of_fear_as_a_source_of_mortal_fault
    {A : Type}
    (reverence : A)
    (fault mortal fears wrongfulFear wrongfulDesire : A → Prop)
    (everyFault : ∀ a, fault a → wrongfulFear a ∨ wrongfulDesire a)
    (included : ∀ a, mortal a → fault a)
    (rightFear : fears reverence ∧ ¬ wrongfulFear reverence)
    (rightDesire : ¬ wrongfulDesire reverence) :
    (fears reverence ∧ ¬ mortal reverence) ∧ ¬ (∀ a, fears a → mortal a) := Lombard.the_psalmic_division_of_mortal_faults_leaves_room_for_a_rightly_ordered_fear reverence mortal fears wrongfulFear wrongfulDesire (fun a h => everyFault a (included a h)) rightFear rightDesire

/-- I-II.72.3, ad 3. Aquinas accepts the causal import of the lists without allowing the list to fix every species. -/
theorem a_division_that_lists_motives_can_cover_every_fault_while_one_of_its_members_still_contains_more_than_one_species
    {A K : Type}
    (theft abandonment : A)
    (fear desire : A → Prop)
    (kind : A → K)
    (inventory : ∀ a, fear a ∨ desire a)
    (cases : fear theft ∧ fear abandonment)
    (distinction : kind theft ≠ kind abandonment) :
    (∀ a, fear a ∨ desire a) ∧ ¬ (∀ x y, fear x → fear y → kind x = kind y) := ⟨inventory,fun all => distinction (all theft abandonment cases.1 cases.2)⟩

/-- I-II.72.3, s. c.. Sirach 10 and 1 Timothy 6 name a common beginning or root. If that common root determined every kind the acknowledged plurality of kinds would disappear. -/
theorem a_common_root_of_distinct_faults_refutes_classification_by_that_root_alone
    {A C K : Type}
    (x y : A)
    (rootCause : C)
    (rootOf : A → C)
    (kind : A → K)
    (common : ∀ a, rootOf a = rootCause)
    (distinctKinds : kind x ≠ kind y) :
    ¬ (∀ u v, rootOf u = rootOf v → kind u = kind v) := fun all => distinctKinds (all x y ((common x).trans (common y).symm))

/-- I-II.72.3, co.. The fear which inclines a person leaves several voluntary acts possible. The distinct ends of appropriating goods and deserting a charge supply the difference under examination. -/
theorem theft_and_abandoning_an_entrusted_flock_can_issue_from_one_fear_without_sharing_the_intended_object
    {A C O K : Type}
    (theft abandonment : A)
    (motive : A → C)
    (objectOf : A → O)
    (kind : A → K)
    (oneFear : motive theft = motive abandonment)
    (differentObjects : objectOf theft ≠ objectOf abandonment)
    (specific : ∀ x y, kind x = kind y → objectOf x = objectOf y) :
    ¬ (∀ x y, motive x = motive y → kind x = kind y) := Aquinas.MoralSinSpecies.one_efficient_motive_can_issue_in_different_kinds motive kind theft abandonment oneFear (fun eq => differentObjects (specific theft abandonment eq))

/-- I-II.72.4, arg. 1. The objector appeals to the previous definition of sin as contrary to divine law. A criterion common to all cases provides no proper division. -/
theorem being_generally_against_divine_law_cannot_by_itself_pick_out_a_proper_subclass_of_faults
    {A : Type}
    (fault againstLaw : A → Prop)
    (definitionOfFault : ∀ a, fault a → againstLaw a) :
    ¬ (∃ a, fault a ∧ ¬ againstLaw a) := fun ⟨a,h⟩ => h.2 (definitionOfFault a h.1)

/-- I-II.72.4, ad 1. Justice owes duties to a neighbor under the divine order. A wrong in what is due to God alone supplies the special genus. -/
theorem the_common_opposition_to_divine_law_and_the_wrong_against_what_is_due_to_god_alone_have_different_extensions
    {A : Type}
    (injustice blasphemy : A)
    (againstLaw owedToGodAlone : A → Prop)
    (neighborCase : againstLaw injustice ∧ ¬ owedToGodAlone injustice)
    (worshipCase : owedToGodAlone blasphemy)
    (inclusion : ∀ a, owedToGodAlone a → againstLaw a) :
    (owedToGodAlone blasphemy ∧ againstLaw blasphemy) ∧ ¬ (∀ a, againstLaw a → owedToGodAlone a) := ⟨⟨worshipCase,inclusion blasphemy worshipCase⟩,fun all => neighborCase.2 (all injustice neighborCase.1)⟩

/-- I-II.72.4, arg. 2. The objection requires opposed members of a division and observes that injustice is also disorder in the acting person and contrary to God. -/
theorem a_wrong_to_a_neighbor_defeats_pairwise_exclusion_if_the_three_orders_are_taken_in_their_full_extensions
    {A : Type}
    (injustice : A)
    (neighbor self divine : A → Prop)
    (neighborWrong : neighbor injustice)
    (seenBroadly : ∀ a, neighbor a → self a ∧ divine a) :
    (neighbor injustice ∧ self injustice ∧ divine injustice) ∧ ¬ (∀ a, neighbor a → ¬ divine a) := ⟨⟨neighborWrong,seenBroadly injustice neighborWrong⟩,fun all => all injustice neighborWrong (seenBroadly injustice neighborWrong).2⟩

/-- I-II.72.4, ad 2. The examples of three and four and of figures motivate division using what exceeds a contained order. Taking the difference yields both disjointness and a witness to the distinction. -/
theorem extracting_the_excess_of_the_larger_order_over_the_smaller_yields_a_class_disjoint_from_the_smaller
    {A : Type}
    (special : A)
    (inner outer : A → Prop)
    (strictness : outer special ∧ ¬ inner special) :
    (∃ a, outer a ∧ ¬ inner a) ∧ ¬ (∃ a, inner a ∧ outer a ∧ ¬ inner a) := ⟨⟨special,strictness⟩,fun ⟨_,h⟩ => h.2.2 h.1⟩

/-- I-II.72.4, arg. 3. The objection uses externality without yet distinguishing the agent from the act whose object is in question. -/
theorem the_inference_from_externality_to_absence_of_a_specific_difference_requires_treating_everything_external_to_the_agent_as_external_to_the_act
    {O : Type}
    (neighbor : O)
    (outsideAgent outsideAct givesKind : O → Prop)
    (external : outsideAgent neighbor)
    (transfer : ∀ u, outsideAgent u → outsideAct u)
    (irrelevant : ∀ u, outsideAct u → ¬ givesKind u) :
    ¬ givesKind neighbor := irrelevant neighbor (transfer neighbor external)

/-- I-II.72.4, ad 3. The neighbor and God can each be an object of the act. Their externality to the person acting does not undo the formal distinction of debts. -/
theorem an_object_external_to_the_agent_can_differentiate_the_act_through_the_debt_it_involves
    {A D K : Type}
    (unbelief injustice : A)
    (outsideAgent : A → Prop)
    (debt : A → D)
    (kind : A → K)
    (outside : outsideAgent unbelief ∧ outsideAgent injustice)
    (difference : debt unbelief ≠ debt injustice)
    (specific : ∀ x y, kind x = kind y → debt x = debt y) :
    (outsideAgent unbelief ∧ outsideAgent injustice) ∧ kind unbelief ≠ kind injustice := ⟨outside,Aquinas.MoralSinSpecies.different_debts_distinguish_disordered_objects debt kind unbelief injustice difference specific⟩

/-- I-II.72.4, s. c.. The printed margin points to Summa sententiarum III.16 for the triad ascribed in the text to Isidore. The examples there provide witnesses to a difference of addresses, also present in Lombard II.42.4. -/
theorem the_three_addresses_of_wrong_distinguish_injustice_from_a_self_directed_fault_and_from_a_wrong_in_worship
    {A O : Type}
    (injustice gluttony sacrilege : A)
    (neighbor self divine : O)
    (address : A → O)
    (examplesOfWrong : address injustice = neighbor ∧ address gluttony = self ∧ address sacrilege = divine)
    (distinct : neighbor ≠ self ∧ self ≠ divine ∧ neighbor ≠ divine) :
    injustice ≠ gluttony ∧ gluttony ≠ sacrilege ∧ injustice ≠ sacrilege := by
  obtain ⟨n,s,d⟩ := examplesOfWrong
  exact ⟨fun h => distinct.1 (n.symm.trans ((congrArg address h).trans s)),fun h => distinct.2.1 (s.symm.trans ((congrArg address h).trans d)),fun h => distinct.2.2 (n.symm.trans ((congrArg address h).trans d))⟩

/-- I-II.72.4, co.. The strict inclusions follow from rational direction in relations to neighbors, divine government of rational acts, self-directed action and matters of faith exceeding reason. The premises identify the orders by content across differing ordinal terms. -/
theorem social_obligations_fall_under_reason_and_reason_under_divine_rule_with_a_distinct_witness_to_each_proper_inclusion
    {A : Type}
    (selfCase faithCase : A)
    (social rational divine : A → Prop)
    (civicRule : ∀ a, social a → rational a)
    (divineRule : ∀ a, rational a → divine a)
    (selfDirected : rational selfCase ∧ ¬ social selfCase)
    (faith : divine faithCase ∧ ¬ rational faithCase) :
    (∀ a, social a → divine a) ∧ ¬ (∀ a, rational a → social a) ∧ ¬ (∀ a, divine a → rational a) ∧ selfCase ≠ faithCase := ⟨fun a h => divineRule a (civicRule a h),fun all => selfDirected.2 (all selfCase selfDirected.1),fun all => faith.2 (all faithCase faith.1),fun eq => faith.2 (eq ▸ selfDirected.1)⟩

end Aquinas.MotivesAndTheThreeOrdersOfHumanAction
