import Scholasticism.Aquinas.CapitalVicesAndTheRelationshipBetweenGregorysAndIsidoresListsDisputed
import Scholasticism.Aquinas.ProdigalityAndMeasure

namespace Aquinas.KindsAndInstancesInTheComparisonOfProdigalityDisputed

/-- II-II.119.1, arg. 1. The objection adduces someone at once prodigal and illiberal. Coexistence defeats universal incompatibility between the two predicates applied without reference to giving or acquisition. -/
theorem coexistence_in_one_person_refutes_opposition_only_when_both_descriptions_apply_in_the_same_respect
    {P : Type}
    (prodigal illiberal : P → Prop)
    (person : P)
    (squanders : prodigal person)
    (acquisitive : illiberal person) :
    ¬ (∀ p, prodigal p → ¬ illiberal p) := fun h => h person squanders acquisitive

/-- II-II.119.1, arg. 2. The objector reasons that opposites must concern the same subject and that prodigality involves no affection for money. Its conclusion requires ruling out a deficiency of affection as one way of concerning that subject. -/
theorem the_objection_about_passions_treats_deficient_attachment_as_falling_outside_the_entire_subject_matter
    {V : Type}
    (opposed concernsAffection : V → Prop)
    (prodigality : V)
    (commonMatter : ∀ v, opposed v → concernsAffection v)
    (allegedAbsence : ¬ concernsAffection prodigality) :
    ¬ opposed prodigality := fun h => allegedAbsence (commonMatter prodigality h)

/-- II-II.119.1, arg. 3. The objection reads Luke 15 in terms of intemperate living. A case with this further aim is consistent with a different end motivating another prodigal expenditure. -/
theorem the_prodigal_sons_expenditure_on_pleasure_would_specify_every_case_only_if_its_end_were_universal
    {A : Type}
    (prodigal aimsAtPleasure : A → Prop)
    (son : A)
    (narrative : prodigal son ∧ aimsAtPleasure son) :
    ∃ a, prodigal a ∧ aimsAtPleasure a := ⟨son,narrative⟩

/-- II-II.119.1, s. c. The two strict comparisons exclude one another at a fixed measure. -/
theorem aristotles_two_extremes_lie_on_opposite_sides_of_the_measure_in_giving (given measure : Nat) (below : given < measure) : ¬ measure < given :=
  Nat.lt_asymm below

/-- II-II.119.1, ad 1. Giving and acquiring can exceed their respective standards together. -/
theorem one_person_can_exceed_a_measure_in_giving_and_a_different_measure_in_acquiring (dueGift dueAcquisition : Nat) :
    ∃ given acquired : Nat, dueGift < given ∧ dueAcquisition < acquired :=
  ⟨dueGift+1,dueAcquisition+1,by omega,by omega⟩

/-- II-II.119.1, ad 2. Both deviations differ from the common standard. -/
theorem deficiency_as_well_as_excess_in_concern_for_possessions_is_a_relation_to_the_same_affective_measure (care measure : Nat) (deviates : care < measure ∨ measure < care) :
    care ≠ measure := by omega

/-- II-II.119.1, ad 3. Aquinas grants a frequent association between prodigality and intemperance but cites disregard for possessions as another motive. The formal conclusion concerns the failure of a universal claim. -/
theorem an_instance_of_prodigality_without_an_intemperate_end_is_consistent_with_a_frequent_association
    {A : Type}
    (excessiveOutlay aimsAtBodilyPleasure : A → Prop)
    (careless : A)
    (spending : excessiveOutlay careless)
    (distinctAim : ¬ aimsAtBodilyPleasure careless) :
    ¬ (∀ a, excessiveOutlay a → aimsAtBodilyPleasure a) := fun h => distinctAim (h careless spending)

/-- II-II.119.2, arg. 1. The objection excludes prodigality from sin by taking actual acquisitiveness to be a necessary source in each instance. The reply distinguishes the scope of Paul’s universal wording. -/
theorem the_objection_from_first_timothy_reads_the_root_of_all_evils_as_a_cause_of_every_individual_fault
    {A : Type}
    (sinful rootedInAvarice : A → Prop)
    (prodigalAct : A)
    (everyInstance : ∀ a, sinful a → rootedInAvarice a)
    (allegedOpposition : ¬ rootedInAvarice prodigalAct) :
    ¬ sinful prodigalAct := fun h => allegedOpposition (everyInstance prodigalAct h)

/-- II-II.119.2, arg. 2. The objector cites 1 Timothy 6 on giving readily. It treats readiness as sufficient without yet asking whether the choice of end and recipient is fitting. -/
theorem pauls_praise_of_readiness_to_share_would_commend_prodigality_only_if_readiness_sufficed_for_good_giving
    {A : Type}
    (givesReadily commendable : A → Prop)
    (lavish : A)
    (eagerness : givesReadily lavish)
    (sufficient : ∀ a, givesReadily a → commendable a) :
    commendable lavish := sufficient lavish eagerness

/-- II-II.119.2, arg. 3. The objection appeals to Matthew 6 and 19. A fitting, comprehensive gift would disprove a blanket inference from giving everything to fault, leaving its classification by proportion open. -/
theorem a_comprehensive_gift_commanded_in_matthew_is_a_counterexample_to_any_account_requiring_all_such_gifts_to_be_faulty
    {A : Type}
    (givesAll faulty : A → Prop)
    (gift : A)
    (comprehensive : givesAll gift)
    (commendation : ¬ faulty gift) :
    ¬ (∀ a, givesAll a → faulty a) := fun h => commendation (h gift comprehensive)

/-- II-II.119.2, s. c.. The contrary cites the censure in Luke 15. The conclusion attributes blame to the form of expenditure the narrative presents. -/
theorem the_censure_of_the_prodigal_son_in_luke_provides_a_case_of_expenditure_under_blame
    {A : Type}
    (prodigal censured : A → Prop)
    (son : A)
    (spending : prodigal son)
    (narrative : censured son) :
    ∃ a, prodigal a ∧ censured a := ⟨son,spending,narrative⟩

/-- II-II.119.2, ad 1. In this model an occurrence consists of a kind and a motive flag. -/
theorem an_acquisitive_instance_of_every_kind_is_compatible_with_an_instance_without_an_acquisitive_motive {Kind : Type} (k : Kind) :
    (∀ t : Kind, ∃ e : Kind × Bool, e.1 = t ∧ e.2 = true) ∧
      (∃ e : Kind × Bool, e.1 = k ∧ e.2 ≠ true) :=
  ⟨fun t => ⟨(t,true),rfl,rfl⟩,⟨(k,false),rfl,by change false ≠ true; decide⟩⟩

/-- II-II.119.2, ad 2. Aquinas reads Paul’s direction to give readily with the qualification as one ought. Readiness alone is insufficient if an independently requisite condition fails. -/
theorem easy_giving_can_fail_the_precept_when_the_recipient_or_purpose_is_unfitting
    {A : Type}
    (givesReadily fittingRecipient fulfillsPrecept : A → Prop)
    (gift : A)
    (ready : givesReadily gift)
    (misplaced : ¬ fittingRecipient gift)
    (qualification : ∀ a, fulfillsPrecept a → fittingRecipient a) :
    givesReadily gift ∧ ¬ fulfillsPrecept gift := ⟨ready,fun h => misplaced (qualification gift h)⟩

/-- II-II.119.2, ad 3. Aquinas reads the Gospel counsel in the light of the proper measure and end of a gift. If the comprehensive gift is fitting to the donor’s calling, its size alone fails to establish prodigality. -/
theorem a_fitting_gift_of_everything_in_following_christ_can_be_distinguished_from_excess_beyond_what_is_due
    {A : Type}
    (givesAll exceedsDue fittingToVocation : A → Prop)
    (gift : A)
    (extent : givesAll gift)
    (calling : fittingToVocation gift)
    (measure : ∀ a, fittingToVocation a → ¬ exceedsDue a) :
    ¬ (∀ a, givesAll a → exceedsDue a) := fun h => measure gift calling (h gift extent)

/-- II-II.119.3, arg. 1. The objector uses the destruction of one’s means of living to rank prodigality and cites Sirach 14. The argument requires treating injury to self as the exclusive or decisive feature of one side. -/
theorem the_contrast_between_self_injury_and_injury_to_another_requires_an_exclusive_allocation_of_the_two_vices
    {A : Type}
    (harmsSelf aloneHarmsSelf rankedWorse : A → Prop)
    (prodigality : A)
    (selfInjury : harmsSelf prodigality)
    (disputedExclusion : ∀ a, harmsSelf a → aloneHarmsSelf a)
    (comparativePremise : ∀ a, aloneHarmsSelf a → rankedWorse a) :
    rankedWorse prodigality := comparativePremise prodigality (disputedExclusion prodigality selfInjury)

/-- II-II.119.3, arg. 2. The objector compares differently qualified cases. An order based on the coupled features reaches an order between the acts in themselves only under a further transfer principle. -/
theorem the_objection_compares_an_avaricious_case_with_an_apparently_good_feature_to_prodigality_coupled_with_intemperance
    {A : Type}
    (worseWithAddedFeature worseByKind : A → A → Prop)
    (prodigal avaricious : A)
    (comparison : worseWithAddedFeature prodigal avaricious)
    (transfer : ∀ a b, worseWithAddedFeature a b → worseByKind a b) :
    worseByKind prodigal avaricious := transfer prodigal avaricious comparison

/-- II-II.119.3, arg. 3. The objector cites Proverbs 21 and Aristotle on imprudence. Its inference takes the extent of conflict with prudence to order the opposed faults as wholes. -/
theorem proverbs_description_of_imprudent_dissipation_requires_a_further_ranking_to_establish_prodigality_as_graver
    {A : Type}
    (opposesPrudenceMore graver : A → A → Prop)
    (prodigality avarice : A)
    (proverbs : opposesPrudenceMore prodigality avarice)
    (measure : ∀ a b, opposesPrudenceMore a b → graver a b) :
    graver prodigality avarice := measure prodigality avarice proverbs

/-- II-II.119.3, s. c.. The contrary cites Ethics 4. One consideration developed in the answer is that even an excessive gift can actually aid a recipient. That consideration is a contribution to the comparison. -/
theorem aristotles_favorable_comparison_can_take_account_of_benefit_to_a_recipient_even_in_an_excessive_outlay
    {A : Type}
    (excessive relievesNeed benefitsAnother : A → Prop)
    (gift : A)
    (immoderate : excessive gift)
    (relief : relievesNeed gift)
    (consequence : ∀ a, relievesNeed a → benefitsAnother a) :
    ∃ a, excessive a ∧ benefitsAnother a := Aquinas.ProdigalityAndMeasure.giving_beyond_measure_can_still_help_a_recipient excessive relievesNeed benefitsAnother gift immoderate relief consequence

/-- II-II.119.3, ad 1. The need of a dependent can remain after the common budget is depleted. -/
theorem exhausting_a_budget_can_deprive_dependents_as_well_as_the_person_making_the_expenditure (budget dependentNeed : Nat) (need : 0 < dependentNeed) :
    budget - budget < dependentNeed :=
  Aquinas.TheFreeGiftItsRecipientAndTheRankOfLiberalityDisputed.a_transfer_to_one_recipient_can_exhaust_what_was_needed_to_give_to_another budget dependentNeed need

/-- II-II.119.3, ad 2. Aquinas distinguishes the proper characters of excessive giving and excessive retention from a compound case including intemperance. The earlier distinction about social faults supplies a general pattern of rankings reversed in a particular case. -/
theorem an_extra_fault_of_intemperance_changes_the_comparison_between_particular_cases
    {A : Type}
    (graverByKind graverWithCircumstances : A → A → Prop)
    (avarice prodigality : A)
    (usual : graverByKind avarice prodigality)
    (extraFault : graverWithCircumstances prodigality avarice)
    (asymmetric : ∀ a b, graverWithCircumstances a b → ¬ graverWithCircumstances b a) :
    ¬ (∀ a b, graverByKind a b → graverWithCircumstances a b) := Aquinas.ContentionAndCompany.the_species_and_the_added_motive_can_give_different_rankings_of_social_faults graverByKind graverWithCircumstances avarice prodigality usual extraFault asymmetric

/-- II-II.119.3, ad 3. Aquinas grants the dependence of all moral virtues on prudence. Under that general description a second vice also opposes prudence, so the feature alone does not distinguish prodigality. -/
theorem opposition_to_prudence_as_a_direction_common_to_all_virtues_does_not_uniquely_identify_prodigality
    {V : Type}
    (vice opposesPrudence : V → Prop)
    (prodigality other : V)
    (another : vice other)
    (rule : ∀ v, vice v → opposesPrudence v)
    (distinct : other ≠ prodigality) :
    ¬ (∀ v, opposesPrudence v → v = prodigality) := fun h => distinct (h other (rule other another))

end Aquinas.KindsAndInstancesInTheComparisonOfProdigalityDisputed
