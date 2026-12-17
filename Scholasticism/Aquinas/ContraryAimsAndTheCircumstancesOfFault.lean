import Scholasticism.Aquinas.ThePrincipleOfRepairAndTheModesOfActing

namespace Aquinas.ContraryAimsAndTheCircumstancesOfFault

/-- I-II.72.8, arg. 1. The objection treats more and less as degrees of one nature, suppressing possible differences of motive. -/
theorem if_excess_and_deficiency_varied_only_the_intensity_of_one_form_no_distinct_form_would_follow
    {A F K : Type}
    (excess defect : A)
    (underlying : A → F)
    (classify : F → K)
    (onlyDegree : underlying excess = underlying defect) :
    classify (underlying excess) = classify (underlying defect) := congrArg classify onlyDegree

/-- I-II.72.8, ad 1. Aquinas cites Ethics VIII on an insufficient sign. Two relationships can be comparable in intensity and still rest on different grounds. -/
theorem the_fact_that_friendships_admit_of_more_and_less_does_not_decide_whether_every_friendship_has_the_same_form
    {A G : Type}
    (useful good : A)
    (moreIntense : A → A → Prop)
    (ground : A → G)
    (comparison : moreIntense good useful)
    (differences : ground good ≠ ground useful) :
    (moreIntense good useful ∧ ground good ≠ ground useful) ∧ ¬ (∀ a b, moreIntense a b → ground a = ground b) := ⟨⟨comparison,differences⟩,fun all => differences (all good useful comparison)⟩

/-- I-II.72.8, arg. 2. The objection compares departure from rational rectitude to departure from the truth of a thing. The conclusion depends on abstracting from distinct ends. -/
theorem the_analogy_from_understatement_and_overstatement_assumes_the_common_departure_alone_specifies_both_errors
    {A K : Type}
    (over under : A)
    (departs : A → Prop)
    (kind : A → K)
    (cases : departs over ∧ departs under)
    (commonMeasure : ∀ x y, departs x → departs y → kind x = kind y) :
    kind over = kind under := commonMeasure over under cases.1 cases.2

/-- I-II.72.8, ad 2. An intention of obscuring the truth is common to certain overstatements and understatements. Aquinas contrasts a claim made for glory with another made to evade a debt. -/
theorem a_common_purpose_can_unite_two_false_statements_while_vainglory_and_evasion_can_differentiate_other_false_statements
    {A G K : Type}
    (higher lower boast evasion : A)
    (purpose : A → G)
    (kind : G → K)
    (common : purpose higher = purpose lower)
    (opposed : purpose boast ≠ purpose evasion)
    (distinguishes : ∀ u v, kind u = kind v → u = v) :
    kind (purpose higher) = kind (purpose lower) ∧ kind (purpose boast) ≠ kind (purpose evasion) := ⟨congrArg kind common,fun e => opposed (distinguishes _ _ e)⟩

/-- I-II.72.8, arg. 3. The objection passes from a person who can be both prodigal and illiberal to one specifically single vice. -/
theorem appealing_to_porphyrys_rule_would_make_the_two_excesses_one_kind_only_if_they_belonged_to_one_and_the_same_act
    {A K : Type}
    (prodigal illiberal : A)
    (ownerKind kind : A → K)
    (oneBearer : ownerKind prodigal = ownerKind illiberal)
    (assumedTransfer : ∀ x y, ownerKind x = ownerKind y → kind x = kind y) :
    kind prodigal = kind illiberal := assumedTransfer prodigal illiberal oneBearer

/-- I-II.72.8, ad 3. Receiving what is not due and giving what is not due are different respects. One bearer of the two acts leaves their formal contrariety intact. -/
theorem one_person_can_be_illiberal_in_receiving_and_prodigal_in_giving_under_different_respects
    {A P R : Type}
    (receiving giving : A)
    (agent : A → P)
    (respect : A → R)
    (onePerson : agent receiving = agent giving)
    (respects : respect receiving ≠ respect giving) :
    (agent receiving = agent giving ∧ receiving ≠ giving) ∧ ¬ (∀ x y, agent x = agent y → respect x = respect y) := ⟨⟨onePerson,fun eq => respects (congrArg respect eq)⟩,fun all => respects (all receiving giving onePerson)⟩

/-- I-II.72.8, s. c.. Metaphysics X supplies the formal premise for the counterauthority, instantiated for Aristotle’s contrary vices of giving and receiving. -/
theorem true_formal_contrariety_between_illiberality_and_prodigality_rules_out_their_identity_in_species
    {A K : Type}
    (prodigal illiberal : A)
    (kind : A → K)
    (contrary : K → K → Prop)
    (pair : contrary (kind prodigal) (kind illiberal))
    (irreflexive : ∀ k, ¬ contrary k k) :
    kind prodigal ≠ kind illiberal := fun eq => irreflexive _ (eq ▸ pair)

/-- I-II.72.8, co.. The objects are compared as desired or repudiated, not merely as amounts of a neutral deviation. The two disordered acts have contrary formal motives. -/
theorem intemperate_love_and_insensible_aversion_to_bodily_pleasures_give_distinct_kinds_when_their_formal_aims_are_contrary
    {A G K : Type}
    (intemperate insensible : A)
    (motive : A → G)
    (kind : A → K)
    (contrary : G → G → Prop)
    (opposed : contrary (motive intemperate) (motive insensible))
    (irreflexive : ∀ g, ¬ contrary g g)
    (specification : ∀ x y, kind x = kind y → motive x = motive y) :
    contrary (motive intemperate) (motive insensible) ∧ kind intemperate ≠ kind insensible := ⟨opposed,fun e => Aquinas.MoralSinSpecies.excess_and_deficiency_can_have_contrary_objects motive contrary intemperate insensible opposed irreflexive (specification _ _ e)⟩

/-- I-II.72.9, arg. 1. The objection counts corruptions of different circumstances. Moving from different privations to different moral species requires an identification. -/
theorem dionysiuss_principle_about_distinct_defects_yields_distinct_species_of_fault_only_if_a_fault_is_classified_simply_as_a_privation
    {A C K : Type}
    (x y : A)
    (lostFeature : A → C)
    (species : A → K)
    (defects : lostFeature x ≠ lostFeature y)
    (privativeRule : ∀ a b, species a = species b → lostFeature a = lostFeature b) :
    species x ≠ species y := fun eq => defects (privativeRule x y eq)

/-- I-II.72.9, ad 1. Privations differ by features lost. The species of a voluntary fault is considered from the conversion toward its object. -/
theorem loss_of_two_different_due_circumstances_does_not_force_two_moral_species_when_the_chosen_object_is_one
    {A C O K : Type}
    (wrongTime wrongPlace : A)
    (missing : A → C)
    (chosen : A → O)
    (kind : O → K)
    (absences : missing wrongTime ≠ missing wrongPlace)
    (intention : chosen wrongTime = chosen wrongPlace) :
    missing wrongTime ≠ missing wrongPlace ∧ kind (chosen wrongTime) = kind (chosen wrongPlace) := ⟨absences,congrArg kind intention⟩

/-- I-II.72.9, arg. 2. The objection uses the inclusion of sinful acts among human acts. The restricted conclusion requires examples in that class. -/
theorem circumstantial_specification_of_some_human_acts_carries_over_to_faults_only_if_the_witnesses_are_faults
    {A K : Type}
    (x y : A)
    (human fault : A → Prop)
    (kind : A → K)
    (examplesOfFault : fault x ∧ fault y)
    (included : ∀ a, fault a → human a)
    (speciesDifference : kind x ≠ kind y) :
    ∃ u v, human u ∧ human v ∧ fault u ∧ fault v ∧ kind u ≠ kind v := ⟨x,y,included x examplesOfFault.1,included y examplesOfFault.2,examplesOfFault.1,examplesOfFault.2,speciesDifference⟩

/-- I-II.72.9, ad 2. The circumstance does specific work when the intended object differs. The proof gives the necessary condition by contraposition. -/
theorem if_specification_factors_through_the_object_sought_a_distinction_of_species_requires_a_difference_in_the_motive
    {A G K : Type}
    (x y : A)
    (motive : A → G)
    (kind : G → K)
    (difference : kind (motive x) ≠ kind (motive y)) :
    motive x ≠ motive y := fun eq => difference (congrArg kind eq)

/-- I-II.72.9, arg. 3. The verse lists premature, costly, excessive, eager and painstaking eating. The objection treats each distinct dimension of circumstance as specifically constitutive. -/
theorem the_mnemonics_too_early_and_too_much_distinguish_time_and_quantity_under_the_assumption_that_the_dimension_supplies_the_kind
    {A C K : Type}
    (early much : A)
    (dimension : A → C)
    (kind : A → K)
    (timeAndAmount : dimension early ≠ dimension much)
    (proposed : ∀ x y, kind x = kind y → dimension x = dimension y) :
    kind early ≠ kind much := fun eq => timeAndAmount (proposed early much eq)

/-- I-II.72.9, ad 3. The earlier explanation assigns distinct motives to circumstances in these cases. The mnemonic presents the circumstances under which the motives become visible. -/
theorem a_difference_in_what_is_sought_supports_the_distinction_between_eating_impatiently_and_seeking_delicacies
    {A G K : Type}
    (early delicate : A)
    (motive : A → G)
    (kind : A → K)
    (ends : motive early ≠ motive delicate)
    (rule : ∀ x y, kind x = kind y → motive x = motive y) :
    kind early ≠ kind delicate := Aquinas.MoralSinSpecies.a_circumstance_can_supply_a_new_motive motive kind early delicate ends rule

/-- I-II.72.9, s. c.. The objection from Ethics III and IV uses several departures that can belong to the same vice. -/
theorem one_vice_can_go_wrong_in_both_time_and_quantity_so_the_bare_circumstances_do_not_supply_a_disjoint_division
    {A : Type}
    (caseOfVice : A)
    (wrongTime wrongQuantity : A → Prop)
    (occasion : wrongTime caseOfVice ∧ wrongQuantity caseOfVice) :
    (∃ a, wrongTime a ∧ wrongQuantity a) ∧ ¬ (∀ a, wrongTime a → ¬ wrongQuantity a) := ⟨⟨caseOfVice,occasion⟩,fun all => all caseOfVice occasion.1 occasion.2⟩

/-- I-II.72.9, co.. Wrong time and place in taking wealth need not change the aim. Aquinas distinguishes them from hurrying food because delay is burdensome and seeking food for its delicacy. -/
theorem several_ways_of_accumulating_money_can_share_one_kind_while_two_attractions_in_eating_can_give_different_kinds
    {A G K : Type}
    (wrongTime wrongPlace early delicate : A)
    (motive : A → G)
    (species : A → K)
    (money : motive wrongTime = motive wrongPlace)
    (moneyRule : ∀ x y, motive x = motive y → species x = species y)
    (ends : motive early ≠ motive delicate)
    (endRule : ∀ x y, species x = species y → motive x = motive y) :
    species wrongTime = species wrongPlace ∧ species early ≠ species delicate := ⟨moneyRule _ _ money,Aquinas.MoralSinSpecies.a_circumstance_can_supply_a_new_motive motive species early delicate ends endRule⟩

end Aquinas.ContraryAimsAndTheCircumstancesOfFault
