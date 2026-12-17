import Scholasticism.Aquinas.TheSignAloneAndUnionByFaithOrVision

namespace Aquinas.TheObjectReceivedAndTheProfessionMade

/-- III.80.3, arg. 1. The objector construes Augustine’s identification of believing and eating the living bread as applying to the Eucharistic act without qualification. -/
theorem the_exclusion_of_a_person_without_formed_faith_from_eating_follows_only_in_the_sense_that_eating_requires_such_faith
    {P : Type}
    (sinner : P)
    (formed believesIn eats : P → Prop)
    (lack : ¬ formed sinner)
    (senseOfFaith : ∀ p, believesIn p → formed p)
    (reading : ∀ p, eats p → believesIn p) :
    ¬ eats sinner := fun h => lack (senseOfFaith _ (reading _ h))

/-- III.80.3, ad 1. The reply restricts the quotation’s sense. Someone who takes the sign while lacking formed faith is a witness against transferring the restriction to every reception. -/
theorem augustines_condition_of_formed_faith_restricts_spiritual_eating_without_excluding_every_sacramental_reception
    {P : Type}
    (person : P)
    (outward spiritual formed : P → Prop)
    (eating : outward person)
    (obstacle : ¬ formed person)
    (condition : ∀ p, spiritual p → formed p) :
    (outward person ∧ ¬ spiritual person) ∧ ¬ (∀ p, outward p → spiritual p) := by
  have no : ¬ spiritual person := fun h => obstacle (condition _ h)
  exact ⟨⟨eating,no⟩,fun h => no (h _ eating)⟩

/-- III.80.3, arg. 2. The objection pairs the mystery of faith with the sacrament of charity. Its analogy needs an exclusion rule for each disposition. -/
theorem extending_the_exclusion_from_lack_of_faith_to_lack_of_charity_requires_identifying_having_the_signified_disposition_as_a_condition_of_outward_eating
    {P : Type}
    (sinner : P)
    (faith charity eligible : P → Prop)
    (lack : ¬ charity sinner)
    (faithNeeded : ∀ p, eligible p → faith p)
    (analogy : (∀ p, eligible p → faith p) → (∀ p, eligible p → charity p)) :
    ¬ eligible sinner := fun h => lack (analogy faithNeeded _ h)

/-- III.80.3, ad 2. The adverb can qualify the object received or the agent’s mode of receiving. Aquinas also admits the possibility of intending what the Church gives despite an error of belief. -/
theorem receiving_what_is_truly_under_the_species_and_using_it_intentionally_as_a_sacrament_are_distinct_predicates
    {P : Type}
    (unaware intending : P)
    (takes intends usesAsRite : P → Prop)
    (external : takes unaware ∧ takes intending)
    (diversity : ¬ intends unaware ∧ intends intending)
    (usage : ∀ p, usesAsRite p ↔ takes p ∧ intends p) :
    (takes unaware ∧ ¬ usesAsRite unaware) ∧ usesAsRite intending ∧ ¬ (∀ p, takes p → usesAsRite p) := by
  have no : ¬ usesAsRite unaware := fun h => diversity.1 (((usage _).mp h).2)
  exact ⟨⟨external.1,no⟩,(usage _).mpr ⟨external.2,diversity.2⟩,fun h => no (h _ external.1)⟩

/-- III.80.3, arg. 3. The objection transfers the animal’s inability to receive in the proper mode to a sinner by a ranking. Whether the two inabilities share a basis is precisely at issue. -/
theorem the_comparison_with_an_irrational_animal_requires_the_ability_to_receive_to_be_ordered_by_moral_acceptability
    {P : Type}
    (animal sinner : P)
    (below : P → P → Prop)
    (canReceive : P → Prop)
    (ranking : below sinner animal)
    (incapacity : ¬ canReceive animal)
    (comparison : ∀ x y, below x y → canReceive x → canReceive y) :
    ¬ canReceive sinner := fun h => incapacity (comparison _ _ ranking h)

/-- III.80.3, ad 3. Aquinas treats the animal and the person unaware of consecration as accidental contacts. What is physically taken can remain present even when the agent does not use it as a sacrament. -/
theorem an_unintending_contact_can_coexist_with_the_continuing_presence_without_adding_a_third_intentional_mode_of_eating
    {P : Type}
    (unwitting : P)
    (takes present intends properUse : P → Prop)
    (contact : takes unwitting)
    (continuing : present unwitting)
    (unknowing : ¬ intends unwitting)
    (condition : ∀ p, properUse p → intends p) :
    (takes unwitting ∧ present unwitting ∧ ¬ properUse unwitting) ∧ ¬ (∀ p, takes p → properUse p) := by
  have no : ¬ properUse unwitting := fun h => unknowing (condition _ h)
  exact ⟨⟨contact,continuing,no⟩,fun h => no (h _ contact)⟩

/-- III.80.3, s. c.. Augustine uses 1 Corinthians 11 to distinguish the goodness of the gift and a bad reception. The argument supplies an eater outside the class of the just. -/
theorem pauls_warning_of_judgment_and_augustines_altar_example_exhibit_a_recipient_affected_adversely_after_receiving
    {P : Type}
    (person : P)
    (receives judged just : P → Prop)
    (altar : receives person)
    (warning : judged person)
    (qualification : ∀ p, judged p → ¬ just p) :
    ∃ p, receives p ∧ ¬ just p := ⟨person,altar,qualification _ warning⟩

/-- III.80.3, co.. Aquinas transfers III.77.4’s counterfactual bread criterion to two stages of reception. In particular a rule of immediate departure at the lips conflicts with persistence at first contact. -/
theorem the_sinners_first_contact_cannot_end_the_presence_under_the_same_threshold_that_later_digestion_can_cross
    {C : Type}
    (contact digestion : C)
    (changes preserves remains : C → Prop)
    (events : changes contact ∧ changes digestion)
    (comparison : preserves contact ∧ ¬ preserves digestion)
    (threshold : ∀ c, remains c ↔ preserves c) :
    (remains contact ∧ ¬ remains digestion) ∧ ¬ (∀ c, changes c → ¬ remains c) := Aquinas.ActingUnderANewConditionAndTheLossOfTheSign.slight_and_kind_destroying_changes_yield_different_verdicts_under_the_prior_substances_counterfactual_threshold contact digestion changes preserves remains events comparison threshold

/-- III.80.4, arg. 1. Luke 7 and Matthew 14 supply the objector with salutary instances of contact with Christ in his own appearance. Applying these instances to sacramental reception requires a further premise. -/
theorem the_gospel_examples_of_healing_by_touch_transfer_to_the_rite_only_if_the_two_contacts_have_the_same_normative_scope
    {A : Type}
    (touch communion : A)
    (permitted : A → Prop)
    (sameDignity : A → A → Prop)
    (gospel : permitted touch)
    (comparison : sameDignity touch communion)
    (transfer : ∀ a b, sameDignity a b → permitted a → permitted b) :
    permitted communion := transfer _ _ comparison gospel

/-- III.80.4, ad 1. Aquinas identifies the general healing touch as outside the sacramental profession of membership. This defeats the proposed rule that a shared bodily referent determines the same signification. -/
theorem a_touch_in_the_gospel_and_a_rite_professing_union_can_have_different_conditions_for_truthful_use
    {A O : Type}
    (touch communion : A)
    (christ : O)
    (objectOf : A → O)
    (professes : A → Prop)
    (gospel : objectOf touch = christ ∧ ¬ professes touch)
    (instituted : objectOf communion = christ ∧ professes communion) :
    objectOf touch = objectOf communion ∧ ¬ (∀ a b, objectOf a = objectOf b → professes a → professes b) := ⟨gospel.1.trans instituted.1.symm,fun h => gospel.2 (h _ _ (instituted.1.trans gospel.1.symm) instituted.2)⟩

/-- III.80.4, arg. 2. The objection cites Matthew 9 and applies the physician’s mission to a particular medicine. The unrestricted application is the point qualified in the reply. -/
theorem the_medicine_analogy_proves_eligibility_for_every_medicine_only_if_all_remedies_apply_to_every_state_of_infirmity
    {P R : Type}
    (person : P)
    (meal : R)
    (sick : P → Prop)
    (remedy : R → Prop)
    (fitted : R → P → Prop)
    (patient : sick person)
    (medicine : remedy meal)
    (unrestricted : ∀ r p, remedy r → sick p → fitted r p) :
    fitted meal person := unrestricted _ _ medicine patient

/-- III.80.4, ad 2. Aquinas describes baptism and penance as cleansing and the meal as strengthening. Under the analogy, the existence of a remedy for a person does not establish suitability of every remedy for that person. -/
theorem the_order_of_cleansing_and_strengthening_allows_two_remedies_to_have_different_recipient_conditions
    {P R : Type}
    (person : P)
    (penance meal : R)
    (ready fitted : R → P → Prop)
    (presentCondition : ready penance person ∧ ¬ ready meal person)
    (discipline : ∀ r p, fitted r p ↔ ready r p) :
    (fitted penance person ∧ ¬ fitted meal person) ∧ ¬ (∀ r s p, fitted r p → fitted s p) := by
  have yes := (discipline _ _).mpr presentCondition.1
  have no : ¬ fitted meal person := fun h => presentCondition.2 ((discipline _ _).mp h)
  exact ⟨⟨yes,no⟩,fun h => no (h _ _ _ yes)⟩

/-- III.80.4, arg. 3. The objector takes the claim about great goods in On Free Choice universally for any object of misuse. The reply restricts the claim to the principle from which a bad use would proceed. -/
theorem treating_the_sacrament_as_a_great_good_that_cannot_be_abused_in_any_sense_would_exclude_sin_in_its_use
    {G : Type}
    (meal : G)
    (great abused sinInUse : G → Prop)
    (excellence : great meal)
    (exemption : ∀ g, great g → ¬ abused g)
    (condition : ∀ g, sinInUse g → abused g) :
    ¬ sinInUse meal := fun h => exemption _ excellence (condition _ h)

/-- III.80.4, ad 3. Pride about a virtue is Aquinas’s first example. Patient endurance of Paul’s affliction furnishes the converse example about making good use of adversity. -/
theorem something_incapable_of_being_the_principle_of_a_bad_act_can_still_be_the_object_of_a_bad_act
    {G A : Type}
    (virtue : G)
    (pride : A)
    (objectOf principleOf : G → A → Prop)
    (wrong : A → Prop)
    (misuse : objectOf virtue pride ∧ wrong pride)
    (excellence : ∀ a, wrong a → ¬ principleOf virtue a) :
    (objectOf virtue pride ∧ ¬ principleOf virtue pride) ∧ ¬ (∀ g a, objectOf g a → principleOf g a) := by
  have no := excellence _ misuse.2
  exact ⟨⟨misuse.1,no⟩,fun h => no (h _ _ misuse.1)⟩

/-- III.80.4, arg. 4. The objection compares sight with taste and touch. The debated premise transfers permission across different relations to the sign. -/
theorem public_permission_to_look_would_authorize_receiving_only_if_the_relevant_conditions_were_shared_by_all_sensory_contacts
    {P : Type}
    (observer : P)
    (mayLook mayEat : P → Prop)
    (publicViewing : mayLook observer)
    (parity : ∀ p, mayLook p → mayEat p) :
    mayEat observer := parity _ publicViewing

/-- III.80.4, ad 4. Aquinas treats sight as reaching the species and eating as receiving what is beneath them. He distinguishes baptized observers from recipients truly joined to Christ. -/
theorem the_discipline_for_looking_at_the_sign_can_admit_a_baptized_person_who_lacks_the_condition_set_for_receiving
    {P : Type}
    (person : P)
    (baptized joined mayLook mayEat : P → Prop)
    (status : baptized person ∧ ¬ joined person)
    (viewing : ∀ p, baptized p → mayLook p)
    (table : ∀ p, mayEat p → joined p) :
    (mayLook person ∧ ¬ mayEat person) ∧ ¬ (∀ p, mayLook p → mayEat p) := by
  have yes := viewing _ status.1
  have no : ¬ mayEat person := fun h => status.2 (table _ h)
  exact ⟨⟨yes,no⟩,fun h => no (h _ yes)⟩

/-- III.80.4, arg. 5. Paul’s ignorance of a fault in 1 Corinthians 4 does not of itself establish justification. The objection takes a rule requiring such certainty to endanger every ordinary recipient. -/
theorem the_possibility_of_an_unrecognized_fault_challenges_a_requirement_of_absolute_self_certainty_before_any_reception
    {P : Type}
    (person : P)
    (noKnownFault certain mayReceive : P → Prop)
    (examination : noKnownFault person)
    (limit : ¬ certain person)
    (stricter : ∀ p, mayReceive p → certain p) :
    noKnownFault person ∧ ¬ mayReceive person := ⟨examination,fun h => limit (stricter _ h)⟩

/-- III.80.4, ad 5. Aquinas distinguishes culpable failure of examination from someone who regrets the past and intends amendment without certainty of perfect contrition. He also distinguishes an excusing factual mistake and a forgotten offense under general contrition. -/
theorem the_same_absence_of_consciousness_can_occur_in_a_negligent_recipient_and_in_one_who_has_examined_and_amended
    {P : Type}
    (negligent penitent : P)
    (unaware neglect sorrow amendment culpable : P → Prop)
    (unknown : unaware negligent ∧ unaware penitent)
    (omission : neglect negligent)
    (rule : ∀ p, neglect p → culpable p)
    (signs : sorrow penitent ∧ amendment penitent)
    (goodFaith : ∀ p, sorrow p → amendment p → ¬ culpable p) :
    (unaware negligent ∧ culpable negligent) ∧ (unaware penitent ∧ ¬ culpable penitent) ∧ ¬ (∀ p, unaware p → culpable p) := by
  have no := goodFaith _ signs.1 signs.2
  exact ⟨⟨unknown.1,rule _ omission⟩,⟨unknown.2,no⟩,fun h => no (h _ unknown.2)⟩

/-- III.80.4, s. c.. The gloss supplies the condition of irreverence or serious fault; the Pauline verse supplies judgment for eating unworthily. The proof keeps the two premises separate. -/
theorem the_pauline_warning_applies_to_a_recipient_in_grave_fault_given_the_glosss_specification_of_unworthiness
    {P : Type}
    (person : P)
    (eats inCrime unworthy judged : P → Prop)
    (communion : eats person)
    (fault : inCrime person)
    (gloss : ∀ p, inCrime p → unworthy p)
    (apostle : ∀ p, eats p → unworthy p → judged p) :
    judged person := apostle _ communion (gloss _ fault)

/-- III.80.4, co.. Aquinas moves from the signification of the act to its falsity, then classifies this violation of a sacred sign as sacrilege. The premises declare what makes communion with Christ real. -/
theorem absence_of_formed_faith_frustrates_the_profession_of_membership_expressed_by_the_act_of_reception
    {P : Type}
    (person : P)
    (eats professes joined formed inGraveFault : P → Prop)
    (reception : eats person)
    (sign : ∀ p, eats p → professes p)
    (fault : inGraveFault person)
    (exclusion : ∀ p, inGraveFault p → ¬ formed p)
    (condition : ∀ p, joined p → formed p) :
    ∃ p, professes p ∧ ¬ joined p := Aquinas.Tertia.a_profession_of_union_and_the_absence_of_union_make_a_sacramental_sign_false_in_its_use P person eats professes joined reception sign (fun h => exclusion _ fault (condition _ h))

end Aquinas.TheObjectReceivedAndTheProfessionMade
