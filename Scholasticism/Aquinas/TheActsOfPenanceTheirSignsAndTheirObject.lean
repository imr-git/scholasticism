import Scholasticism.Lombard.ForgivenSinsAndAnointingArguments
import Scholasticism.Aquinas.TertiaPenanceAndVirtue
import Scholasticism.Aquinas.TheStageOfAnInterruptionAndTheObjectOfMemory

namespace Aquinas.TheActsOfPenanceTheirSignsAndTheirObject

/-- III.84.1, arg. 1. The objector construes the corporeal covering in the canonical quotation on the model of water and chrism. The universal necessity of an externally supplied material item is the contested premise. -/
theorem requiring_an_externally_supplied_thing_for_every_sacrament_would_exclude_the_penitential_rite
    {R : Type}
    (penance : R)
    (sacrament bodilyCover suppliedThing : R → Prop)
    (canonical : ∀ r, sacrament r → bodilyCover r)
    (narrow : ∀ r, bodilyCover r → suppliedThing r)
    (exampleCase : ¬ suppliedThing penance) :
    ¬ sacrament penance := fun h => exampleCase (narrow _ (canonical _ h))

/-- III.84.1, ad 1. Aquinas compares the acts of penitent and spouses with remedies consisting in exercises by the patient. The comparison shows why the material role can be sensible without demanding a substance supplied from without. -/
theorem exercises_and_external_medicines_show_two_ways_a_sensible_reality_can_enter_a_healing
    {A : Type}
    (exercise plaster : A)
    (actOfPatient suppliedSubstance sensible therapeutic : A → Prop)
    (exerciseCase : actOfPatient exercise ∧ ¬ suppliedSubstance exercise)
    (plasterCase : suppliedSubstance plaster ∧ therapeutic plaster)
    (perception : ∀ a, actOfPatient a → sensible a)
    (benefit : ∀ a, actOfPatient a → therapeutic a) :
    (sensible exercise ∧ therapeutic exercise ∧ therapeutic plaster) ∧ ¬ (∀ a, sensible a ∧ therapeutic a → suppliedSubstance a) := by
  have seen := perception _ exerciseCase.1
  have heals := benefit _ exerciseCase.1
  exact ⟨⟨seen,heals,plasterCase.2⟩,fun h => exerciseCase.2 (h _ ⟨seen,heals⟩)⟩

/-- III.84.1, arg. 2. Jeremiah supplies God’s conversion of the penitent. The objector reads the ministers of 1 Corinthians 4 as sole suppliers of the pertinent reality and treats internal inspiration as excluding their contribution. -/
theorem the_interior_origin_of_repentance_conflicts_with_a_ministerial_requirement_only_under_an_exclusive_account_of_its_origin
    {R : Type}
    (penance : R)
    (inspired suppliedByMinisters sacrament : R → Prop)
    (conversion : inspired penance)
    (exclusive : ∀ r, inspired r → ¬ suppliedByMinisters r)
    (ministerial : ∀ r, sacrament r → suppliedByMinisters r) :
    ¬ sacrament penance := fun h => exclusive _ conversion (ministerial _ h)

/-- III.84.1, ad 2. God moves the penitent to furnish the human acts functioning as matter. The minister completes the rite by absolution. Aquinas allows the first contribution to occur without the minister supplying its material. -/
theorem the_agent_of_the_interior_inspiration_and_the_minister_who_completes_the_rite_answer_different_questions
    {A : Type}
    (penitent priest : A)
    (movedByGod furnishesActs absolves completes givesMatter : A → Prop)
    (motion : movedByGod penitent)
    (acts : ∀ a, movedByGod a → furnishesActs a)
    (minister : absolves priest)
    (office : ∀ a, absolves a → completes a)
    (limit : ¬ givesMatter priest) :
    (furnishesActs penitent ∧ completes priest) ∧ ¬ (∀ a, completes a → givesMatter a) := by
  have done := office _ minister
  exact ⟨⟨acts _ motion,done⟩,fun h => limit (h _ done)⟩

/-- III.84.1, arg. 3. The objection asks for the analogue of the intermediate reality that is itself a sign. Assuming its absence and the general requirement would exclude penance. -/
theorem the_absence_of_a_middle_term_would_break_the_threefold_pattern_alleged_of_the_sacraments
    {R A : Type}
    (penance : R)
    (sacrament : R → Prop)
    (belongs : A → R → Prop)
    (signified signifies : A → Prop)
    (pattern : ∀ r, sacrament r → ∃ x, belongs x r ∧ signified x ∧ signifies x)
    (absent : ¬ (∃ x, belongs x penance ∧ signified x ∧ signifies x)) :
    ¬ sacrament penance := fun h => absent (pattern _ h)

/-- III.84.1, ad 3. The second account in Lombard IV.22 c.2 distinguishes an intermediate reality from pardon. Aquinas specifies the whole external performance of penitent and absolving priest as cause of the interior penitence, with both contributing to remission. These causal premises supplement the sign relation. -/
theorem the_interior_penitence_signified_by_the_whole_outward_rite_can_itself_signify_remission_and_concur_in_its_causation
    {A : Type}
    (outer inner pardon : A)
    (signifies causes : A → A → Prop)
    (jointlyCause : A → A → A → Prop)
    (firstSign : signifies outer inner)
    (secondSign : signifies inner pardon)
    (lastDistinct : inner ≠ pardon)
    (commonAct : causes outer inner)
    (concurrence : ∀ x y, causes x y → signifies y pardon → jointlyCause x y pardon) :
    ((∃ y, signifies outer y ∧ signifies y pardon) ∧ inner ≠ pardon) ∧ jointlyCause outer inner pardon := ⟨Lombard.an_intermediate_reality_can_be_both_signified_and_a_sign_in_the_reported_account_of_penance outer inner pardon signifies firstSign secondSign lastDistinct,concurrence _ _ commonAct secondSign⟩

/-- III.84.1, s. c.. Acts 8 directs Simon to repent of his wickedness. Aquinas compares this ecclesial remedy with baptism in the relevant respect of purification from sin. The shared function counts as a reason by an explicit analogical premise. -/
theorem peters_command_to_simon_supplies_the_penitential_case_for_the_analogy_with_baptismal_cleansing
    {R : Type}
    (baptism penance : R)
    (prescribedForFault purifies sacramental : R → Prop)
    (washing : sacramental baptism ∧ purifies baptism)
    (simon : prescribedForFault penance)
    (remedy : ∀ r, prescribedForFault r → purifies r)
    (analogy : ∀ r, sacramental baptism → purifies baptism → purifies r → prescribedForFault r → sacramental r) :
    sacramental penance := analogy _ washing.1 washing.2 (remedy _ simon) simon

/-- III.84.1, co.. Penitent and priest signify conversion of heart and divine pardon by what each does and says. Applying the cited canonical criterion to their common celebration establishes the sacramental classification. -/
theorem the_public_acts_of_confession_and_absolution_meet_the_test_of_sacred_signification_in_one_celebration
    {E F R : Type}
    (confession absolution : E)
    (conversion forgiveness : F)
    (rite : R)
    (signifies : E → F → Prop)
    (sacramental : R → Prop)
    (wordOfPenitent : signifies confession conversion)
    (wordOfMinister : signifies absolution forgiveness)
    (distinct : conversion ≠ forgiveness)
    (criterion : (∃ x y, signifies confession x ∧ signifies absolution y ∧ x ≠ y) → sacramental rite) :
    sacramental rite := criterion (Aquinas.Tertia.the_acts_of_the_penitent_and_the_minister_express_two_distinct_sacred_realities E F confession absolution conversion forgiveness signifies wordOfPenitent wordOfMinister distinct)

/-- III.84.2, arg. 1. The objection argues from the matter consecrated by words in other rites to the impossibility of sanctifying the fault abolished by grace. -/
theorem the_impossibility_of_sanctifying_fault_excludes_it_from_a_kind_of_matter_that_must_be_sanctified
    {X : Type}
    (fault : X)
    (material sanctifiable opposesGrace : X → Prop)
    (objectOfRemission : opposesGrace fault)
    (opposition : ∀ x, opposesGrace x → ¬ sanctifiable x)
    (qualification : ∀ x, material x → sanctifiable x) :
    ¬ material fault := fun h => opposition _ objectOfRemission (qualification _ h)

/-- III.84.2, ad 1. The reply limits the objector’s rule to proximate matter. A fault can still be the object of the conscious act used in the rite. The distinction blocks the proposed exclusion from every material role. -/
theorem the_exclusion_of_fault_from_consecrable_matter_leaves_it_available_as_the_object_of_a_penitential_act
    {X : Type}
    (fault sorrow : X)
    (proximate sanctifiable remote : X → Prop)
    (directedAt : X → X → Prop)
    (limit : ∀ x, proximate x → sanctifiable x)
    (opposition : ¬ sanctifiable fault)
    (humanAct : proximate sorrow)
    (relation : directedAt sorrow fault)
    (remoteRule : ∀ x y, proximate x → directedAt x y → remote y) :
    (remote fault ∧ ¬ proximate fault) ∧ ¬ (∀ x, remote x → sanctifiable x) := by
  have material := remoteRule _ _ humanAct relation
  exact ⟨⟨material,fun h => opposition (limit _ h)⟩,fun h => opposition (h _ material)⟩

/-- III.84.2, arg. 2. The objection interprets an authority on repenting of the old life distributively. The consequences of mortality then offer an example of something old that does not in itself constitute a moral fault. -/
theorem taking_every_feature_of_the_old_life_as_a_ground_for_repentance_would_include_the_penalties_of_mortal_life
    {X : Type}
    (penalty : X)
    (oldLife fault objectOfPenance : X → Prop)
    (mortality : oldLife penalty)
    (innocentSuffering : ¬ fault penalty)
    (universalScope : ∀ x, oldLife x → objectOfPenance x) :
    objectOfPenance penalty ∧ ¬ (∀ x, objectOfPenance x → fault x) := by
  have obj := universalScope _ mortality
  exact ⟨obj,fun h => innocentSuffering (h _ obj)⟩

/-- III.84.2, ad 2. The reply specifies the ground on which mortal life is an object of repentance. A penalty unaccompanied by a fault falls outside this particular account. -/
theorem old_life_can_be_an_object_under_the_respect_of_fault_without_mere_suffering_becoming_a_fault
    {X : Type}
    (guilty afflicted : X)
    (oldLife attachedFault objectAsGuilty : X → Prop)
    (bothOld : oldLife guilty ∧ oldLife afflicted)
    (distinction : attachedFault guilty ∧ ¬ attachedFault afflicted)
    (account : ∀ x, objectAsGuilty x ↔ oldLife x ∧ attachedFault x) :
    (objectAsGuilty guilty ∧ ¬ objectAsGuilty afflicted) ∧ ¬ (∀ x, oldLife x → objectAsGuilty x) := by
  have no : ¬ objectAsGuilty afflicted := fun h => distinction.2 ((account _).1 h).2
  exact ⟨⟨(account _).2 ⟨bothOld.1,distinction.1⟩,no⟩,fun h => no (h _ bothOld.2)⟩

/-- III.84.2, arg. 3. The objection adduces baptism for original sin and minor penitential remedies for venial sin. An exclusivity premise would turn the availability of another remedy into a disqualification. -/
theorem the_existence_of_other_remedies_for_inherited_and_venial_fault_would_exclude_them_only_on_an_exclusivity_assumption
    {X : Type}
    (inherited venial : X)
    (otherRemedy underPenance : X → Prop)
    (casesGiven : otherRemedy inherited ∧ otherRemedy venial)
    (exclusive : ∀ x, otherRemedy x → ¬ underPenance x) :
    ¬ underPenance inherited ∧ ¬ underPenance venial := ⟨exclusive _ casesGiven.1,exclusive _ casesGiven.2⟩

/-- III.84.2, ad 3. The threefold comparison uses two independent tests. Actual mortal and venial faults share voluntary commission. Only the former fall under the principal institution here. Original sin lacks both in the proper personal sense; the broader detestation of a past evil supplies another use of penance. -/
theorem voluntary_commission_and_the_principal_end_of_the_rite_distinguish_mortal_venial_and_original_fault
    {X : Type}
    (mortal venial inherited : X)
    (chosen principal proper : X → Prop)
    (actual : chosen mortal ∧ chosen venial)
    (ancestral : ¬ chosen inherited)
    (aim : principal mortal ∧ ¬ principal venial ∧ ¬ principal inherited)
    (properSense : ∀ x, proper x ↔ chosen x) :
    (proper mortal ∧ principal mortal) ∧ (proper venial ∧ ¬ principal venial) ∧ (¬ proper inherited ∧ ¬ principal inherited) := ⟨⟨(properSense _).2 actual.1,aim.1⟩,⟨(properSense _).2 actual.2,aim.2.1⟩,⟨fun h => ancestral ((properSense _).1 h),aim.2.2⟩⟩

/-- III.84.2, s. c.. In 2 Corinthians 12:21 Paul describes people who acted and failed to repent over their conduct. This supplies a directed example in which the evil deed remains intelligible as a proper object of an unfulfilled duty. -/
theorem pauls_rebuke_identifies_the_deed_as_the_object_of_the_repentance_that_was_lacking
    {P A : Type}
    (person : P)
    (deed : A)
    (did repentedOf owesRepentance : P → A → Prop)
    (culpable : A → Prop)
    (history : did person deed ∧ culpable deed)
    (omission : ¬ repentedOf person deed)
    (obligation : ∀ p a, did p a → culpable a → owesRepentance p a) :
    (owesRepentance person deed ∧ ¬ repentedOf person deed) ∧ ¬ (∀ p a, owesRepentance p a → repentedOf p a) := by
  have due := obligation _ _ history.1 history.2
  exact ⟨⟨due,omission⟩,fun h => omission (h _ _ due)⟩

/-- III.84.2, co.. Sorrow, confession, and satisfaction refer to a fault. Their object enters the account of remote matter under the aspect of something to undo. The rite therefore supplies no reason to commit the fault whose past occurrence it presupposes. -/
theorem the_fault_can_be_remote_matter_precisely_because_it_is_to_be_destroyed_by_the_acts_used_as_proximate_matter
    {X : Type}
    (fault sorrow : X)
    (directedAgainst : X → X → Prop)
    (employed toBeUndone toBeCommitted : X → Prop)
    (act : employed sorrow)
    (target : directedAgainst sorrow fault)
    (endOfAct : toBeUndone fault)
    (opposition : ∀ x, toBeUndone x → ¬ toBeCommitted x) :
    (∃ x y, employed x ∧ directedAgainst x y ∧ toBeUndone y) ∧ ¬ toBeCommitted fault := ⟨Aquinas.Tertia.the_sin_toward_which_penance_is_directed_is_distinct_from_the_act_employed_as_its_matter X fault sorrow directedAgainst employed toBeUndone act target endOfAct,opposition _ endOfAct⟩

end Aquinas.TheActsOfPenanceTheirSignsAndTheirObject
