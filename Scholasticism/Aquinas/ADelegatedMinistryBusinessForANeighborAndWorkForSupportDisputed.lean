import Scholasticism.Aquinas.WorksOfTheReligious
import Scholasticism.Aquinas.TheRelativePlaceOfObedienceAndTheGravityOfARegularFaultDisputed

namespace Aquinas.ADelegatedMinistryBusinessForANeighborAndWorkForSupportDisputed

/-- II-II.187.1, arg. 1. The objection cites texts on monastic discipleship, Jerome on mourning, and Leo on publicly preaching. Aquinas distinguishes what profession confers of itself from what it disqualifies the recipient from receiving. One commissioned monk refutes the purported disqualification. -/
theorem jurisdiction_not_received_by_profession_alone_can_be_received_by_a_person_who_has_professed
    {P : Type}
    (monk viaProfession commissioned authorized : P → Prop)
    (minister : P)
    (status : monk minister ∧ ¬ viaProfession minister)
    (appointment : commissioned minister)
    (delegation : ∀ p, commissioned p → authorized p) :
    monk minister ∧ ¬ viaProfession minister ∧ authorized minister := ⟨status.1,status.2,delegation _ appointment⟩

/-- II-II.187.1, ad 1. The reply does not infer authorization from holiness alone. It preserves the possibility that an authority competent to commission a public work grants it to a professed person. -/
theorem the_absence_of_authorization_from_the_monastic_state_itself_does_not_disqualify_the_monk_from_authorization
    {P : Type}
    (monk viaProfession commissioned authorized : P → Prop)
    (minister : P)
    (status : monk minister ∧ ¬ viaProfession minister)
    (appointment : commissioned minister)
    (delegation : ∀ p, commissioned p → authorized p) :
    monk minister ∧ ¬ viaProfession minister ∧ authorized minister := jurisdiction_not_received_by_profession_alone_can_be_received_by_a_person_who_has_professed monk viaProfession commissioned authorized minister status appointment delegation

/-- II-II.187.1, arg. 2. The decree cited through Gratian addresses penance and burial and the objector extends its restriction to teaching. The earlier result on jurisdiction gives a professed person with authority by commission. This defeats the reading that no professed person can ever hold such authority. -/
theorem a_commissioned_monk_supplies_a_counterexample_to_reading_the_canonical_restriction_as_an_absolute_exclusion
    {P : Type}
    (monk commissioned authorized : P → Prop)
    (minister : P)
    (profession : monk minister)
    (appointment : commissioned minister)
    (delegation : ∀ p, commissioned p → authorized p) :
    ∃ p, monk p ∧ authorized p := Aquinas.WorksOfTheReligious.profession_leaves_the_question_of_jurisdiction_to_a_further_authorization monk commissioned authorized minister profession appointment delegation

/-- II-II.187.1, ad 2. Under Aquinas’s reading, the legal qualification concerns assuming authority just because one is a monk. A particular lawful commission and a purported act of self-authorization have different standing even when their subject matter is the same. -/
theorem the_decree_read_as_excluding_usurpation_still_allows_a_commission_for_the_act_in_question
    {A : Type}
    (appointed usurped lawful : A → Prop)
    (delegated selfAppointed : A)
    (grant : appointed delegated)
    (presumption : usurped selfAppointed)
    (discipline : ∀ a, appointed a → lawful a)
    (boundary : ∀ a, usurped a → ¬ lawful a) :
    lawful delegated ∧ ¬ lawful selfAppointed := ⟨discipline _ grant,boundary _ presumption⟩

/-- II-II.187.1, arg. 3. Gregory’s statement about regular observance and ecclesiastical service is directed to an ordinary enduring cure. A commissioned work performed at one time does not occupy every time reserved by the community’s rule. -/
theorem the_incompatibility_of_ordinary_care_with_a_monastic_schedule_does_not_exclude_an_occasional_commission
    {T : Type}
    (assigned reserved : T → Prop)
    (visit office : T)
    (commission : assigned visit)
    (observance : reserved office)
    (schedule : ∀ t, reserved t → ¬ assigned t) :
    (∃ t, assigned t) ∧ ¬ (∀ t, assigned t) := ⟨⟨_,commission⟩,fun all => schedule _ observance (all _)⟩

/-- II-II.187.1, ad 3. The reply permits occasional service assigned by a superior who holds ordinary care. A model records both a time devoted to the assigned work and a time retained for the community’s observance. -/
theorem a_superiors_occasional_commission_can_leave_time_for_observance_under_the_monastic_rule
    {T : Type}
    (assigned reserved : T → Prop)
    (visit office : T)
    (commission : assigned visit)
    (observance : reserved office)
    (schedule : ∀ t, reserved t → ¬ assigned t) :
    (∃ t, assigned t) ∧ ¬ (∀ t, assigned t) := the_incompatibility_of_ordinary_care_with_a_monastic_schedule_does_not_exclude_an_occasional_commission assigned reserved visit office commission observance schedule

/-- II-II.187.1, s. c.. The counterargument adduces Gregory’s decree as transmitted in Gratian. Its subjects are priest-monks to whom ecclesiastical functions are allowed. A single subject with these attributes refutes a universal prohibition grounded merely in being a monk. -/
theorem the_decree_on_priest_monks_provides_an_instance_in_which_orders_and_monastic_profession_coexist
    {P : Type}
    (monk priest licensed : P → Prop)
    (minister : P)
    (recipient : monk minister ∧ priest minister)
    (decree : ∀ p, monk p → priest p → licensed p) :
    ∃ p, monk p ∧ priest p ∧ licensed p := ⟨_,recipient.1,recipient.2,decree _ recipient.1 recipient.2⟩

/-- II-II.187.2, arg. 1. Second Timothy 2 warns against becoming entangled in worldly business. Aquinas distinguishes gain as motive from a necessary charitable service. The mere temporal subject of two transactions leaves their moral classifications open. -/
theorem pauls_prohibition_of_entanglement_for_gain_does_not_exclude_an_action_for_a_neighbors_need
    {A : Type}
    (forGain charitable authorized moderate permitted : A → Prop)
    (investment service : A)
    (gain : forGain investment)
    (care : charitable service ∧ authorized service ∧ moderate service)
    (entanglement : ∀ a, forGain a → ¬ permitted a)
    (helpRule : ∀ a, charitable a → authorized a → moderate a → permitted a) :
    ¬ permitted investment ∧ permitted service := ⟨entanglement _ gain,helpRule _ care.1 care.2.1 care.2.2⟩

/-- II-II.187.2, ad 1. The reply excludes self-interested involvement and permits a charitable undertaking with the applicable conditions. An authorized and moderate action for a neighbor supplies the contrasting case. -/
theorem the_reason_excluding_cupidity_leaves_room_for_a_moderate_authorized_service_of_charity
    {A : Type}
    (forGain charitable authorized moderate permitted : A → Prop)
    (investment service : A)
    (gain : forGain investment)
    (care : charitable service ∧ authorized service ∧ moderate service)
    (entanglement : ∀ a, forGain a → ¬ permitted a)
    (helpRule : ∀ a, charitable a → authorized a → moderate a → permitted a) :
    ¬ permitted investment ∧ permitted service := pauls_prohibition_of_entanglement_for_gain_does_not_exclude_an_action_for_a_neighbors_need forGain charitable authorized moderate permitted investment service gain care entanglement helpRule

/-- II-II.187.2, arg. 2. The gloss on First Thessalonians 4 advises a person to attend to their own amendment. The objection presumes that involvement in another’s affairs as such is officious. The earlier account supplies a counterexample in charitable service. -/
theorem undertaking_someone_elses_business_because_of_need_can_supply_an_instance_of_charity_without_private_profit
    {A : Type}
    (need serves profit : A → Prop)
    (matter : A)
    (neighbor : need matter)
    (charity : ∀ a, need a → serves a)
    (intention : ¬ profit matter) :
    ∃ a, serves a ∧ ¬ profit a := Aquinas.WorksOfTheReligious.temporal_business_can_be_undertaken_for_a_neighbors_necessary_good need serves profit matter neighbor charity intention

/-- II-II.187.2, ad 2. Aquinas locates the distinction in the cause of taking up the affair. The result establishes the possibility of serving another’s need without seeking private profit. -/
theorem the_neighbors_necessity_gives_the_case_an_end_distinct_from_officious_interest
    {A : Type}
    (need serves profit : A → Prop)
    (matter : A)
    (neighbor : need matter)
    (charity : ∀ a, need a → serves a)
    (intention : ¬ profit matter) :
    ∃ a, serves a ∧ ¬ profit a := undertaking_someone_elses_business_because_of_need_can_supply_an_instance_of_charity_without_private_profit need serves profit matter neighbor charity intention

/-- II-II.187.2, arg. 3. Jerome’s warning about palaces and soft living is applied to every visit to court. Elisha’s offer in Second Kings 4 to intercede and John’s rebuke of Herod show why place alone cannot specify the agent’s purpose. -/
theorem one_royal_court_can_be_the_place_of_visits_ordered_to_different_ends
    {A S : Type}
    (place : A → S)
    (justified : A → Prop)
    (intercession display : A)
    (court : S)
    (elisha : place intercession = court ∧ justified intercession)
    (vanity : place display = court ∧ ¬ justified display) :
    place intercession = place display ∧ justified intercession ∧ ¬ justified display := ⟨elisha.1.trans vanity.1.symm,elisha.2,vanity.2⟩

/-- II-II.187.2, ad 3. The reply distinguishes seeking luxury or glory from interceding for another or giving counsel. Two visits can have the same destination and different grounds of approval. -/
theorem elishas_offer_to_speak_to_the_king_and_johns_rebuke_qualify_the_warning_about_the_royal_court
    {A S : Type}
    (place : A → S)
    (justified : A → Prop)
    (intercession display : A)
    (court : S)
    (elisha : place intercession = court ∧ justified intercession)
    (vanity : place display = court ∧ ¬ justified display) :
    place intercession = place display ∧ justified intercession ∧ ¬ justified display := one_royal_court_can_be_the_place_of_visits_ordered_to_different_ends place justified intercession display court elisha vanity

/-- II-II.187.2, s. c.. Romans 16 asks the community to help Phoebe in a matter where she needs it. The inference is existential and retains the condition of need. It does not make every private undertaking the duty of every religious person. -/
theorem pauls_recommendation_of_phoebe_supplies_a_particular_business_in_which_assistance_is_called_for
    {A : Type}
    (isHerBusiness needsHelp shouldAssist : A → Prop)
    (matter : A)
    (phoebe : isHerBusiness matter ∧ needsHelp matter)
    (apostle : ∀ a, isHerBusiness a → needsHelp a → shouldAssist a) :
    ∃ a, isHerBusiness a ∧ shouldAssist a := ⟨_,phoebe.1,apostle _ phoebe.1 phoebe.2⟩

/-- II-II.187.3, arg. 1. First Thessalonians commands manual work. Augustine objects to regarding intentional disobedience as holiness. Aquinas reads the natural precept as bearing on subsistence where a person has no other means. The earlier result applies to the two states under the same conditions. -/
theorem the_same_need_for_food_can_bind_a_religious_and_a_layperson_to_the_same_means_of_securing_it
    {P : Type}
    (lacks needs obliged : P → Prop)
    (religious layperson : P)
    (first : lacks religious ∧ needs religious)
    (second : lacks layperson ∧ needs layperson)
    (means : ∀ p, lacks p → needs p → obliged p) :
    obliged religious ∧ obliged layperson := Aquinas.WorksOfTheReligious.the_necessity_of_manual_labor_can_turn_on_the_absence_of_other_support lacks needs obliged religious layperson first second means

/-- II-II.187.3, ad 1. The reply cites the natural availability of human hands to supply necessities. The theological premise concerns the need to secure food and the available means, allowing the same conclusion for persons in different states. -/
theorem the_natural_requirement_of_subsistence_reaches_people_in_both_states_when_work_is_the_only_available_means
    {P : Type}
    (lacks needs obliged : P → Prop)
    (religious layperson : P)
    (first : lacks religious ∧ needs religious)
    (second : lacks layperson ∧ needs layperson)
    (means : ∀ p, lacks p → needs p → obliged p) :
    obliged religious ∧ obliged layperson := the_same_need_for_food_can_bind_a_religious_and_a_layperson_to_the_same_means_of_securing_it lacks needs obliged religious layperson first second means

/-- II-II.187.3, arg. 2. The gloss from Augustine answers monks who took Matthew 6 to forbid bodily work. To establish permission in that dispute does not establish an unconditional duty in a case in which support is available elsewhere. -/
theorem a_reply_to_those_who_deny_permission_to_work_does_not_establish_a_duty_to_work_in_every_circumstance
    {P : Type}
    (mayWork supported mustByThisGround : P → Prop)
    (worker : P)
    (permission : mayWork worker)
    (otherMeans : supported worker)
    (necessity : ∀ p, mustByThisGround p → ¬ supported p) :
    mayWork worker ∧ ¬ mustByThisGround worker := ⟨permission,fun h => necessity _ h otherMeans⟩

/-- II-II.187.3, ad 2. Aquinas retains the bodily sense of the work in Paul. The permitted action and the necessity attaching to it when other support is lacking are distinct practical judgments. -/
theorem augustines_defense_of_the_permission_to_work_leaves_open_the_case_of_support_from_another_source
    {P : Type}
    (mayWork supported mustByThisGround : P → Prop)
    (worker : P)
    (permission : mayWork worker)
    (otherMeans : supported worker)
    (necessity : ∀ p, mustByThisGround p → ¬ supported p) :
    mayWork worker ∧ ¬ mustByThisGround worker := a_reply_to_those_who_deny_permission_to_work_does_not_establish_a_duty_to_work_in_every_circumstance mayWork supported mustByThisGround worker permission otherMeans necessity

/-- II-II.187.3, arg. 3. Augustine asks whether all residents of the monastery must stop working whenever there is one inquirer. His example requires one speaker for many listeners. A second member’s remaining task refutes the inference from one discourse to an exemption for everyone. -/
theorem one_speaker_can_meet_the_needs_of_many_hearers_without_requiring_every_member_to_stop_other_work
    {P : Type}
    (owesTeaching otherWork freeForTeaching : P → Prop)
    (lecturer artisan : P)
    (publicOffice : owesTeaching lecturer)
    (assignment : ∀ p, owesTeaching p → freeForTeaching p)
    (workshop : otherWork artisan)
    (timetable : ∀ p, otherWork p → ¬ freeForTeaching p) :
    freeForTeaching lecturer ∧ ¬ (∀ p, freeForTeaching p) := ⟨assignment _ publicOffice,fun all => timetable _ workshop (all _)⟩

/-- II-II.187.3, ad 3. Aquinas distinguishes a public office of instruction from private reading or an occasional word to a few. The proof exhibits a division of labor. The merit or cost of prayer does not decide whether all the other members have been assigned this teaching. -/
theorem the_communitys_public_teacher_and_the_member_engaged_in_private_study_can_have_different_claims_on_working_time
    {P : Type}
    (owesTeaching otherWork freeForTeaching : P → Prop)
    (lecturer artisan : P)
    (publicOffice : owesTeaching lecturer)
    (assignment : ∀ p, owesTeaching p → freeForTeaching p)
    (workshop : otherWork artisan)
    (timetable : ∀ p, otherWork p → ¬ freeForTeaching p) :
    freeForTeaching lecturer ∧ ¬ (∀ p, freeForTeaching p) := one_speaker_can_meet_the_needs_of_many_hearers_without_requiring_every_member_to_stop_other_work owesTeaching otherWork freeForTeaching lecturer artisan publicOffice assignment workshop timetable

/-- II-II.187.3, arg. 4. The gloss on Luke 12 describes selling and then working to support oneself or give alms. Aquinas distinguishes the case in which almsgiving is actually obligatory. When work is indispensable for two required ends the work is required, while possessing another provision removes this particular necessity. -/
theorem whether_work_is_required_for_alms_depends_on_an_obligation_to_give_and_the_means_available
    {C : Type}
    (mustGive hasOther mustWork : C → Prop)
    (urgent supplied : C)
    (need : mustGive urgent ∧ ¬ hasOther urgent)
    (resources : hasOther supplied)
    (means : ∀ c, mustWork c ↔ mustGive c ∧ ¬ hasOther c) :
    mustWork urgent ∧ ¬ mustWork supplied := ⟨(means _).2 need,fun h => ((means _).1 h).2 resources⟩

/-- II-II.187.3, ad 4. The reply qualifies the reading of the gloss both by the obligation to give in the case at hand and by the lack of other means. The proof exhibits a second case without that ground of necessity. -/
theorem the_gloss_on_luke_can_be_applied_to_cases_where_an_obligatory_gift_has_no_other_available_means
    {C : Type}
    (mustGive hasOther mustWork : C → Prop)
    (urgent supplied : C)
    (need : mustGive urgent ∧ ¬ hasOther urgent)
    (resources : hasOther supplied)
    (means : ∀ c, mustWork c ↔ mustGive c ∧ ¬ hasOther c) :
    mustWork urgent ∧ ¬ mustWork supplied := whether_work_is_required_for_alms_depends_on_an_obligation_to_give_and_the_means_available mustGive hasOther mustWork urgent supplied need resources means

/-- II-II.187.3, arg. 5. First Corinthians 4 reports the apostles at work. First Corinthians 9 distinguishes Paul’s ability to claim support from his decision to waive it. Taken together the examples distinguish work through necessity from work for an additional apostolic purpose. -/
theorem pauls_manual_work_on_one_occasion_may_avoid_a_burden_even_when_support_could_rightfully_be_received
    {A : Type}
    (works hasRight waives avoidsBurden : A → Prop)
    (occasion : A)
    (labor : works occasion)
    (support : hasRight occasion ∧ waives occasion)
    (rationale : ∀ a, hasRight a → waives a → avoidsBurden a) :
    works occasion ∧ hasRight occasion ∧ avoidsBurden occasion := ⟨labor,support.1,rationale _ support.1 support.2⟩

/-- II-II.187.3, ad 5. Aquinas names avoiding a pretext for false apostles, preventing a burden, and furnishing an example. The proof takes Paul’s renunciation of a right as an instance in which necessity of subsistence alone does not explain the action. -/
theorem pauls_waiver_of_support_can_serve_a_preaching_purpose_beyond_earning_food_that_he_could_obtain_no_other_way
    {A : Type}
    (works hasRight waives avoidsBurden : A → Prop)
    (occasion : A)
    (labor : works occasion)
    (support : hasRight occasion ∧ waives occasion)
    (rationale : ∀ a, hasRight a → waives a → avoidsBurden a) :
    works occasion ∧ hasRight occasion ∧ avoidsBurden occasion := pauls_manual_work_on_one_occasion_may_avoid_a_burden_even_when_support_could_rightfully_be_received works hasRight waives avoidsBurden occasion labor support rationale

/-- II-II.187.3, s. c.. The counterargument construes brother in the broad Christian sense, comparing First Corinthians 7. The same conditional precept consequently addresses a religious person and a lay Christian. Its scope does not establish an additional obligation peculiar to profession. -/
theorem the_address_to_every_brother_in_second_thessalonians_does_not_restrict_the_recipient_to_the_religious_state
    {P : Type}
    (brother addressed : P → Prop)
    (monk layperson : P)
    (first : brother monk)
    (second : brother layperson)
    (letter : ∀ p, brother p → addressed p) :
    addressed monk ∧ addressed layperson := ⟨letter _ first,letter _ second⟩

end Aquinas.ADelegatedMinistryBusinessForANeighborAndWorkForSupportDisputed
