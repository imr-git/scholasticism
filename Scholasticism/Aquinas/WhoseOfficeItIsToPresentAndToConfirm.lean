import Scholasticism.Aquinas.TheIncreaseOfGraceAndFreedomOfProfession

namespace Aquinas.WhoseOfficeItIsToPresentAndToConfirm

/-- III.72.10, arg. 1. The objector understands holding the recipient as physical assistance. The inference needs the premise that inability to stand is necessary for such presentation to have a purpose. -/
theorem an_adult_who_can_stand_refutes_sponsorship_only_if_its_purpose_is_exclusively_bodily_support
    {P : Type}
    (adult : P)
    (stands needsPresentation : P → Prop)
    (bodily : stands adult)
    (assumption : ∀ p, needsPresentation p → ¬ stands p) :
    ¬ needsPresentation adult := fun h => assumption _ h bodily

/-- III.72.10, ad 1. A physically mature recipient can still be beginning in respect of the capacity for which a sponsor gives assistance. -/
theorem bodily_maturity_leaves_open_a_need_for_instruction_in_the_new_spiritual_office
    {P : Type}
    (adult : P)
    (bodilyMature spirituallyBeginning needsGuidance : P → Prop)
    (ages : bodilyMature adult ∧ spirituallyBeginning adult)
    (formation : ∀ p, spirituallyBeginning p → needsGuidance p) :
    needsGuidance adult ∧ ¬ (∀ p, bodilyMature p → ¬ needsGuidance p) := ⟨formation _ ages.2,fun h => h _ ages.1 (formation _ ages.2)⟩

/-- III.72.10, arg. 2. The objection invokes church membership through baptism and the access granted members. It construes presentation as an authorization for access. -/
theorem free_access_to_the_bishop_would_eliminate_a_sponsor_only_if_introduction_were_required_solely_to_gain_access
    {P : Type}
    (recipient : P)
    (member access requiresSponsor : P → Prop)
    (baptism : member recipient)
    (right : ∀ p, member p → access p)
    (reading : ∀ p, access p → ¬ requiresSponsor p) :
    ¬ requiresSponsor recipient := reading _ (right _ baptism)

/-- III.72.10, ad 2. The baptized candidate is already a member. Aquinas asks that the sponsor have already received confirmation, so belonging alone cannot qualify a person to present another. -/
theorem church_membership_and_prior_confirmation_identify_different_qualifications_for_presentation
    {P : Type}
    (candidate : P)
    (member confirmed mayPresent : P → Prop)
    (entry : member candidate)
    (before : ¬ confirmed candidate)
    (rule : ∀ p, mayPresent p → confirmed p) :
    (member candidate ∧ ¬ mayPresent candidate) ∧ ¬ (∀ p, member p → mayPresent p) := by
  have excluded : ¬ mayPresent candidate := fun h => before (rule _ h)
  exact ⟨⟨entry,excluded⟩,fun h => excluded (h _ entry)⟩

/-- III.72.10, arg. 3. Proverbs 31 asks who will find a strong woman. The exclusion of a female sponsor requires a much stronger negative premise than the interrogative itself supplies. -/
theorem the_gender_objection_treats_a_proverbial_question_as_excluding_the_needed_strength_in_a_woman
    {P : Type}
    (woman : P)
    (steadfast mayPresent : P → Prop)
    (negativeReading : ¬ steadfast woman)
    (need : ∀ p, mayPresent p → steadfast p) :
    ¬ mayPresent woman := fun h => negativeReading (need _ h)

/-- III.72.10, ad 3. Aquinas applies Pauline equality in Christ to the particular office of presenting another. Given a common qualification for this office, either sponsor qualifies under the same rule. -/
theorem sharing_the_relevant_qualification_entails_equal_eligibility_for_male_and_female_sponsors
    {P : Type}
    (male female : P)
    (meetsCondition mayPresent : P → Prop)
    (shared : meetsCondition male ∧ meetsCondition female)
    (sufficiency : ∀ p, meetsCondition p → mayPresent p) :
    mayPresent male ∧ mayPresent female := ⟨sufficiency _ shared.1,sufficiency _ shared.2⟩

/-- III.72.10, s. c.. The canon takes receiving another’s child from the font or holding that child at confirmation as alternative grounds of a kinship relation. Aquinas invokes the latter practice. A conditional canon alone does not assert that every recipient actually had a sponsor. -/
theorem a_canonical_rule_about_spiritual_kinship_presupposes_holding_another_at_confirmation_as_a_recognized_relation
    {P : Type}
    (sponsor child : P)
    (holds receives kin : P → P → Prop)
    (occasion : holds sponsor child)
    (canon : ∀ a b, receives a b ∨ holds a b → kin a b) :
    holds sponsor child ∧ kin sponsor child := ⟨occasion,canon _ _ (Or.inr occasion)⟩

/-- III.72.11, arg. 1. III.72.11 quotes the already baptized form also present in Lombard. Gregory IV.26 names those yet to be baptized. The two test cases preserve where the recipient-stage conditions part ways under the shared absence of a bishop. -/
theorem the_gregorian_concession_as_quoted_by_the_objector_and_its_epistolary_wording_cover_different_recipient_stages
    {C : Type}
    (waiting baptizedCase : C)
    (absent awaits already epistle quotation : C → Prop)
    (first : absent waiting ∧ awaits waiting)
    (second : absent baptizedCase ∧ already baptizedCase)
    (stages : ∀ c, awaits c → ¬ already c)
    (oneText : ∀ c, epistle c ↔ (absent c ∧ awaits c))
    (otherText : ∀ c, quotation c ↔ (absent c ∧ already c)) :
    (epistle waiting ∧ ¬ quotation waiting) ∧ (quotation baptizedCase ∧ ¬ epistle baptizedCase) := Lombard.the_recipient_still_to_be_baptized_and_the_recipient_already_baptized_are_different_conditions_in_the_two_texts_of_gregory waiting baptizedCase absent awaits already epistle quotation first second stages oneText otherText

/-- III.72.11, ad 1. Aquinas invokes the pope’s fullness of authority and construes the permission as lasting while the scandal is removed. Lombard calls it a single concession to settle the scandal. Several occasions can fall under one grant without yielding ordinary authorization for all occasions. -/
theorem a_single_grant_under_papal_authority_can_continue_while_the_distress_lasts_without_a_general_transfer_of_office
    {C G : Type}
    (first second usual : C)
    (grant : G)
    (distress absent permitted available : C → Prop)
    (covers : G → C → Prop)
    (distinct : first ≠ second)
    (firstNeed : distress first ∧ absent first)
    (secondNeed : distress second ∧ absent second)
    (scope : ∀ c, distress c → absent c → covers grant c)
    (delegated : ∀ c, covers grant c → permitted c)
    (ordinary : available usual)
    (normal : ∀ c, available c → ¬ permitted c) :
    (covers grant first ∧ covers grant second ∧ permitted first ∧ permitted second) ∧ ¬ (∀ c, permitted c) ∧ ¬ (∀ x y, covers grant x → covers grant y → x = y) := Lombard.one_concession_for_the_distress_can_extend_to_several_occasions_without_creating_an_ordinary_presbyteral_office first second usual grant distress absent permitted available covers distinct firstNeed secondNeed scope delegated ordinary normal

/-- III.72.11, arg. 2. The objector compares remission of guilt and punishment and the minister available in emergency baptism. It needs a transfer: a sacrament with a lesser effect on this scale cannot require a higher office. -/
theorem greater_remission_in_baptism_sets_a_limit_on_ministerial_restrictions_only_under_a_single_ranking_of_rites
    {R : Type}
    (baptism confirmation : R)
    (priestMay : R → Prop)
    (strongerForRemission : R → R → Prop)
    (measure : strongerForRemission baptism confirmation)
    (minister : priestMay baptism)
    (transfer : ∀ x y, strongerForRemission x y → priestMay x → priestMay y) :
    priestMay confirmation := transfer _ _ measure minister

/-- III.72.11, ad 2. Aquinas compares generation from nonbeing with growth from an imperfect state. The opposed comparisons already proved from Lombard IV.7 c.4 show why ranking by remission cannot decide the office appropriate to progress in good. -/
theorem the_ranking_for_removing_evil_does_not_control_the_ranking_for_progress_in_good
    {R : Type}
    (baptism confirmation : R)
    (strength remission : R → Nat)
    (growth : strength baptism < strength confirmation)
    (pardon : remission confirmation < remission baptism) :
    ¬ (∀ x y, strength x < strength y → remission x < remission y) := Lombard.superiority_for_strengthening_is_compatible_with_baptisms_priority_for_remission baptism confirmation strength remission growth pardon

/-- III.72.11, arg. 3. The objector associates the crown with particular reason and the forehead with imagination. Its licensing inference needs a downward-closure premise about the office. The anatomical claims occur as historical assumptions. -/
theorem the_physicians_ordering_of_sites_would_govern_the_minister_only_if_every_lesser_site_were_included_in_his_competence
    {S : Type}
    (crown forehead : S)
    (higher : S → S → Prop)
    (priestMay : S → Prop)
    (hierarchy : higher crown forehead)
    (usage : priestMay crown)
    (closure : ∀ x y, higher x y → priestMay x → priestMay y) :
    priestMay forehead := closure _ _ hierarchy usage

/-- III.72.11, ad 3. Rabanus distinguishes consecrating a dwelling from the sevenfold fullness of holiness, knowledge and virtue. Aquinas assigns the latter sign to the bishop on the scale of effects. The earlier account of the two sites supplies their distinction. -/
theorem greater_completeness_of_the_signified_effect_can_ground_reservation_independently_of_the_rank_assigned_to_the_bodily_site
    {R S : Type}
    (initial completion : R)
    (crown forehead : S)
    (site : R → S)
    (dedication fullness reserved : R → Prop)
    (first : site initial = crown)
    (second : site completion = forehead)
    (apart : crown ≠ forehead)
    (initialGift : dedication initial)
    (perfecting : fullness completion)
    (office : ∀ r, fullness r → reserved r) :
    (dedication initial ∧ reserved completion) ∧ initial ≠ completion := by
  have sites := Aquinas.TheIncreaseOfGraceAndFreedomOfProfession.rabanus_identifies_two_sites_and_assigns_the_two_anointings_to_distinct_offices initial completion crown forehead site first second apart
  exact ⟨⟨initialGift,office _ perfecting⟩,sites.2⟩

/-- III.72.11, s. c.. The letter transmitted under Eusebius moves from apostolic performance to those who occupy the apostles’ place. Its immediate context includes those coming from heresy. Aquinas and Lombard apply the statement to the office of confirmation. -/
theorem the_decretals_argument_about_succession_gives_an_office_condition_for_the_valid_imposition_of_hands
    {P : Type}
    (minister : P)
    (actsValidly successor bishop : P → Prop)
    (reservation : ∀ p, actsValidly p → successor p)
    (office : ∀ p, successor p → bishop p)
    (outside : ¬ bishop minister) :
    ¬ actsValidly minister := fun h => outside (office _ (reservation _ h))

/-- III.72.12, arg. 1. The objection invokes Easter and Pentecost as times for baptism. The transfer to confirmation requires a further rule relating the two observances. -/
theorem the_parallel_with_the_baptismal_vigils_prescribes_a_fixed_time_only_if_the_calendar_transfers_with_the_degree_of_necessity
    {R : Type}
    (baptism confirmation : R)
    (fixedTime : R → Prop)
    (moreNecessary : R → R → Prop)
    (greater : moreNecessary baptism confirmation)
    (vigils : fixedTime baptism)
    (transfer : ∀ x y, moreNecessary x y → fixedTime x → fixedTime y) :
    fixedTime confirmation := transfer _ _ greater vigils

/-- III.72.12, ad 1. Aquinas preserves the connection of solemn baptism and confirmation while explaining deferral in ordinary practice by ministerial availability. Temporal separation need not remove the common ceremonial preference. -/
theorem a_shared_solemn_calendar_leaves_other_dates_available_when_the_bishop_is_absent
    {D : Type}
    (vigil later : D)
    (solemn bishopPresent canConfer : D → Prop)
    (preferred : solemn vigil)
    (absent : ¬ bishopPresent vigil)
    (arrival : bishopPresent later)
    (necessaryMinister : ∀ d, canConfer d → bishopPresent d)
    (opportunity : ∀ d, bishopPresent d → canConfer d) :
    (solemn vigil ∧ ¬ canConfer vigil) ∧ canConfer later := ⟨⟨preferred,fun h => absent (necessaryMinister _ h)⟩,opportunity _ arrival⟩

/-- III.72.12, arg. 2. The objection compares the devotion of ministers and recipients in two rites. To exclude a different fasting rule it must treat devotion as the only criterion. -/
theorem equal_devotion_would_yield_identical_fasting_rules_only_if_devotion_alone_determined_the_discipline
    {R : Type}
    (washing sealing : R)
    (requiresFast : R → Prop)
    (baptism : ¬ requiresFast washing)
    (unqualified : requiresFast sealing → requiresFast washing) :
    ¬ requiresFast sealing := fun h => baptism (unqualified h)

/-- III.72.12, ad 2. The canons distinguish the normal fast and urgent cases. Lombard IV.7 c.4 places the condition on both minister and recipient. Aquinas adds the pastoral reason of the numbers to be reached by one bishop. The reconstruction tests a conforming celebration in which one party could not fast. -/
theorem ordinary_fasting_for_both_parties_and_a_necessity_exception_leave_room_for_the_sick_and_those_at_risk
    {C : Type}
    (urgent : C)
    (ministerFasts recipientFasts necessary withinRule : C → Prop)
    (rule : ∀ c, withinRule c → (necessary c ∨ (ministerFasts c ∧ recipientFasts c)))
    (caseGiven : withinRule urgent)
    (impediment : ¬ ministerFasts urgent ∨ ¬ recipientFasts urgent) :
    necessary urgent ∧ (∀ c, withinRule c → ¬ necessary c → ministerFasts c ∧ recipientFasts c) := by
  have two := Lombard.the_ordinary_fast_concerns_both_parties_and_a_failure_of_either_requires_necessity_under_this_rule ministerFasts recipientFasts necessary withinRule rule
  exact ⟨two.2 _ caseGiven impediment,two.1⟩

/-- III.72.12, arg. 3. If the sole criterion were the feast displaying the gift signified, Acts 2 would select Pentecost. The reply adds a criterion concerning timely distribution for baptism. -/
theorem the_pentecost_argument_selects_a_blessing_date_by_the_event_signified_by_chrism
    {D : Type}
    (pentecost supper : D)
    (feastOfGift chosen : D → Prop)
    (event : feastOfGift pentecost)
    (priority : ∀ d, feastOfGift d → chosen d)
    (uniqueness : ∀ x y, chosen x → chosen y → x = y)
    (different : supper ≠ pentecost) :
    chosen pentecost ∧ ¬ chosen supper := ⟨priority _ event,fun h => different (uniqueness _ _ h (priority _ event))⟩

/-- III.72.12, ad 3. Aquinas attributes broad permission to the canon he cites under Martin. He gives two reasons for the preferred date, readiness for the Easter vigil and its association with the Eucharist. General permission and a reason for preference can hold together. -/
theorem a_day_may_be_preferred_for_the_blessing_although_the_permission_to_bless_extends_to_other_days
    {D : Type}
    (supper pentecost : D)
    (allowed reachesParishes commemoratesSupper fitting : D → Prop)
    (permission : ∀ d, allowed d)
    (transport : reachesParishes supper)
    (institution : commemoratesSupper supper)
    (reasons : ∀ d, reachesParishes d → commemoratesSupper d → fitting d)
    (distinct : supper ≠ pentecost) :
    (allowed supper ∧ fitting supper) ∧ allowed pentecost ∧ ¬ (∀ d, allowed d → d = supper) := ⟨⟨permission _,reasons _ transport institution⟩,permission _,fun h => distinct (h _ (permission pentecost)).symm⟩

/-- III.72.12, s. c.. An established observance supplies Aquinas with an instance. The reasoning requires the distinct theological premise about the Spirit’s governance of ecclesial prescriptions. -/
theorem the_appeal_to_church_practice_infers_fitness_through_the_premise_of_guidance
    {R : Type}
    (custom : R)
    (observed guided fitting : R → Prop)
    (practice : observed custom)
    (governance : ∀ r, observed r → guided r)
    (wisdom : ∀ r, guided r → fitting r) :
    guided custom ∧ fitting custom := ⟨governance _ practice,wisdom _ (governance _ practice)⟩

end Aquinas.WhoseOfficeItIsToPresentAndToConfirm
