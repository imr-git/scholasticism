import Scholasticism.Aquinas.WitnessesToGloryAndTheTwoVoices
import Scholasticism.Aquinas.TheRealDoveAndTheVoiceOfTheFather
import Scholasticism.Aquinas.NewActsOfGraceAndTheRecipientOfAMission

namespace Aquinas.Prima

/-- ST I. 43.7, arg. 1 The Son’s assumed form. -/
theorem the_sons_inferiority_under_the_servant_form_excludes_a_visible_mission_of_the_spirit_only_if_the_sons_case_is_universal
    (Person : Type)
    (son spirit : Person)
    (visiblySent calledLess : Person → Prop)
    (caseData : visiblySent son ∧ calledLess son)
    (silence : ¬ calledLess spirit)
    (generalization : ∀ p, visiblySent p → calledLess p)
    : (visiblySent son ∧ ¬ visiblySent spirit) ∧ son ≠ spirit := ⟨⟨caseData.1,fun s => silence (generalization _ s)⟩,fun e => silence (e ▸ caseData.2)⟩

/-- ST I. 43.7, arg. 2 Assumption or mere signification. -/
theorem the_dilemma_about_sacramental_signs_turns_on_whether_signification_alone_suffices
    (Kind : Type)
    (dove legalFigure : Kind)
    (signifies assumed mission : Kind → Prop)
    (signs : signifies dove ∧ signifies legalFigure)
    (noUnion : ¬ assumed dove)
    : ((∀ x, signifies x → mission x) → mission dove ∧ mission legalFigure) ∧ ((∀ x, mission x → assumed x) → ¬ mission dove) := ⟨fun h => ⟨h _ signs.1,h _ signs.2⟩,fun h m => noUnion (h _ m)⟩

/-- ST I. 43.7, arg. 3 The common authorship of a creature. -/
theorem reading_a_common_effect_as_the_complete_measure_of_personal_signification_excludes_a_special_referent
    (Person : Type)
    (father spirit : Person)
    (makesSign speciallyIndicated : Person → Prop)
    (common : makesSign father ∧ makesSign spirit)
    (exhaustive : ∀ p, speciallyIndicated p ↔ makesSign p)
    : (speciallyIndicated father ∧ speciallyIndicated spirit) ∧ ¬ (speciallyIndicated spirit ∧ ¬ speciallyIndicated father) := by
  have f := (exhaustive _).2 common.1
  exact ⟨⟨f,(exhaustive _).2 common.2⟩,fun special => special.2 f⟩

/-- ST I. 43.7, arg. 4 Why a rational creature. -/
theorem requiring_the_dignity_of_the_assumed_human_nature_would_exclude_a_bird_as_sign
    (Kind : Type)
    (human dove : Kind)
    (rational usedInMission : Kind → Prop)
    (incarnation : rational human ∧ usedInMission human)
    (bird : ¬ rational dove)
    (analogy : ∀ k, usedInMission k → rational k)
    : (usedInMission human ∧ ¬ usedInMission dove) ∧ human ≠ dove := ⟨⟨incarnation.2,fun h => bird (analogy _ h)⟩,fun e => bird (e ▸ incarnation.1)⟩

/-- ST I. 43.7, arg. 5 Angelic ministry. -/
theorem the_minister_who_forms_an_appearance_is_the_one_sent_only_if_the_sign_always_names_its_maker
    (Person Kind : Type)
    (angel spirit : Person)
    (appearance : Kind)
    (minister referent : Kind → Person)
    (making : minister appearance = angel)
    (transfer : ∀ s, referent s = minister s)
    (distinct : angel ≠ spirit)
    : referent appearance = angel ∧ referent appearance ≠ spirit := by
  have id := (transfer appearance).trans making
  exact ⟨id,fun e => distinct (id.symm.trans e)⟩

/-- ST I. 43.7, arg. 6 Does every inward gift need an outward sign. -/
theorem a_visible_manifestation_of_an_inward_gift_does_not_by_that_description_manifest_every_inward_gift
    (Person : Type)
    (ancient : Person)
    (outward inward : Person → Prop)
    (purpose : ∀ p, outward p → inward p)
    (caseData : inward ancient ∧ ¬ outward ancient)
    : (∀ p, ¬ inward p → ¬ outward p) ∧ ¬ (∀ p, inward p → outward p) := ⟨fun p n s => n (purpose p s),fun allCases => caseData.2 (allCases _ caseData.1)⟩

/-- ST I. 43.7, s. c. The dove at the baptism. -/
theorem the_doves_descent_supplies_a_visible_sign_at_the_recipient_without_requiring_spatial_arrival_of_the_spirit
    (Person Kind : Type)
    (christ : Person)
    (dove : Kind)
    (movesTo signifiesInwardGift : Kind → Person → Prop)
    (present arrives : Person → Prop)
    (descent : movesTo dove christ)
    (designation : signifiesInwardGift dove christ)
    (ubiquity : ∀ p, present p)
    (localMotion : ∀ p, arrives p → ¬ present p)
    : (∃ s, movesTo s christ ∧ signifiesInwardGift s christ) ∧ ¬ arrives christ := by
  have caseData := Lombard.the_doves_or_tongues_temporal_arrival_can_signify_inward_gift_without_spatial_arrival_of_the_spirit christ dove movesTo signifiesInwardGift present arrives descent designation ubiquity localMotion
  exact ⟨⟨dove,caseData.1⟩,caseData.2⟩

/-- ST I. 43.7, co. A fitting means of learning. -/
theorem a_sensible_sign_can_teach_an_invisible_mission_to_a_learner_who_begins_with_perception
    (Person Kind : Type)
    (learner : Person)
    (sign : Kind)
    (perceives : Person → Kind → Prop)
    (signifiesMission : Kind → Prop)
    (accessible : Person → Prop)
    (sensation : perceives learner sign)
    (designation : signifiesMission sign)
    (learning : ∀ p s, perceives p s → signifiesMission s → accessible p)
    : accessible learner ∧ (∃ s, perceives learner s ∧ signifiesMission s) := ⟨learning _ _ sensation designation,⟨sign,sensation,designation⟩⟩

/-- ST I. 43.7, co. Author and indication of sanctification. -/
theorem the_order_of_origin_assigns_distinct_signifying_offices_to_the_son_and_spirit
    (Person : Type)
    (son spirit : Person)
    (asLove principleOfLove shownAsGift shownAsAuthor : Person → Prop)
    (origins : principleOfLove son ∧ asLove spirit)
    (author : ∀ p, principleOfLove p → shownAsAuthor p)
    (gift : ∀ p, asLove p → shownAsGift p)
    : shownAsAuthor son ∧ shownAsGift spirit := ⟨author _ origins.1,gift _ origins.2⟩

/-- ST I. 43.7, ad 1 The human predicate and the dove’s predicate. -/
theorem predication_from_the_assumed_human_nature_and_predication_from_a_bodily_sign_obey_different_rules
    (Person Kind : Type)
    (son spirit : Person)
    (human dove : Kind)
    (appearsThrough unites : Person → Kind → Prop)
    (createdLower : Kind → Prop)
    (carriesInferiority : Person → Kind → Prop)
    (cases : unites son human ∧ appearsThrough spirit dove ∧ ¬ unites spirit dove)
    (lower : createdLower human ∧ createdLower dove)
    (predication : ∀ p k, carriesInferiority p k ↔ unites p k ∧ createdLower k)
    : (carriesInferiority son human ∧ ¬ carriesInferiority spirit dove) ∧ ¬ (∀ p k, appearsThrough p k → createdLower k → carriesInferiority p k) := by
  have no := fun c => cases.2.2 ((predication _ _).1 c).1
  exact ⟨⟨(predication _ _).2 ⟨cases.1,lower.1⟩,no⟩,fun rule => no (rule _ _ cases.2.1 lower.2)⟩

/-- ST I. 43.7, ad 2 The lamb in a vision, the rock and the dove. -/
theorem a_publicly_visible_form_made_for_the_occasion_differs_from_a_prophetic_image_and_a_preexisting_sacramental_object
    (Kind : Type)
    (lamb rock dove : Kind)
    (corporeal madeForOccasion signifies : Kind → Prop)
    (specialSign : Kind → Prop)
    (vision : ¬ corporeal lamb)
    (prior : ¬ madeForOccasion rock)
    (witness : corporeal dove ∧ madeForOccasion dove ∧ signifies dove)
    (criterion : ∀ s, specialSign s ↔ corporeal s ∧ madeForOccasion s ∧ signifies s)
    : specialSign dove ∧ ¬ specialSign lamb ∧ ¬ specialSign rock := ⟨(criterion _).2 witness,fun h => vision ((criterion _).1 h).1,fun h => prior ((criterion _).1 h).2.1⟩

/-- ST I. 43.7, ad 2 The qualification after Aquinas’s quotation. -/
theorem augustines_two_possible_readings_of_the_fire_leave_the_bodily_descent_of_the_dove_fixed
    (Person Kind : Type)
    (outwardReading inwardReading : Person)
    (dove fire : Kind)
    (appeared bodySight : Person → Kind → Prop)
    (doveText : bodySight outwardReading dove ∧ bodySight inwardReading dove)
    (readings : appeared outwardReading fire ∧ appeared inwardReading fire)
    (bodily : bodySight outwardReading fire)
    (inward : ¬ bodySight inwardReading fire)
    : (bodySight outwardReading dove ∧ bodySight inwardReading dove ∧ outwardReading ≠ inwardReading) ∧ (¬ (∀ r, appeared r fire → bodySight r fire) ∧ ¬ (∀ r, appeared r fire → ¬ bodySight r fire)) := by
  have witnesses := Lombard.the_language_of_appearance_in_acts_leaves_open_a_question_that_lukes_bodily_description_of_the_dove_settles outwardReading inwardReading dove fire appeared bodySight doveText readings bodily inward
  exact ⟨⟨doveText.1,doveText.2,witnesses.2.2.1⟩,witnesses.2.2.2,fun universal => universal _ readings.1 bodily⟩

/-- ST I. 43.7, ad 3 Making a sign and being its referent. -/
theorem the_same_three_makers_can_assign_different_personal_referents_to_their_signs
    (Person Kind : Type)
    (son spirit : Person)
    (first second : Kind)
    (makes : Person → Kind → Prop)
    (designates : Kind → Person)
    (common : ∀ p, makes p first ↔ makes p second)
    (names : designates first = son ∧ designates second = spirit)
    (distinction : son ≠ spirit)
    : (∀ p, makes p first ↔ makes p second) ∧ designates first ≠ designates second := ⟨common,fun same => distinction (names.1.symm.trans (same.trans names.2))⟩

/-- ST I. 43.7, ad 4 The duration of a sign. -/
theorem the_duration_and_rational_agency_needed_for_personal_action_need_not_belong_to_a_sign_with_a_finished_office
    (Kind : Type)
    (human dove : Kind)
    (rational canAct indicates endures personallyAssumed : Kind → Prop)
    (author : canAct human)
    (agency : ∀ n, canAct n → rational n)
    (sign : indicates dove ∧ ¬ rational dove)
    (completed : ¬ endures dove ∧ ¬ personallyAssumed dove)
    : (rational human ∧ indicates dove ∧ ¬ canAct dove) ∧ ¬ (∀ n, indicates n → endures n ∨ personallyAssumed n) := by
  exact ⟨⟨agency _ author,sign.1,fun h => sign.2 (agency _ h)⟩,fun rule => (rule _ sign.1).elim completed.1 completed.2⟩

/-- ST I. 43.7, ad 5 Two roles in one appearance. -/
theorem what_an_angel_makes_as_a_minister_can_signify_the_spirit_as_the_one_sent
    (Person Kind : Type)
    (angel spirit : Person)
    (sign : Kind)
    (minister referent : Kind → Person)
    (isSentIn : Person → Kind → Prop)
    (work : minister sign = angel)
    (meaning : referent sign = spirit)
    (distinction : angel ≠ spirit)
    (criterion : ∀ p k, isSentIn p k ↔ p = referent k)
    : (isSentIn spirit sign ∧ ¬ isSentIn angel sign) ∧ minister sign ≠ referent sign := by
  have no := fun h => distinction (((criterion _ _).1 h).trans meaning)
  exact ⟨⟨(criterion _ _).2 meaning.symm,no⟩,fun eq => distinction (work.symm.trans (eq.trans meaning))⟩

/-- ST I. 43.7, ad 2 What changes between Aquinas’s two treatments of the dove. -/
theorem the_bodily_reality_of_a_visible_sign_and_the_natural_reality_of_a_bird_separate_two_accounts_of_the_baptism
    (Kind Person : Type)
    (dove likeness : Kind)
    (truth : Person)
    (intended : Person → Prop)
    (denotes : Kind → Person → Prop)
    (bird visible : Kind → Prop)
    (included : intended truth)
    (actual : bird dove)
    (appearance : ¬ bird likeness)
    (meaning : ∀ s, denotes s truth ↔ bird s)
    (bodily : visible dove ∧ visible likeness)
    : ((visible dove ∧ visible likeness) ∧ (denotes dove truth ∧ ¬ denotes likeness truth)) ∧ ¬ (∀ x, intended x → denotes likeness x) := by
  have later := Aquinas.TheRealDoveAndTheVoiceOfTheFather.a_real_bird_contributes_a_signification_that_a_mere_appearance_would_lack dove likeness truth intended denotes bird included actual appearance meaning
  exact ⟨⟨bodily,later.1⟩,later.2⟩

/-- ST I. 43.7, ad 6 A sign for the founding of the Church. -/
theorem the_ecclesial_purpose_of_a_visible_manifestation_allows_a_prior_hidden_gift
    (Kind : Type)
    (conception baptism : Kind)
    (inwardBeginning signForChurch : Kind → Prop)
    (makesKnown : Kind → Kind → Prop)
    (first : inwardBeginning conception ∧ ¬ signForChurch conception)
    (later : signForChurch baptism ∧ ¬ inwardBeginning baptism)
    (reference : makesKnown baptism conception)
    : (conception ≠ baptism ∧ makesKnown baptism conception) ∧ (¬ (∀ t, inwardBeginning t → signForChurch t) ∧ ¬ (∀ t, signForChurch t → inwardBeginning t)) := ⟨⟨fun e => later.2 (e ▸ first.1),reference⟩,⟨fun law => first.2 (law _ first.1),fun law => later.2 (law _ later.1)⟩⟩

/-- ST I. 43.7, ad 6 Regeneration at the Jordan and teaching on the mountain. -/
theorem the_baptismal_dove_and_the_bright_cloud_point_to_distinct_offices_of_the_same_christ
    (Kind Person : Type)
    (jordan mountain : Kind)
    (source form : Kind → Person)
    (dove cloud : Person)
    (manifestsTrinity regeneration teaching : Kind → Prop)
    (same : source jordan = source mountain)
    (shapes : form jordan = dove ∧ form mountain = cloud)
    (separate : dove ≠ cloud)
    (witnesses : manifestsTrinity jordan ∧ manifestsTrinity mountain)
    (readings : regeneration jordan ∧ teaching mountain)
    : (source jordan = source mountain ∧ form jordan ≠ form mountain) ∧ (regeneration jordan ∧ teaching mountain) := by
  have contrast := Aquinas.WitnessesToGloryAndTheTwoVoices.the_dove_and_the_bright_cloud_can_signify_the_same_spirit_by_forms_suited_to_different_gifts jordan mountain source form dove cloud manifestsTrinity same shapes.1 shapes.2 separate witnesses
  exact ⟨contrast.1,readings⟩

/-- ST I. 43.7, ad 6 The breath and the fiery tongues. -/
theorem the_breath_and_tongues_can_designate_two_apostolic_offices_in_the_bestowal_of_one_spirit
    (Person Kind : Type)
    (easter pentecost : Person)
    (spirit breath : Kind)
    (givenAt : Person → Kind)
    (bodily : Kind → Prop)
    (sacramental teaching : Person → Prop)
    (days : easter ≠ pentecost)
    (first : givenAt easter = spirit)
    (later : givenAt pentecost = spirit)
    (corporeal : bodily breath)
    (divine : ¬ bodily spirit)
    (offices : sacramental easter ∧ teaching pentecost)
    : (sacramental easter ∧ teaching pentecost) ∧ (breath ≠ givenAt easter ∧ (∃ a b, a ≠ b ∧ givenAt a = givenAt b)) := by
  have gift := Lombard.two_occasions_of_giving_the_same_spirit_do_not_make_the_physical_breath_the_personal_gift easter pentecost spirit breath givenAt bodily days first later corporeal divine
  exact ⟨offices,gift.2.1,gift.1⟩

/-- ST I. 43.7, ad 6 What the earlier apparitions disclose. -/
theorem earlier_theophanies_can_disclose_something_divine_without_signifying_a_present_personal_indwelling
    (Kind : Type)
    (ancient later : Kind)
    (appeared marksIndwelling mission : Kind → Prop)
    (old : appeared ancient ∧ ¬ marksIndwelling ancient)
    (newCase : appeared later ∧ marksIndwelling later)
    (criterion : ∀ s, mission s ↔ appeared s ∧ marksIndwelling s)
    : (¬ mission ancient ∧ mission later) ∧ ¬ (∀ s, appeared s → mission s) := by
  have no := fun m => old.2 ((criterion _).1 m).2
  exact ⟨⟨no,(criterion _).2 newCase⟩,fun law => no (law _ old.1)⟩

end Aquinas.Prima
