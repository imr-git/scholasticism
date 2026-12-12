import Scholasticism.Aquinas.Missions
import Scholasticism.Aquinas.TheMeaningOfTheFormAndTheOrderOfTheTwoCharacters

namespace Aquinas.TheIncreaseOfGraceAndFreedomOfProfession

/-- III.72.7, co.. Aquinas explicitly invokes the Prima on divine mission. The ability freely to enjoy the divine person mediates between the gift in Acts 2 and 8 and the theological conclusion that the recipient has sanctifying grace. -/
theorem the_sending_of_the_spirit_to_the_baptized_recipient_carries_the_condition_of_grace_established_in_the_prima
    {D P : Type}
    (spirit : D)
    (recipient : P)
    (sent : D → P → Prop)
    (enjoys graced : P → Prop)
    (gift : sent spirit recipient)
    (presence : ∀ p, sent spirit p → enjoys p)
    (elevation : ∀ p, enjoys p → graced p) :
    enjoys recipient ∧ graced recipient := ⟨presence _ gift,Aquinas.Prima.the_invisible_mission_requires_sanctifying_grace D P spirit sent enjoys graced presence elevation recipient gift⟩

/-- III.72.7, arg. 1. The objection assumes that remedy for present guilt exhausts the ways sanctifying grace can be bestowed. On that reading the cleansed baptized subject would fall outside its scope. -/
theorem washing_away_guilt_would_exclude_a_further_gift_of_grace_only_if_such_grace_responds_exclusively_to_unremitted_guilt
    {P : Type}
    (recipient : P)
    (guilty givenGrace : P → Prop)
    (washed : ¬ guilty recipient)
    (onlyEffect : ∀ p, givenGrace p → guilty p) :
    ¬ givenGrace recipient := fun h => washed (onlyEffect _ h)

/-- III.72.7, ad 1. Aquinas reads Paul in 2 Corinthians 12:9 and 1 Corinthians 15:10 as speaking of grace that sustains and advances him. A recipient already cleansed can still be strengthened by grace. -/
theorem growth_in_justice_supplies_an_office_of_grace_beyond_the_initial_remission_of_guilt
    {P : Type}
    (justPerson : P)
    (guilty strengthened aidedByGrace : P → Prop)
    (cleansed : ¬ guilty justPerson)
    (growth : strengthened justPerson)
    (help : ∀ p, strengthened p → aidedByGrace p) :
    aidedByGrace justPerson ∧ ¬ (∀ p, aidedByGrace p → guilty p) := ⟨help _ growth,fun h => cleansed (h _ (help _ growth))⟩

/-- III.72.7, arg. 2. The objector moves from sinners’ need for justifying grace to their admission to the rite. A rule admitting every person on that ground conflicts with the stated exclusion of an unrepentant adult. -/
theorem the_argument_from_the_greatest_need_assumes_that_need_for_an_effect_is_sufficient_for_ordinary_reception
    {P : Type}
    (adult : P)
    (needsGrace admitted : P → Prop)
    (need : needsGrace adult)
    (obstacle : ¬ admitted adult) :
    ¬ (∀ p, needsGrace p → admitted p) := fun h => obstacle (h _ need)

/-- III.72.7, ad 2. Aquinas instructs the adult aware of grave sin to seek restoration before confirmation, then discusses unrecognized fault and imperfect contrition. The formal distinction concerns the case of ignorance and the ordinary qualification on prior confession. -/
theorem a_precept_of_prior_repentance_for_conscious_fault_does_not_decide_every_case_of_undetected_fault
    {P : Type}
    (adult : P)
    (fault conscious mustConfess graceRemits : P → Prop)
    (state : fault adult ∧ ¬ conscious adult)
    (direction : ∀ p, conscious p → mustConfess p)
    (exceptionGiven : ∀ p, fault p → ¬ conscious p → graceRemits p) :
    (fault adult ∧ graceRemits adult) ∧ (∀ p, conscious p → mustConfess p) ∧ ¬ (∀ p, graceRemits p → conscious p) := ⟨⟨state.1,exceptionGiven _ state.1 state.2⟩,direction,fun h => state.2 (h _ (exceptionGiven _ state.1 state.2))⟩

/-- III.72.7, arg. 3. The objection rules out two numerically different forms of the same species coexisting in one subject. Its force depends on construing the second gift as a numerically distinct form. -/
theorem an_additional_form_of_one_species_would_conflict_with_the_assumed_uniqueness_in_the_same_recipient
    {F : Type}
    (prior later : F)
    (inSubject commonSpecies : F → Prop)
    (both : inSubject prior ∧ inSubject later)
    (species : commonSpecies prior ∧ commonSpecies later)
    (unique : ∀ x y, inSubject x → inSubject y → commonSpecies x → commonSpecies y → x = y) :
    prior = later := unique _ _ both.1 both.2 species.1 species.2

/-- III.72.7, ad 3. Aquinas distinguishes increase in grace already present from the special effect for which the rite is ordained. The same underlying grace may be described at two stages whose specific operations differ. -/
theorem increase_in_the_common_grace_can_preserve_its_identity_while_a_distinct_sacramental_effect_is_added
    {T G : Type}
    (baptism confirmation : T)
    (commonGrace : T → G)
    (publicStrength : T → Prop)
    (continuity : commonGrace baptism = commonGrace confirmation)
    (newOffice : publicStrength confirmation)
    (earlier : ¬ publicStrength baptism) :
    commonGrace baptism = commonGrace confirmation ∧ ¬ (∀ x y, commonGrace x = commonGrace y → (publicStrength x ↔ publicStrength y)) := ⟨continuity,fun h => earlier ((h _ _ continuity).2 newOffice)⟩

/-- III.72.7, s. c.. The Melchiades text assigns innocence to the gift at the font and increase to confirmation. Identity of giver therefore does not entail identity of the described effect. -/
theorem the_same_spirits_gifts_at_the_font_and_in_confirmation_have_distinct_termini_in_the_letter
    {A E G : Type}
    (font confirmation : A)
    (giver : A → G)
    (effect : A → E)
    (innocence growth : E)
    (one : giver font = giver confirmation)
    (first : effect font = innocence)
    (next : effect confirmation = growth)
    (aspects : innocence ≠ growth) :
    giver font = giver confirmation ∧ effect font ≠ effect confirmation := ⟨one,fun same => aspects (first.symm.trans (same.trans next))⟩

/-- III.72.8, arg. 1. If the excellence to which the rite ministers must be reserved to some persons only, a person outside that class would be excluded. The premise concerns how excellence is compared. -/
theorem the_excellence_objection_restricts_recipients_only_if_excellence_is_reserved_to_a_proper_subset
    {P : Type}
    (ordinary : P)
    (excelling eligible : P → Prop)
    (outside : ¬ excelling ordinary)
    (restriction : ∀ p, eligible p → excelling p) :
    ¬ (∀ p, eligible p) := fun h => outside (restriction _ (h _))

/-- III.72.8, ad 1. Aquinas contrasts personal progress with rank among different people. Comparing two stages for each person yields no requirement that one person have precedence over all the others. -/
theorem growth_relative_to_ones_own_childhood_can_be_open_to_all_without_making_each_person_superior_to_another
    {P T : Type}
    (earlier later : T)
    (improvement : P → T → T → Prop)
    (precedesAll : P → Prop)
    (member : P)
    (growth : ∀ p, improvement p later earlier)
    (noRank : ¬ precedesAll member) :
    (∀ p, improvement p later earlier) ∧ ¬ (∀ p, improvement p later earlier → precedesAll p) := ⟨growth,fun h => noRank (h _ (growth _))⟩

/-- III.72.8, arg. 2. The objection assumes incompatibility of childhood with the mature age bestowed. Its application needs a single age condition for bodily and spiritual development. -/
theorem physical_childhood_would_prevent_spiritual_maturity_if_it_were_measured_by_the_same_age
    {P : Type}
    (infant : P)
    (bodilyYoung matureInSpirit : P → Prop)
    (child : bodilyYoung infant)
    (oneClock : ∀ p, bodilyYoung p → ¬ matureInSpirit p) :
    ¬ matureInSpirit infant := oneClock _ child

/-- III.72.8, ad 2. Wisdom 4:8 supplies an alternative standard of venerable old age. Aquinas applies it to children who testified with constancy. The claimed witness refutes any rule requiring bodily adulthood for spiritual maturity. -/
theorem wisdoms_age_measured_by_character_allows_the_child_witness_to_refute_a_chronological_threshold
    {P : Type}
    (child : P)
    (adult steadfast matureInSpirit : P → Prop)
    (young : ¬ adult child)
    (testimony : steadfast child)
    (evidence : ∀ p, steadfast p → matureInSpirit p) :
    matureInSpirit child ∧ ¬ (∀ p, matureInSpirit p → adult p) := ⟨evidence _ testimony,fun h => young (h _ (evidence _ testimony))⟩

/-- III.72.8, arg. 3. The disputed inference excludes women only if admission to historical worldly contests is a necessary condition for Christian witness. The reply rejects this transfer. -/
theorem the_objection_about_women_depends_on_transferring_an_entrance_rule_for_worldly_contests_to_spiritual_witness
    {P : Type}
    (woman : P)
    (admittedInWorld eligibleForWitness : P → Prop)
    (restriction : ¬ admittedInWorld woman)
    (transfer : ∀ p, eligibleForWitness p → admittedInWorld p) :
    ¬ eligibleForWitness woman := fun h => restriction (transfer _ h)

/-- III.72.8, ad 3. Aquinas adduces women in the company of Christian witnesses against the limitation proposed by the objection. The cited homilies make spiritual steadfastness available without restriction by sex, status or bodily age. -/
theorem a_womans_constancy_as_a_witness_refutes_eligibility_measured_by_admission_to_a_worldly_contest
    {P : Type}
    (witness : P)
    (excludedInWorld steadfast eligible : P → Prop)
    (distinction : excludedInWorld witness ∧ steadfast witness)
    (standard : ∀ p, steadfast p → eligible p) :
    (eligible witness ∧ excludedInWorld witness) ∧ ¬ (∀ p, excludedInWorld p → ¬ eligible p) := ⟨⟨standard _ distinction.2,distinction.1⟩,fun h => h _ distinction.1 (standard _ distinction.2)⟩

/-- III.72.8, arg. 4. The Melchiades letter distinguishes a person who will live on from one who dies in baptismal innocence. The objector treats readiness for further earthly trial as the only possible purpose of confirmation. -/
theorem the_dying_persons_lack_of_future_earthly_trial_undermines_the_rite_only_if_its_entire_value_lies_in_meeting_that_trial
    {P : Type}
    (dying : P)
    (futureTrial benefits : P → Prop)
    (term : ¬ futureTrial dying)
    (exclusive : ∀ p, benefits p → futureTrial p) :
    ¬ benefits dying := fun h => term (exclusive _ h)

/-- III.72.8, ad 4. Hugh’s distinction allows loss of a degree of perfection without condemnation. Aquinas applies Ephesians 4:13 to the immortal soul and limits the earlier letter’s sufficiency claim to preparation for trials in this life. -/
theorem fuller_perfection_at_resurrection_supplies_a_reason_to_confirm_a_dying_person_without_a_future_earthly_trial
    {P : Type}
    (dying : P)
    (earthlyTrial lastingPerfection benefits : P → Prop)
    (term : ¬ earthlyTrial dying)
    (finalGood : lastingPerfection dying)
    (benefit : ∀ p, lastingPerfection p → benefits p) :
    benefits dying ∧ ¬ (∀ p, benefits p → earthlyTrial p) := ⟨benefit _ finalGood,fun h => term (h _ (benefit _ finalGood))⟩

/-- III.72.8, s. c.. Acts 2 says all in the house were filled. The move to all members depends on treating the house as the Church and interpreting the narrated fullness of the whole under that correspondence. The universal sacramental application requires this interpretive premise. -/
theorem reading_the_house_at_pentecost_as_the_church_extends_the_signified_plenitude_to_its_members
    {P : Type}
    (member represented offered : P → Prop)
    (figure : ∀ p, member p → represented p)
    (application : ∀ p, represented p → offered p) :
    ∀ p, member p → offered p := fun p h => application p (figure p h)

/-- III.72.9, arg. 1. The objection reasons from whole-body baptism to the location of the mark in the perfecting rite. Its analogy requires equal physical extent in addition to the connection between the rites. -/
theorem the_scope_of_baptismal_washing_controls_the_location_of_confirmation_only_if_both_signs_share_the_same_physical_extent
    {R : Type}
    (baptism confirmation : R)
    (whole confined : R → Prop)
    (washing : whole baptism)
    (similarity : whole baptism → whole confirmation)
    (incompatible : ∀ r, whole r → ¬ confined r) :
    ¬ confined confirmation := incompatible _ (similarity washing)

/-- III.72.9, ad 1. The reply distinguishes the end of the washing from the end of the mark. In a person wholly regenerated a single visible mark can identify a specific public vocation. -/
theorem a_sign_of_public_witness_can_be_localized_although_the_regeneration_perfected_concerns_the_whole_person
    {P S : Type}
    (person : P)
    (forehead : S)
    (renewed : P → Prop)
    (marked visible : P → S → Prop)
    (baptism : renewed person)
    (sealing : marked person forehead)
    (publicSite : ∀ p s, marked p s → visible p s) :
    renewed person ∧ (∃ s, marked person s ∧ visible person s) := ⟨baptism,forehead,sealing,publicSite _ _ sealing⟩

/-- III.72.9, arg. 2. The objector identifies the heart as the principle of courage. Requiring the sacramental sign to share that principal seat would exclude a distinct site. -/
theorem taking_the_seat_of_strength_as_its_required_site_would_prefer_the_heart_to_the_forehead
    {S : Type}
    (heart forehead : S)
    (fitting : S → Prop)
    (distinct : forehead ≠ heart)
    (seatRule : ∀ s, fitting s → s = heart) :
    ¬ fitting forehead := fun h => distinct (seatRule _ h)

/-- III.72.9, ad 2. Aquinas invokes Ezekiel 3 for the forehead and the psalm on bread strengthening the heart. The analogy contrasts the principle of courage with its sign to others. The two functions do not yield a single anatomical placement rule. -/
theorem the_origin_of_courage_and_the_place_visible_to_others_can_be_distinct_sites
    {S : Type}
    (heart forehead : S)
    (sourceOfCourage showsToOthers : S → Prop)
    (origin : sourceOfCourage heart)
    (display : showsToOthers forehead)
    (separate : ¬ showsToOthers heart) :
    (sourceOfCourage heart ∧ showsToOthers forehead) ∧ heart ≠ forehead := ⟨⟨origin,display⟩,fun h => separate (h ▸ display)⟩

/-- III.72.9, arg. 3. The objector cites Romans 10:10 on confession by the mouth and transfers its organ to the place of the sacramental mark. -/
theorem taking_the_organ_of_utterance_as_the_necessary_place_of_the_sign_would_select_the_mouth
    {S : Type}
    (mouth forehead : S)
    (marked : S → Prop)
    (different : forehead ≠ mouth)
    (identification : ∀ s, marked s → s = mouth) :
    ¬ marked forehead := fun h => different (identification _ h)

/-- III.72.9, ad 3. The ability to utter the profession and freedom to profess in the presence of fear or shame are different. Granting the first already at baptism leaves a distinctive purpose to confirmation. -/
theorem a_person_may_already_confess_while_still_needing_freedom_from_the_obstacles_to_public_profession
    {P : Type}
    (hesitant : P)
    (speaks hindered freelyConfesses : P → Prop)
    (profession : speaks hesitant)
    (obstacle : hindered hesitant)
    (freedom : ∀ p, freelyConfesses p → ¬ hindered p) :
    speaks hesitant ∧ ¬ (∀ p, speaks p → freelyConfesses p) := ⟨profession,fun h => freedom _ (h _ profession) obstacle⟩

/-- III.72.9, s. c.. Rabanus describes the crown at the priestly anointing and forehead at the episcopal signing. An inference that the references describe one and the same location would contradict this allocation. -/
theorem rabanus_identifies_two_sites_and_assigns_the_two_anointings_to_distinct_offices
    {R S : Type}
    (priestly episcopal : R)
    (crown forehead : S)
    (site : R → S)
    (first : site priestly = crown)
    (next : site episcopal = forehead)
    (distinct : crown ≠ forehead) :
    site priestly ≠ site episcopal ∧ priestly ≠ episcopal := by
  have d : site priestly ≠ site episcopal := fun h => distinct (first.symm.trans (h.trans next))
  exact ⟨d,fun h => d (congrArg site h)⟩

end Aquinas.TheIncreaseOfGraceAndFreedomOfProfession
