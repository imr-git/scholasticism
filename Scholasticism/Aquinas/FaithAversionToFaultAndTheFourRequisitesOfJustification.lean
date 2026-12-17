import Scholasticism.Aquinas.TheTerminologyOfJustificationAndTheConsentOfTheRecipient

namespace Aquinas.FaithAversionToFaultAndTheFourRequisitesOfJustification

/-- I-II.113.4, arg. 1. Sirach names fear, Luke love, James humility, and Proverbs mercy with faith. The first objection presses the difference between singling out faith and making faith the only virtue relevant. -/
theorem the_four_other_scriptural_attributions_exclude_an_exclusive_rule_of_attribution_to_faith
    {V : Type}
    (fear love humility mercy faith : V)
    (scripturalRole : V → Prop)
    (witnesses : scripturalRole fear ∧ scripturalRole love ∧ scripturalRole humility ∧ scripturalRole mercy)
    (distinction : fear ≠ faith) :
    (scripturalRole love ∧ scripturalRole humility ∧ scripturalRole mercy) ∧ ¬ (∀ v, scripturalRole v → v = faith) := ⟨witnesses.2,fun all => distinction (all fear witnesses.1)⟩

/-- I-II.113.4, ad 1. Prior preparation, concurrent neighbor-love and subsequent satisfaction yield three different temporal descriptions. One act may also belong to several virtues according to what commands and is commanded. -/
theorem mercy_can_precede_accompany_or_follow_justification_according_to_its_relation_to_the_change
    {A : Type}
    (gift : A)
    (prepares neighborLove satisfies before concurrent after : A → Prop)
    (alternatives : prepares gift ∨ neighborLove gift ∨ satisfies gift)
    (preparation : ∀ a, prepares a → before a)
    (charity : ∀ a, neighborLove a → concurrent a)
    (satisfaction : ∀ a, satisfies a → after a) :
    before gift ∨ concurrent gift ∨ after gift := alternatives.elim (fun h => Or.inl (preparation gift h)) (fun h => Or.inr (h.elim (fun l => Or.inl (charity gift l)) (fun s => Or.inr (satisfaction gift s))))

/-- I-II.113.4, arg. 2. The objection names natural knowledge and wisdom. It supposes that knowing God without any further qualification suffices. -/
theorem alternative_knowledge_of_god_would_displace_faith_if_every_mode_furnished_the_same_sufficient_knowledge
    {K : Type}
    (natural wisdom : K)
    (knows sufficient : K → Prop)
    (kinds : knows natural ∧ knows wisdom)
    (uniform : ∀ k, knows k → sufficient k) :
    sufficient natural ∧ sufficient wisdom := ⟨uniform natural kinds.1,uniform wisdom kinds.2⟩

/-- I-II.113.4, ad 2. Aquinas distinguishes the scope of natural knowledge from the order of wisdom to faith. In the first mode the justifier as supernatural end lies beyond its proper object. Wisdom already presupposes faith. -/
theorem knowing_god_naturally_and_knowing_through_wisdom_do_not_supply_two_independent_substitutes_for_faith
    {K : Type}
    (natural wisdom : K)
    (reachesJustifier sufficient presupposesFaith independent : K → Prop)
    (naturalScope : ¬ reachesJustifier natural)
    (adequate : ∀ k, sufficient k → reachesJustifier k)
    (wisdomOrder : presupposesFaith wisdom)
    (independentMeans : ∀ k, independent k → ¬ presupposesFaith k) :
    ¬ sufficient natural ∧ ¬ independent wisdom := ⟨fun h => naturalScope (adequate natural h),fun h => independentMeans wisdom h wisdomOrder⟩

/-- I-II.113.4, arg. 3. The objection reasons from the time needed for an enumeration. The contested step is identifying the required object of faith with an actual survey of the whole creed. -/
theorem requiring_explicit_thought_about_every_article_of_faith_would_make_the_allotted_instant_too_short
    {S : Type}
    (moment : S)
    (sufficientTime surveysCreed requiredFaith : S → Prop)
    (brief : ¬ sufficientTime moment)
    (enumeration : ∀ s, surveysCreed s → sufficientTime s)
    (premise : ∀ s, requiredFaith s → surveysCreed s) :
    ¬ requiredFaith moment := fun h => brief (enumeration moment (premise moment h))

/-- I-II.113.4, ad 3. Romans 4:5 identifies the God who justifies the ungodly. Aquinas specifies belief in divine justification through the mystery of Christ. -/
theorem pauls_specific_object_of_belief_does_not_require_a_present_survey_of_all_the_articles
    {P : Type}
    (disciple : P)
    (believesJustifier throughChrist possessesRequiredAct reviewsAll : P → Prop)
    (assent : believesJustifier disciple ∧ throughChrist disciple)
    (object : ∀ p, believesJustifier p → throughChrist p → possessesRequiredAct p)
    (limited : ¬ reviewsAll disciple) :
    possessesRequiredAct disciple ∧ ¬ (∀ p, possessesRequiredAct p → reviewsAll p) := by
  have a := object disciple assent.1 assent.2
  exact ⟨a,fun all => limited (all disciple a)⟩

/-- I-II.113.4, s. c.. Romans 5:1 presents justification by faith and peace with God together. The necessity of a first approach by faith is supplied in the answer. -/
theorem pauls_justification_by_faith_connects_peace_with_god_to_those_so_justified
    {P : Type}
    (disciple : P)
    (byFaith justified hasPeace : P → Prop)
    (paulineSubject : byFaith disciple)
    (justification : ∀ p, byFaith p → justified p)
    (peace : ∀ p, byFaith p → hasPeace p) :
    justified disciple ∧ hasPeace disciple := ⟨justification disciple paulineSubject,peace disciple paulineSubject⟩

/-- I-II.113.4, co.. The convertens reading puts the turning of the soul on the side of divine agency. Hebrews 11:6 supplies the condition on the one approaching. -/
theorem the_psalms_divine_turning_and_the_condition_of_approach_in_hebrews_explain_the_motion_of_faith
    {P : Type}
    (disciple : P)
    (capableJustified turnedToGod believes : P → Prop)
    (conversion : capableJustified disciple)
    (psalm : ∀ p, capableJustified p → turnedToGod p)
    (hebrews : ∀ p, turnedToGod p → believes p) :
    turnedToGod disciple ∧ believes disciple := ⟨psalm disciple conversion,Aquinas.MoralJustification.turning_to_god_requires_the_movement_of_faith capableJustified turnedToGod believes disciple conversion psalm hebrews⟩

/-- I-II.113.5, arg. 1. The appeal to Proverbs 10 treats charity as sufficient for covering offenses. The objection further assumes its positive object exhausts everything its act can oppose. -/
theorem an_exclusive_positive_object_rule_for_charity_would_make_a_separate_movement_against_sin_unnecessary
    {P : Type}
    (disciple : P)
    (charity covers excludesAversion : P → Prop)
    (love : charity disciple)
    (proverb : ∀ p, charity p → covers p)
    (restriction : ∀ p, charity p → excludesAversion p) :
    covers disciple ∧ excludesAversion disciple := ⟨proverb disciple love,restriction disciple love⟩

/-- I-II.113.5, ad 1. The same virtue seeks one contrary and avoids its opposite. The objection considered only the directly loved object. -/
theorem loving_the_end_can_require_rejection_of_what_separates_the_lover_from_it
    {P F : Type}
    (disciple : P)
    (fault : F)
    (lovesGod : P → Prop)
    (separates rejects : P → F → Prop)
    (love : lovesGod disciple)
    (obstacle : separates disciple fault)
    (opposites : ∀ p f, lovesGod p → separates p f → rejects p f) :
    rejects disciple fault ∧ ¬ (∀ p f, lovesGod p → ¬ rejects p f) := by
  have r := opposites disciple fault love obstacle
  exact ⟨r,fun all => all disciple fault love r⟩

/-- I-II.113.5, arg. 2. The objection extends the runner’s orientation in Philippians 3 to every possible relation to the past. -/
theorem forgetting_what_is_behind_would_exclude_repentant_recollection_if_every_recollection_were_a_return_of_love
    {F : Type}
    (fault : F)
    (behind recalls avoids : F → Prop)
    (past : behind fault)
    (paulineReading : ∀ f, behind f → avoids f)
    (premise : ∀ f, avoids f → ¬ recalls f) :
    ¬ recalls fault := premise fault (paulineReading fault past)

/-- I-II.113.5, ad 2. Aquinas separates affectionate return from the consideration whose purpose is aversion. -/
theorem recalling_an_earlier_fault_to_reject_it_can_realize_departure_from_the_object_once_loved
    {F : Type}
    (fault : F)
    (considers detests returnsByLove leaves : F → Prop)
    (recollection : considers fault ∧ detests fault)
    (contrary : ∀ f, detests f → ¬ returnsByLove f)
    (aversion : ∀ f, detests f → leaves f) :
    (considers fault ∧ leaves fault) ∧ ¬ returnsByLove fault := ⟨⟨recollection.1,aversion fault recollection.2⟩,contrary fault recollection.2⟩

/-- I-II.113.5, arg. 3. The objection tests the demanding distributive reading against habitual forgetting and the time needed to survey all offenses. -/
theorem a_requirement_of_current_recall_of_each_forgiven_offense_would_exclude_pardon_for_forgotten_offenses
    {F : Type}
    (forgotten : F)
    (remembers pardoned : F → Prop)
    (forgottenNow : ¬ remembers forgotten)
    (proposed : ∀ f, pardoned f → remembers f) :
    ¬ pardoned forgotten := fun h => forgottenNow (proposed forgotten h)

/-- I-II.113.5, ad 3. Earlier recollection concerns what the person remembers. The present disposition covers even what would occasion contrition if it were recalled. -/
theorem a_general_disposition_to_detest_every_committed_fault_can_extend_to_a_forgotten_fault_if_it_returns_to_memory
    {F : Type}
    (forgotten : F)
    (committed remembered withinRepentance contriteIfRecalled : F → Prop)
    (history : committed forgotten ∧ ¬ remembered forgotten)
    (universal : ∀ f, committed f → withinRepentance f)
    (disposition : ∀ f, withinRepentance f → contriteIfRecalled f) :
    (withinRepentance forgotten ∧ contriteIfRecalled forgotten) ∧ ¬ (∀ f, withinRepentance f → remembered f) := by
  have w := universal forgotten history.1
  exact ⟨⟨w,disposition forgotten w⟩,fun all => history.2 (all forgotten w)⟩

/-- I-II.113.5, s. c.. Psalm 31:5 narrates a particular acknowledgment and pardon. The universal need for two directions of free motion is argued from the structure of conversion. -/
theorem the_psalmists_resolution_to_confess_and_the_divine_pardon_supply_a_case_of_acknowledgment_with_remission
    {P : Type}
    (psalmist : P)
    (resolvesToConfess acknowledges forgiven : P → Prop)
    (resolve : resolvesToConfess psalmist)
    (meaning : ∀ p, resolvesToConfess p → acknowledges p)
    (pardon : forgiven psalmist) :
    ∃ p, acknowledges p ∧ forgiven p := ⟨psalmist,meaning psalmist resolve,pardon⟩

/-- I-II.113.5, co.. Local departure and approach furnish the relational pattern. Their analogues in free choice are aversion to sin and desire for justice. -/
theorem augustines_affective_account_explains_how_the_two_ends_of_conversion_can_be_realized_in_the_same_person
    {P : Type}
    (disciple : P)
    (turns leaves seeks detests desires : P → Prop)
    (conversion : turns disciple)
    (endpoints : ∀ p, turns p → leaves p ∧ seeks p)
    (aversion : ∀ p, leaves p → detests p)
    (attraction : ∀ p, seeks p → desires p) :
    (leaves disciple ∧ seeks disciple) ∧ detests disciple ∧ desires disciple := ⟨endpoints disciple conversion,Aquinas.MoralJustification.a_free_turning_to_justice_includes_leaving_sin turns leaves seeks detests desires disciple conversion endpoints aversion attraction⟩

/-- I-II.113.6, arg. 1. The example distinguishes a human being from soul and body. The question is whether the list is a division into constitutive parts. -/
theorem if_the_whole_cannot_be_one_of_its_parts_identifying_justification_with_remission_would_exclude_remission_as_a_part
    {E : Type}
    (justification remission : E)
    (properPart : E → E → Prop)
    (identification : justification = remission)
    (strict : ∀ e, ¬ properPart e e) :
    ¬ properPart remission justification := fun h => strict remission (identification ▸ h)

/-- I-II.113.6, ad 1. Justification bears the name of remission as a change is specified by its end. A different requisite can also be needed to reach that end. -/
theorem denomination_from_the_terminus_allows_a_required_terminus_and_other_principles_of_attainment
    {E : Type}
    (pardon gift : E)
    (required isTerminus : E → Prop)
    (endPoint : isTerminus pardon)
    (endRequired : ∀ e, isTerminus e → required e)
    (instrument : required gift)
    (difference : gift ≠ pardon) :
    (required pardon ∧ required gift) ∧ ¬ (∀ e, required e → e = pardon) := ⟨⟨endRequired pardon endPoint,instrument⟩,fun all => difference (all gift instrument)⟩

/-- I-II.113.6, arg. 2. The objection uses the analogy between illuminating and displacing darkness and counts by the identity of the act. -/
theorem identifying_bestowal_and_remission_as_one_act_excludes_counting_them_as_two_distinct_acts
    {E : Type}
    (bestowal remission : E)
    (actOf : E → E)
    (countAsTwo : E → E → Prop)
    (single : actOf bestowal = actOf remission)
    (criterion : ∀ x y, countAsTwo x y → actOf x ≠ actOf y) :
    ¬ countAsTwo bestowal remission := fun h => criterion bestowal remission h single

/-- I-II.113.6, ad 2. The created gift and the guilt removed differ. Their difference does not multiply the act of God. -/
theorem one_divine_act_can_bestow_and_remove_with_a_difference_in_the_objects_of_the_two_descriptions
    {D A O : Type}
    (bestow remove : D)
    (actOf : D → A)
    (objectOf : D → O)
    (single : actOf bestow = actOf remove)
    (distinct : objectOf bestow ≠ objectOf remove) :
    (actOf bestow = actOf remove ∧ objectOf bestow ≠ objectOf remove) ∧ ¬ (∀ x y, actOf x = actOf y → objectOf x = objectOf y) := ⟨⟨single,distinct⟩,fun all => distinct (all bestow remove single)⟩

/-- I-II.113.6, arg. 3. The objection construes enumeration as coordinate division. This would exclude remission from the list alongside faith and contrition. -/
theorem causal_priority_prevents_a_cause_and_its_effect_from_being_counted_as_coequal_species_under_the_proposed_rule
    {E : Type}
    (contrition remission : E)
    (prior coordinate : E → E → Prop)
    (cause : prior contrition remission)
    (coequal : ∀ x y, coordinate x y → ¬ prior x y) :
    ¬ coordinate contrition remission := fun h => coequal contrition remission h cause

/-- I-II.113.6, ad 3. A list of what completes a change can include principles, parts and endpoint in a definite order. -/
theorem two_requisites_of_one_completion_can_be_ordered_even_if_coequal_species_cannot_be_so_ordered
    {E : Type}
    (principle endpoint : E)
    (requisite : E → Prop)
    (prior : E → E → Prop)
    (parts : requisite principle ∧ requisite endpoint)
    (unequal : prior principle endpoint) :
    (requisite principle ∧ requisite endpoint) ∧ ¬ (∀ x y, requisite x → requisite y → ¬ prior x y) := ⟨parts,fun all => all principle endpoint parts.1 parts.2 unequal⟩

/-- I-II.113.6, s. c.. Isaiah 27:9 names the removal of sin as fruit. Listing the end of a change follows from a separate causal premise. -/
theorem isaiahs_fruit_of_taking_away_sin_supplies_the_end_that_an_account_of_justification_must_include
    {E : Type}
    (remission : E)
    (fruit terminus mustInclude : E → Prop)
    (isaiah : fruit remission)
    (endOfChange : ∀ e, fruit e → terminus e)
    (enumerate : ∀ e, terminus e → mustInclude e) :
    terminus remission ∧ mustInclude remission := ⟨endOfChange remission isaiah,enumerate remission (endOfChange remission isaiah)⟩

/-- I-II.113.6, co.. Divine motion, moved recipient and arrival are the three headings; the recipient is related to the two ends of the change. -/
theorem three_metaphysical_roles_yield_four_requisites_because_the_moved_will_has_two_directions
    {P : Type}
    (disciple : P)
    (justified divineMotion freeMotion arrival infusion faith aversion pardon : P → Prop)
    (change : justified disciple)
    (causalAnalysis : ∀ p, justified p → divineMotion p ∧ freeMotion p ∧ arrival p)
    (giver : ∀ p, divineMotion p → infusion p)
    (recipient : ∀ p, freeMotion p → faith p ∧ aversion p)
    (terminus : ∀ p, arrival p → pardon p) :
    (divineMotion disciple ∧ freeMotion disciple ∧ arrival disciple) ∧ infusion disciple ∧ faith disciple ∧ aversion disciple ∧ pardon disciple := ⟨causalAnalysis disciple change,Aquinas.MoralJustification.the_four_elements_follow_from_mover_recipient_and_terminus justified divineMotion freeMotion arrival infusion faith aversion pardon disciple change causalAnalysis giver recipient terminus⟩

end Aquinas.FaithAversionToFaultAndTheFourRequisitesOfJustification
