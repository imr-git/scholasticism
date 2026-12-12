import Scholasticism.Aquinas.WhoReceivesTheEffectsOfTheDescent

namespace Aquinas.TheSensesOfRisingItsDateAndItsAgent

/-- III.53.1, arg. 1. Damascene defines resurrection in terms of a fallen and dissolved living being. The objection construes the terms as sin and physical disintegration. Its inference needs those restrictive identifications. -/
theorem resurrection_would_be_excluded_if_fall_meant_sin_and_dissolution_meant_return_to_dust
    {P : Type}
    (christ : P)
    (sinful decomposed rises : P → Prop)
    (innocent : ¬ sinful christ)
    (preserved : ¬ decomposed christ)
    (definition : ∀ p, rises p → sinful p ∨ decomposed p) :
    ¬ rises christ := fun h => (definition _ h).elim innocent preserved

/-- III.53.1, ad 1. Thomas takes death as a fall from life and the separation of soul and body as dissolution. The distinction of corruption proved in III.50.5 gives a real fallen composite even though the body has not disintegrated. The claim about the Word’s innocence is separately given. -/
theorem the_separation_constitutive_of_death_supplies_a_sense_of_dissolution_without_any_return_to_dust
    {P : Type}
    (christ : P)
    (separated dissolved sinful : P → Prop)
    (death : separated christ)
    (preserved : ¬ dissolved christ)
    (innocent : ¬ sinful christ) :
    (separated christ ∧ ¬ dissolved christ) ∧ ¬ sinful christ ∧ ¬ (∀ p, separated p ↔ dissolved p) := by
  have distinction := Aquinas.PersonalIdentityLivingFormAndInstrumentalPower.separation_of_soul_and_body_and_resolution_into_elements_are_distinct_claims_about_corruption christ separated dissolved death preserved
  exact ⟨distinction.1,innocent,distinction.2⟩

/-- III.53.1, arg. 2. The objector treats rising as promotion and takes the divine personal union as already supreme. The exclusion requires every kind of rising to be an increase precisely in personal rank. -/
theorem already_supreme_personal_union_would_exclude_higher_rank_if_every_rising_increased_personal_rank
    {P : Type}
    (christ : P)
    (canIncreaseInPerson rises : P → Prop)
    (supreme : ¬ canIncreaseInPerson christ)
    (definition : ∀ p, rises p → canIncreaseInPerson p) :
    ¬ rises christ := fun h => supreme (definition _ h)

/-- III.53.1, ad 2. The body already belongs to the Word but lacks animation while dead. Its later formal union with the soul changes the bodily condition. The formal and personal unions can therefore have different temporal profiles. -/
theorem restored_animation_can_raise_the_condition_of_a_nature_without_a_change_of_person
    {T : Type}
    (earlier later : T)
    (unitedToWord animated : T → Prop)
    (union : ∀ t, unitedToWord t)
    (death : ¬ animated earlier)
    (restored : animated later) :
    (unitedToWord earlier ∧ unitedToWord later) ∧ (animated later ∧ earlier ≠ later) := ⟨⟨union _,union _⟩,restored,fun same => death (same.symm ▸ restored)⟩

/-- III.53.1, arg. 3. The objection takes the Passion to suffice against fault and penalty. If no other constitutive good of salvation remained, there would be no need for a further act to establish a positive exemplar. -/
theorem sufficiency_of_the_passion_would_exclude_a_further_end_if_salvation_consisted_only_in_removing_guilt_and_penalty
    {E : Type}
    (passion : E)
    (removedFault noFurtherEnd : E → Prop)
    (redemption : removedFault passion)
    (exhaustive : ∀ e, removedFault e → noFurtherEnd e) :
    noFurtherEnd passion := exhaustive _ redemption

/-- III.53.1, ad 3. Aquinas takes the Passion as removal of evils and the resurrection as beginning and exemplar of positive goods. The two uses of the one soteriological end have distinguishable objects. -/
theorem the_removal_of_evil_and_the_beginning_of_a_positive_good_give_distinct_orders_of_efficacy
    {G : Type}
    (guilt newLife : G)
    (removed begun : G → Prop)
    (passion : removed guilt ∧ ¬ begun guilt)
    (rising : begun newLife) :
    (removed guilt ∧ begun newLife) ∧ guilt ≠ newLife := ⟨⟨passion.1,rising⟩,fun same => passion.2 (same.symm ▸ rising)⟩

/-- III.53.1, s. c.. Luke 24:46 presents the Passion and resurrection jointly under the expression of necessity. Each can be inferred within the scope of that assertion without collapsing its two objects. -/
theorem lukes_two_coordinated_predicates_place_both_suffering_and_rising_in_the_announced_economy
    {E : Type}
    (passion rising : E)
    (required : E → Prop)
    (luke : required passion ∧ required rising)
    (events : passion ≠ rising) :
    ∃ a b, a ≠ b ∧ required a ∧ required b := ⟨passion,rising,events,luke.1,luke.2⟩

/-- III.53.1, co.. The first of the five reasons applies the account of recompense from III.49.6. The suffering freely endured in humility and the corresponding award of glorious resurrection yield the conclusion under Aquinas’s norm of justice. The other reasons concern faith, hope, conduct and the completion of salvation. -/
theorem justice_in_the_recompense_for_humility_applies_specifically_to_glorious_resurrection
    {P G : Type}
    (christ : P)
    (passion glory : G)
    (bears awarded : P → G → Prop)
    (corresponds : G → G → Prop)
    (humility : bears christ passion)
    (justice : ∀ p g, bears p g → corresponds g glory → awarded p glory)
    (link : corresponds passion glory) :
    awarded christ glory := Aquinas.Tertia.opposed_humiliation_and_exaltation_can_be_paired_by_respect P G christ passion glory bears awarded corresponds humility justice link

/-- III.53.2, arg. 1. The objector infers a common date from conformity of head and members. The inference requires likeness to entail identical timing for the exemplary event and its eventual beneficiaries. -/
theorem the_members_later_date_would_apply_to_the_head_only_on_a_timing_rule_for_every_likeness
    {P T : Type}
    (head member : P)
    (date : P → T)
    (conforms : P → P → Prop)
    (likeness : conforms member head)
    (synchronism : ∀ p q, conforms p q → date p = date q) :
    date head = date member := (synchronism _ _ likeness).symm

/-- III.53.2, ad 1. Aquinas assigns the same human nature to head and members and affirms an excellence of power in the head. Their different dates consequently supply a counterexample to making every consequence of resurrection simultaneous. -/
theorem conformity_in_nature_does_not_require_identity_in_power_or_date_of_resurrection
    {P T : Type}
    (head member : P)
    (sharesNature : P → P → Prop)
    (date : P → T)
    (nature : sharesNature head member)
    (order : date head ≠ date member) :
    sharesNature head member ∧ ¬ (∀ p q, sharesNature p q → date p = date q) := ⟨nature,fun all => order (all _ _ nature)⟩

/-- III.53.2, arg. 2. Acts 2 says Christ could not be held. If remaining even briefly had to imply compulsory detention, no interval would be possible. That implication is the object of the reply. -/
theorem impossibility_of_being_held_would_mean_instant_rising_if_every_remain_were_compulsory
    {T : Type}
    (interval : T)
    (remained compelled : T → Prop)
    (acts : ¬ compelled interval)
    (identityOfSenses : ∀ t, remained t → compelled t) :
    ¬ remained interval := fun h => acts (identityOfSenses _ h)

/-- III.53.2, ad 2. Thomas interprets the gloss’s immediately as within a short interval and denies compulsion. The previously established difference between voluntary stay and an outstanding obstacle makes an interval compatible with freedom. -/
theorem a_freely_chosen_interval_is_compatible_with_the_impossibility_of_compulsory_detention
    {T : Type}
    (time : T)
    (impeded stayed canLeave : T → Prop)
    (free : ¬ impeded time)
    (possibility : ∀ t, ¬ impeded t → canLeave t)
    (decision : stayed time) :
    (canLeave time ∧ stayed time) ∧ ¬ (∀ t, stayed t → impeded t) := Aquinas.WhereTheDescentIsPredicatedAndWhenItEnds.a_visitor_may_remain_voluntarily_after_the_impediment_to_exit_has_been_removed time impeded stayed canLeave free possibility decision

/-- III.53.2, arg. 3. John 20 locates the visit while darkness remains. If a day were counted only after sunrise, this datum would exclude the objector’s date. The reply distinguishes daylight from the full calendar day. -/
theorem a_sunrise_boundary_would_exclude_an_event_before_sunrise_from_the_new_day
    {T : Type}
    (rising : T)
    (beforeSunrise thirdDay : T → Prop)
    (john : beforeSunrise rising)
    (boundary : ∀ t, beforeSunrise t → ¬ thirdDay t) :
    ¬ thirdDay rising := boundary _ john

/-- III.53.2, ad 3. Aquinas reads the nocturnal hours before dawn as belonging to the third natural day. Combined with John’s report of darkness this distinguishes a calendar boundary from the beginning of full daylight. -/
theorem dawn_can_count_in_the_third_calendar_day_while_some_darkness_remains
    {T : Type}
    (dawn : T)
    (darkness thirdDate daylight : T → Prop)
    (john : darkness dawn)
    (calendar : thirdDate dawn)
    (incomplete : ¬ daylight dawn) :
    (thirdDate dawn ∧ darkness dawn) ∧ ¬ (∀ t, thirdDate t → daylight t) := ⟨⟨calendar,john⟩,fun all => incomplete (all _ calendar)⟩

/-- III.53.2, s. c.. Matthew 20:19 places the rising on the third day. The date belongs to that predicted event and can be used in the timing argument on the premise of fulfillment. -/
theorem matthews_prediction_gives_a_date_for_rising_distinct_from_the_treatment_it_predicts
    {E T : Type}
    (rising : E)
    (third : T)
    (predicted actual : E → T → Prop)
    (matthew : predicted rising third)
    (fulfillment : ∀ e t, predicted e t → actual e t) :
    actual rising third := fulfillment _ _ matthew

/-- III.53.3, arg. 1. Hebrews 11 and the Gospel reports supply persons returned to life before Christ. Under the broad description, an earlier case refutes absolute temporal priority. The article then asks what kind of life was restored. -/
theorem the_earlier_resuscitations_would_defeat_priority_in_returning_to_life_under_the_broad_description
    {P : Type}
    (earlier christ : P)
    (returned : P → Prop)
    (before : P → P → Prop)
    (scripture : returned earlier)
    (date : before earlier christ) :
    ¬ (∀ p, returned p → ¬ before p christ) := fun all => all _ scripture date

/-- III.53.3, ad 1. The reply records the subsequent deaths of those raised earlier. The distinction of perfect resurrection licenses the two classifications jointly while keeping Christ’s definitive rising in its own class. -/
theorem someone_who_returns_to_mortal_life_is_an_earlier_instance_of_return_but_not_of_perfect_resurrection
    {P : Type}
    (earlier christ : P)
    (returns diesAgain perfect : P → Prop)
    (scripture : returns earlier)
    (laterDeath : diesAgain earlier)
    (definitive : ∀ p, perfect p → ¬ diesAgain p)
    (risen : perfect christ) :
    (returns earlier ∧ ¬ perfect earlier) ∧ perfect christ := Aquinas.Tertia.an_earlier_return_to_mortal_life_does_not_defeat_priority_in_immortal_resurrection P earlier christ returns diesAgain perfect scripture laterDeath definitive risen

/-- III.53.3, arg. 2. The objection reads the opening of tombs and the saints’ rising within the Passion narrative. It would refute Christ’s priority in definitive resurrection only if the saints both rose earlier and rose definitively. -/
theorem the_order_of_matthews_narration_would_defeat_priority_if_it_fixed_both_the_time_and_kind_of_the_rising
    {P : Type}
    (saint christ : P)
    (earlier : P → P → Prop)
    (definitive : P → Prop)
    (chronology : earlier saint christ)
    (kind : definitive saint) :
    ¬ (∀ p, definitive p → ¬ earlier p christ) := fun all => all _ kind chronology

/-- III.53.3, ad 2. One account puts a definitive rising after Christ, distinguishing the opening of tombs from the saints’ departure. Augustine’s objection favors their later return to mortality. Either condition excludes their being earlier instances of definitive resurrection. The theorem models the alternatives while the commentary explains Aquinas’s preference. -/
theorem two_readings_of_matthews_saints_can_each_preserve_priority_in_immortal_rising
    (earlier definitive : Prop)
    (readings : ¬ earlier ∨ ¬ definitive) :
    ¬ (earlier ∧ definitive) := fun both => readings.elim (fun h => h both.1) (fun h => h both.2)

/-- III.53.3, arg. 3. The objection relies on the grace of the fathers before Christ and compares the source of grace with the source of bodily rising. It assumes that priority for the preparatory good can be transferred to the perfective good. -/
theorem an_earlier_reception_of_grace_would_imply_earlier_glory_only_if_their_orders_of_priority_matched
    {P : Type}
    (father : P)
    (graceEarlier gloryEarlier : P → Prop)
    (oldTestament : graceEarlier father)
    (parallel : ∀ p, graceEarlier p → gloryEarlier p) :
    gloryEarlier father := parallel _ oldTestament

/-- III.53.3, ad 3. Thomas assigns preparatory grace to earlier persons and gives temporal priority of glory to its author. If a father was prepared earlier but had no earlier glorious resurrection, this refutes the proposed equivalence of the two priorities. -/
theorem the_time_of_a_preparation_need_not_be_the_time_of_its_fulfillment_in_glory
    {P : Type}
    (father : P)
    (earlierGrace earlierGlory : P → Prop)
    (preparation : earlierGrace father)
    (completion : ¬ earlierGlory father) :
    ¬ (∀ p, earlierGrace p → earlierGlory p) := fun all => completion (all _ preparation)

/-- III.53.3, s. c.. First Corinthians 15 calls Christ the firstfruits. The gloss distinguishes temporal priority from precedence of dignity. The inference uses both interpretive predicates and does not equate them. -/
theorem the_firstfruits_gloss_assigns_priority_in_dignity_as_well_as_time
    {P : Type}
    (christ : P)
    (firstfruits firstInTime firstInRank : P → Prop)
    (paul : firstfruits christ)
    (glossTime : ∀ p, firstfruits p → firstInTime p)
    (glossRank : ∀ p, firstfruits p → firstInRank p) :
    firstInTime christ ∧ firstInRank christ := ⟨glossTime _ paul,glossRank _ paul⟩

/-- III.53.4, arg. 1. Acts 2 and Romans 8 attribute the rising to God. The objection must suppose that no act attributed to the Father can also be attributed to the Son. -/
theorem being_raised_by_another_would_exclude_self_agency_on_an_exclusive_agent_rule
    {P : Type}
    (father son : P)
    (raises : P → P → Prop)
    (scripture : raises father son)
    (persons : father ≠ son)
    (sole : ∀ a b p, raises a p → raises b p → a = b) :
    ¬ raises son son := fun h => persons (sole _ _ _ scripture h)

/-- III.53.4, ad 1. Aquinas treats the divine operation as one. Attributing the resurrection to each person follows from that shared operation and the original attribution. Their personal distinction is consistent with both. -/
theorem the_fathers_and_the_sons_shared_divine_power_allows_both_attributions_of_the_rising
    {P A : Type}
    (father son : P)
    (power : P → A)
    (raises : A → P → Prop)
    (acts : raises (power father) son)
    (common : power father = power son)
    (persons : father ≠ son) :
    (raises (power father) son ∧ raises (power son) son) ∧ father ≠ son := ⟨⟨acts,common ▸ acts⟩,persons⟩

/-- III.53.4, arg. 2. The objection invokes the merit of the Passion and the Psalm’s petition. It assumes asking for or meriting an effect excludes being the cause under any further description. -/
theorem merit_and_prayer_would_exclude_causation_if_they_were_asserted_under_the_same_respect
    {R : Type}
    (humanity : R)
    (asks merits causes : R → Prop)
    (petition : asks humanity)
    (merit : merits humanity)
    (exclusion : ∀ r, asks r → merits r → ¬ causes r) :
    ¬ causes humanity := exclusion _ petition merit

/-- III.53.4, ad 2. The reply assigns asking and meriting to the human nature, power of raising to the divine nature. A restriction true in the former respect need not hold of the person in both respects. -/
theorem a_petition_made_as_human_does_not_exclude_efficacy_as_divine
    {R : Type}
    (humanity divinity : R)
    (asks raises : R → Prop)
    (petition : asks humanity ∧ ¬ raises humanity)
    (power : raises divinity) :
    (asks humanity ∧ raises divinity) ∧ humanity ≠ divinity := ⟨⟨petition.1,power⟩,fun h => petition.2 (h.symm ▸ power)⟩

/-- III.53.4, arg. 3. The objection takes the body as that which rises and assumes its created power is insufficient to reunite the higher soul. Under that qualification its inability to cause its own resurrection follows. -/
theorem the_body_as_passive_subject_cannot_reunite_the_soul_by_its_own_created_capacity
    {P : Type}
    (body : P)
    (canReunite causesByNature : P → Prop)
    (rank : ¬ canReunite body)
    (agency : ∀ p, causesByNature p → canReunite p) :
    ¬ causesByNature body := fun h => rank (agency _ h)

/-- III.53.4, ad 3. The reply ascribes mutual resumption to the body and soul through united divinity. The central distinction of agencies suffices to show a divine effect where a created nature alone lacks that power. -/
theorem divine_efficacy_and_the_limit_of_created_efficacy_can_be_assigned_to_the_same_reunion
    {P : Type}
    (christ : P)
    (divine created rises : P → Prop)
    (union : divine christ)
    (limit : ¬ created christ)
    (operation : ∀ p, divine p → rises p) :
    rises christ ∧ ¬ created christ := Aquinas.Tertia.the_divine_power_of_the_same_person_reunites_the_created_soul_and_body P christ divine created rises union limit operation

/-- III.53.4, s. c.. John 10 speaks of taking up what was laid down. Given that the thing taken up is the life of the body restored in resurrection, the authority predicated extends to rising. This interpretive premise concerns the referent of the expression. -/
theorem johns_figure_of_taking_life_back_can_be_read_as_a_claim_of_authority_over_resurrection
    {P : Type}
    (son : P)
    (canTakeLifeBack canRaise : P → Prop)
    (john : canTakeLifeBack son)
    (interpretation : ∀ p, canTakeLifeBack p → canRaise p) :
    canRaise son := interpretation _ john

end Aquinas.TheSensesOfRisingItsDateAndItsAgent
