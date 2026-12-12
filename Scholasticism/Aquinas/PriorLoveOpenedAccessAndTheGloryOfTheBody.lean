import Scholasticism.Aquinas.FromTheCommonCauseToTheIndividualRecipient

namespace Aquinas.PriorLoveOpenedAccessAndTheGloryOfTheBody

/-- III.49.4, arg. 1. Wisdom 11 supplies abiding love for everything God has made. The objection treats a prior absence of this love as indispensable to reconciliation. Applied to the divine side, that definition gives the objection. -/
theorem love_at_both_dates_would_exclude_reconciliation_if_reconciliation_required_a_prior_absence_of_love
    {T : Type}
    (before after : T)
    (loved : T → Prop)
    (reconciledAt : T → T → Prop)
    (wisdom : ∀ t, loved t)
    (definition : ∀ a b, reconciledAt a b → ¬ loved a) :
    ¬ reconciledAt before after := fun h => definition _ _ h (wisdom _)

/-- III.49.4, ad 1. Aquinas reads Wisdom 11 alongside Sirach 12. If the created nature is loved and the fault disapproved, regarding these as the same formal object would identify what is loved with what is rejected in that very respect. -/
theorem love_for_what_is_created_and_disapproval_of_fault_can_be_predicated_under_distinct_respects
    {R : Type}
    (nature fault : R)
    (loved rejected : R → Prop)
    (creation : loved nature)
    (wrongdoing : rejected fault)
    (opposed : ∀ r, rejected r → ¬ loved r) :
    (loved nature ∧ rejected fault) ∧ nature ≠ fault := ⟨⟨creation,wrongdoing⟩,fun same => opposed _ wrongdoing (same ▸ creation)⟩

/-- III.49.4, arg. 2. John 3 treats divine love as the source of giving the Son. Given this earlier explanatory priority, construing the same love as something first acquired through the gift makes its priority and alleged absence inconsistent. -/
theorem the_love_which_explains_the_gift_cannot_itself_have_begun_only_with_that_gift
    {T : Type}
    (prior : T)
    (loves : T → Prop)
    (newOnlyAfter : Prop)
    (john : loves prior)
    (novelty : newOnlyAfter → ¬ loves prior) :
    ¬ newOnlyAfter := fun h => novelty h john

/-- III.49.4, ad 2. The reply cites Jeremiah 31:3 for enduring love and supplies remission and recompense as grounds of the end of enmity. Lombard III.19 distinguishes an enduring divine love from the changed condition of the one reconciled. From the asymmetric conditions at the two times it also follows that the states are distinct. -/
theorem a_change_from_enmity_to_peace_can_follow_the_removal_of_offense_while_divine_love_continues
    {T : Type}
    (before after : T)
    (loved sinful hostile reconciled : T → Prop)
    (charity : ∀ t, loved t)
    (oldFault : sinful before)
    (enmity : ∀ t, sinful t → hostile t)
    (remission : reconciled after)
    (peace : ∀ t, reconciled t → ¬ hostile t) :
    ((loved before ∧ hostile before) ∧ (loved after ∧ ¬ hostile after)) ∧ before ≠ after := by
  have phases := Lombard.reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it before after loved sinful hostile reconciled charity oldFault enmity remission peace
  exact ⟨phases,fun same => phases.2.2 (same ▸ phases.1.2)⟩

/-- III.49.4, arg. 3. The objection assigns wrongdoing to persons acting against Christ and infers indignation. The proof gives this aspect of the event. A conclusion about the comparative value of Christ’s charity demands premises about the distinct voluntary offering. -/
theorem the_wrong_of_external_agents_explains_offense_under_its_own_description
    {P : Type}
    (actor : P)
    (doesWrong offends : P → Prop)
    (act : doesWrong actor)
    (moral : ∀ p, doesWrong p → offends p) :
    (∃ p, offends p) ∧ ¬ (∀ p, ¬ offends p) := by
  have fault := moral _ act
  exact ⟨⟨actor,fault⟩,fun none => none _ fault⟩

/-- III.49.4, ad 3. Thomas compares the charity of one human agent and the offense of others. Given the ordering he asserts, the efficacy of the charitable offering can outweigh the opposition without exonerating the wrongdoing. -/
theorem a_greater_charity_in_the_sufferer_can_ground_reconciliation_despite_the_wrong_of_the_other_agents
    {G : Type}
    (charity offense : G)
    (greater : G → G → Prop)
    (answers : G → G → Prop)
    (surplus : greater charity offense)
    (order : ∀ a b, greater a b → ¬ greater b a)
    (adequacy : ∀ a b, greater a b → answers a b) :
    answers charity offense ∧ ¬ greater offense charity := ⟨adequacy _ _ surplus,order _ _ surplus⟩

/-- III.49.4, s. c.. Romans 5:10 says the speakers were reconciled to God through the death of his Son. A reading attending to the prepositions supplies a means and a personal terminus. Substituting an identification of the death with the Passion preserves that terminus. -/
theorem romans_five_identifies_the_means_and_the_recipient_of_reconciliation
    {E P : Type}
    (death passion : E)
    (people god : P)
    (reconcilesTo : E → P → P → Prop)
    (apostle : reconcilesTo death people god)
    (event : death = passion) :
    ∃ e, e = passion ∧ reconcilesTo e people god := ⟨death,event,apostle⟩

/-- III.49.5, arg. 1. Proverbs 11:18 speaks of a faithful reward for the just. The inference about those before Christ needs the further premise that meriting entrance suffices to possess it then. -/
theorem a_promised_reward_would_entail_prior_entry_only_if_merit_always_gave_immediate_possession
    {P : Type}
    (patriarch : P)
    (just merits entered : P → Prop)
    (works : just patriarch)
    (promise : ∀ p, just p → merits p)
    (immediacy : ∀ p, merits p → entered p) :
    entered patriarch := immediacy _ (promise _ works)

/-- III.49.5, ad 1. Hebrews 11 supplies the fathers’ faith and justice. Their personal purification does not by itself remove the common obstacle. On the article’s definition of access the common bar can still prevent possession while the father already merits it. -/
theorem a_just_person_can_have_a_title_through_faith_while_a_common_barrier_still_prevents_entry
    {P : Type}
    (patriarch : P)
    (faithful merits personallyClear commonBar enters : P → Prop)
    (faith : faithful patriarch)
    (title : ∀ p, faithful p → merits p ∧ personallyClear p)
    (inherited : commonBar patriarch)
    (access : ∀ p, enters p → ¬ commonBar p) :
    (merits patriarch ∧ personallyClear patriarch) ∧ ¬ enters patriarch := ⟨title _ faith,fun h => access _ h inherited⟩

/-- III.49.5, arg. 2. The objector appeals to Elijah in 2 Kings 2. Assuming the ascent was to the very heaven of beatitude, any entrance earlier would exclude the interpretation that the Passion first gave access. -/
theorem a_prior_instance_of_entry_into_the_same_heaven_would_defeat_its_first_opening_at_the_passion
    {P : Type}
    (elijah : P)
    (enteredEarlier : P → Prop)
    (firstAtPassion : Prop)
    (ascent : enteredEarlier elijah)
    (priority : firstAtPassion → (∀ p, ¬ enteredEarlier p)) :
    ¬ firstAtPassion := fun h => priority h _ ascent

/-- III.49.5, ad 2. Aquinas distinguishes aerial and empyrean heaven, and treats Enoch’s terrestrial paradise separately. With these medieval cosmological identifications as premises one cannot infer entry to the abode of the blessed from Elijah’s ascent. -/
theorem an_ascent_to_the_aerial_heaven_does_not_entail_entry_into_the_abode_of_the_blessed
    {L : Type}
    (aerial empyrean : L)
    (destination : L)
    (abode : L → Prop)
    (kings : destination = aerial)
    (kinds : aerial ≠ empyrean)
    (heavenlyBeatitude : ∀ l, abode l → l = empyrean) :
    destination ≠ empyrean ∧ ¬ abode destination := by
  have distinction : destination ≠ empyrean := fun h => kinds (kings.symm.trans h)
  exact ⟨distinction,fun h => distinction (heavenlyBeatitude _ h)⟩

/-- III.49.5, arg. 3. Matthew 3 dates the opened heavens to Christ’s baptism. If this manifestation and the proposed later cause had to be the same dated event, their observed difference in time would rule out the identification. -/
theorem dating_the_opening_shown_at_baptism_earlier_would_settle_the_question_only_if_both_openings_were_identical
    {E T : Type}
    (jordan passion : E)
    (date : E → T)
    (sequence : date jordan ≠ date passion) :
    jordan ≠ passion := fun same => sequence (congrArg date same)

/-- III.49.5, ad 3. The reply explicitly invokes III.39.5 for the significance of the opening at baptism. The earlier result supplies both the heavenly source and the sign of access. To these the present reply adds the later Passion as the source of the baptismal effect. -/
theorem the_open_heavens_at_the_jordan_can_signify_an_access_whose_efficacy_is_referred_to_the_passion
    {E : Type}
    (jordan passion : E)
    (openHeaven heavenlyPower signifiesAccess : E → Prop)
    (efficacyFrom : E → E → Prop)
    (matthew : openHeaven jordan)
    (power : ∀ e, openHeaven e → heavenlyPower e)
    (sign : ∀ e, openHeaven e → signifiesAccess e)
    (derivation : efficacyFrom jordan passion) :
    (heavenlyPower jordan ∧ signifiesAccess jordan) ∧ efficacyFrom jordan passion := ⟨Aquinas.Tertia.the_opening_of_heaven_can_signify_access_for_those_baptized E jordan openHeaven heavenlyPower signifiesAccess matthew power sign,derivation⟩

/-- III.49.5, arg. 4. The objection invokes Micah 2 on one who ascends opening the way. The exclusion of the Passion requires that opening be uniquely attributable under one and the same description. -/
theorem making_all_work_of_opening_an_exclusive_action_of_the_ascension_would_exclude_the_passion
    {E : Type}
    (ascension passion : E)
    (opens : E → Prop)
    (micah : opens ascension)
    (different : ascension ≠ passion)
    (exclusive : ∀ a b, opens a → opens b → a = b) :
    ¬ opens passion := fun h => different (exclusive _ _ micah h)

/-- III.49.5, ad 4. The Passion merits entry and removes the bar. The Ascension introduces the members into possession. Their different contributions allow Micah’s image of the leader to be retained with both events in the explanation. -/
theorem removing_the_obstacle_and_leading_into_possession_can_be_assigned_to_distinct_events
    {E : Type}
    (passion ascension : E)
    (removesBarrier leadsIn contributes : E → Prop)
    (redemption : removesBarrier passion)
    (entrance : leadsIn ascension)
    (causeA : ∀ e, removesBarrier e → contributes e)
    (causeB : ∀ e, leadsIn e → contributes e)
    (events : passion ≠ ascension) :
    (contributes passion ∧ contributes ascension) ∧ ¬ (∀ a b, contributes a → contributes b → a = b) := by
  have a := causeA _ redemption
  have b := causeB _ entrance
  exact ⟨⟨a,b⟩,fun only => events (only _ _ a b)⟩

/-- III.49.5, s. c.. Hebrews 10:19 gives confidence of entrance into the holy places through Christ’s blood. The explanatory scilicet supplies the heavenly referent. Under this interpretive premise the confidence asserted applies to heavenly entry. -/
theorem the_holy_place_in_hebrews_is_given_a_heavenly_referent_in_the_argument_about_access
    {L : Type}
    (holyPlaces heaven : L)
    (mayConfidentlyEnter : L → Prop)
    (hebrews : mayConfidentlyEnter holyPlaces)
    (interpretation : holyPlaces = heaven) :
    mayConfidentlyEnter heaven := interpretation ▸ hebrews

/-- III.49.5, co.. Aquinas cites Numbers 35 as a figure. Under its text the refugee must remain until the high priest dies. Having permission to return after that death gives a change in eligibility. Its use as a figure of heavenly access is an interpretive premise additional to the rule in Numbers. -/
theorem the_death_of_the_high_priest_marks_the_change_in_eligibility_to_return_in_numbers
    {T : Type}
    (earlier later : T)
    (dead permittedHome : T → Prop)
    (living : ¬ dead earlier)
    (died : dead later)
    (untilDeath : ∀ t, permittedHome t → dead t)
    (afterward : ∀ t, dead t → permittedHome t) :
    (¬ permittedHome earlier ∧ permittedHome later) ∧ earlier ≠ later := by
  have earlierLimit : ¬ permittedHome earlier := fun h => living (untilDeath _ h)
  exact ⟨⟨earlierLimit,afterward _ died⟩,fun same => living (same.symm ▸ died)⟩

/-- III.49.6, arg. 1. The first objection transfers the unmerited knowledge of truth consequent on union to exaltation as such. This transfer is valid only on a further uniformity premise about those perfections. -/
theorem an_analogy_with_unmerited_knowledge_requires_equating_the_ground_of_every_kind_of_exaltation
    {G : Type}
    (knowledge exaltation : G)
    (fromUnion merited : G → Prop)
    (union : fromUnion knowledge)
    (parallel : fromUnion knowledge → fromUnion exaltation)
    (exclusive : ∀ g, fromUnion g → ¬ merited g) :
    ¬ merited exaltation := exclusive _ (parallel union)

/-- III.49.6, ad 1. Aquinas places the principle in the soul and the instrument in the body. A perfection presupposed by the act cannot arise only as the fruit of that act. Hence a merited bodily perfection and the presupposed perfection of the soul are distinguishable. -/
theorem what_is_already_the_principle_of_merit_can_be_distinguished_from_a_perfection_of_its_bodily_instrument
    {G : Type}
    (soulGood bodyGood : G)
    (prerequisite acquiredByAct : G → Prop)
    (principle : prerequisite soulGood)
    (priority : ∀ g, prerequisite g → ¬ acquiredByAct g)
    (recompense : acquiredByAct bodyGood) :
    ¬ acquiredByAct soulGood ∧ soulGood ≠ bodyGood := ⟨priority _ principle,fun same => priority _ principle (same.symm ▸ recompense)⟩

/-- III.49.6, arg. 2. The objection acknowledges merit from conception and unchanged charity. It takes the degree of charity as exhaustive of every ground of merit, on which additional reward under another description could never follow. -/
theorem the_same_intensity_of_charity_would_imply_identical_merit_if_intensity_were_the_only_measure
    {T : Type}
    (first later : T)
    (charity ground : T → Nat)
    (constant : charity first = charity later)
    (measure : ∀ a b, charity a = charity b → ground a = ground b) :
    ground first = ground later := measure _ _ constant

/-- III.49.6, ad 2. The reply adds the bodily recompense appropriate to a willingly borne suffering. III.34.3 has already derived distinct meritorious grounds under constant charity. Applying it to bodily exaltation exhibits the additional ground without a rise in the degree of the virtue. -/
theorem the_later_bodily_recompense_can_give_a_further_ground_for_exaltation_at_constant_charity
    {T G : Type}
    (first passion : T)
    (glory : G)
    (acts charity : T → Nat)
    (grounds : T → G → Prop)
    (bodilyRecompense : T → Prop)
    (increase : acts first < acts passion)
    (sameLove : charity first = charity passion)
    (early : grounds first glory)
    (later : grounds passion glory)
    (bodily : bodilyRecompense passion) :
    (∃ a b, a ≠ b ∧ grounds a glory ∧ grounds b glory) ∧ bodilyRecompense passion := by
  have pair := Aquinas.DegreesOfMeritItsSeveralGroundsAndTheFirstVision.one_reward_can_have_distinct_meritorious_grounds_without_an_increase_in_the_charity_of_the_agent first passion glory acts charity grounds increase sameLove early later
  exact ⟨pair.1,bodily⟩

/-- III.49.6, arg. 3. The objection draws on Augustine’s Letter 118 to Dioscorus. Augustine speaks of incorruption overflowing to the body in the final state. An additional premise about an immediate and invariable overflow would place the body’s full glory already at conception. -/
theorem assuming_an_immediate_overflow_would_place_the_bodys_glory_at_the_earlier_date_of_the_souls_glory
    {T : Type}
    (conception : T)
    (soulGlory bodyGlory : T → Prop)
    (beatitude : soulGlory conception)
    (immediate : ∀ t, soulGlory t → bodyGlory t) :
    bodyGlory conception := immediate _ beatitude

/-- III.49.6, ad 3. Thomas assigns immediate union with the Word to the soul and describes bodily glory as deferred. A stage at which the soul is glorious and the body remains passible defeats immediate universal overflow. It can precede a later stage with bodily glory. -/
theorem a_dispensation_as_to_the_time_of_bodily_glory_allows_the_soul_to_have_been_glorious_earlier
    {T : Type}
    (early later : T)
    (soulGlory bodyGlory passible : T → Prop)
    (union : soulGlory early)
    (mortalBody : passible early)
    (opposition : ∀ t, bodyGlory t → ¬ passible t)
    (laterGlory : bodyGlory later) :
    (soulGlory early ∧ ¬ bodyGlory early) ∧ bodyGlory later ∧ ¬ (∀ t, soulGlory t → bodyGlory t) := by
  have delayed : ¬ bodyGlory early := fun h => opposition _ h mortalBody
  exact ⟨⟨union,delayed⟩,laterGlory,fun all => delayed (all _ union)⟩

/-- III.49.6, s. c.. In Philippians 2 the conjunction propter quod identifies a ground of exaltation. Reading the prior clause about obedience unto death as its antecedent yields a determinate relation of ground and consequent. -/
theorem pauls_therefore_connects_the_exaltation_to_the_preceding_obedience
    {E : Type}
    (obedience preceding exaltation : E)
    (grounds : E → E → Prop)
    (conjunction : grounds preceding exaltation)
    (antecedent : preceding = obedience) :
    grounds obedience exaltation := antecedent ▸ conjunction

end Aquinas.PriorLoveOpenedAccessAndTheGloryOfTheBody
