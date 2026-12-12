import Scholasticism.Lombard.PassibilityAndFourStatesArguments
namespace Lombard

/-- III.17.1–2. Rational consent to the passion excludes rebellion even when a natural appetite recoils. SCTA pl-l3d17c1-d1e117, pl-l3d17c1-d1e120, pl-l3d17c2-d1e114, pl-l3d17c2-d1e117, pl-l3d17c2-d1e120, pl-l3d17c2-d1e132, pl-l3d17c2-d1e151, pl-l3d17c2-d1e160, pl-l3d17c2-d1e163, pl-l3d17c2-d1e181, pl-l3d17c2-d1e193, pl-l3d17c2-d1e211, pl-l3d17c2-d1e221. -/
theorem the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will {Event : Type}
    (passion : Event)
    (recoils accepts rebels : Event → Prop)
    (affect : recoils passion)
    (reason : accepts passion)
    (opposition : ∀ e, rebels e → ¬ accepts e) :
    (recoils passion ∧ ¬ rebels passion) ∧ ¬ (∀ e, recoils e → rebels e) := by
  have peace : ¬ rebels passion := fun h => opposition passion h reason
  exact ⟨⟨affect, peace⟩, fun all => peace (all passion affect)⟩

/-- III.17.2–3. The example can reach its purpose when the expressed request is ungranted. SCTA pl-l3d17c1-d1e117, pl-l3d17c2-d1e261, pl-l3d17c3-d1e135. -/
theorem a_request_that_is_not_granted_can_fulfill_the_intended_work_of_instruction {Prayer : Type}
    (cup : Prayer)
    (granted teaches fulfillsPurpose : Prayer → Prop)
    (unchanged : ¬ granted cup)
    (model : teaches cup)
    (endOfExample : ∀ p, teaches p → fulfillsPurpose p) :
    fulfillsPurpose cup ∧ ¬ (∀ p, fulfillsPurpose p → granted p) := by
  have achieved := endOfExample cup model
  exact ⟨achieved, fun all => unchanged (all cup achieved)⟩

/-- III.18.1–2. Number of meritorious acts and degree of the charity from which they proceed. SCTA pl-l3d18c1-d1e117, pl-l3d18c2-d1e117, pl-l3d18c2-d1e126. -/
theorem a_greater_number_of_meritorious_acts_does_not_require_a_greater_degree_of_charity {Stage : Type}
    (conception passion : Stage)
    (number degree : Stage → Nat)
    (more : number conception < number passion)
    (full : degree conception = degree passion) :
    number conception < number passion ∧ ¬ (∀ a b, number a < number b → degree a < degree b) := by
  refine ⟨more, ?_⟩
  intro monotone
  have grows := monotone conception passion more
  exact (Nat.ne_of_lt grows) full

/-- III.18.3. The resurrection can manifest a status that was already possessed. SCTA pl-l3d18c3-d1e117, pl-l3d18c3-d1e123, pl-l3d18c3-d1e138, pl-l3d18c3-d1e142, pl-l3d18c3-d1e148, pl-l3d18c3-d1e154. -/
theorem public_manifestation_of_the_divine_name_can_be_merited_without_meriting_filiation {Time : Type}
    (before after : Time)
    (isSon publiclyKnown : Time → Prop)
    (eternal : ∀ t, isSon t)
    (hidden : ¬ publiclyKnown before)
    (revealed : publiclyKnown after) :
    (isSon before ∧ ¬ publiclyKnown before) ∧ (isSon after ∧ publiclyKnown after) ∧ ¬ (∀ t, isSon t → publiclyKnown t) := by
  exact ⟨⟨eternal before, hidden⟩, ⟨eternal after, revealed⟩, fun all => hidden (all before (eternal before))⟩

/-- III.18.5. The uniqueness of the appointed offering differs from the possibility of a mode other than sacrifice. SCTA pl-l3d18c5-d1e146. -/
theorem the_unique_sufficient_offering_within_a_decree_is_not_an_absolute_limit_on_salvation {Way : Type}
    (cross other : Way)
    (offering sufficient possibleSaving : Way → Prop)
    (passion : offering cross ∧ sufficient cross)
    (unique : ∀ w, offering w → sufficient w → w = cross)
    (alternative : possibleSaving other)
    (otherMode : ¬ offering other) :
    (∀ w, offering w → sufficient w → w = cross) ∧ (∃ w, possibleSaving w ∧ w ≠ cross) := by
  exact ⟨unique, ⟨other, alternative, fun eq => otherMode (eq ▸ passion.1)⟩⟩

/-- III.17. Ambrose’s difficult wording is restricted to the manner of human speech and its appearance to hearers. SCTA pl-l3d17c3-d1e117, pl-l3d17c3-d1e132. -/
theorem speech_that_appears_to_express_doubt_need_not_signify_actual_doubt {Speaker : Type}
    (christ : Speaker)
    (appearsToDoubt trulyDoubts : Speaker → Prop)
    (manner : appearsToDoubt christ)
    (certainty : ¬ trulyDoubts christ) :
    ¬ (∀ p, appearsToDoubt p → trulyDoubts p) := by
  exact fun inference => certainty (inference christ manner)

/-- III.18. The two candidate beginnings both yield impassibility by the resurrection and differ on the intervening interval. SCTA pl-l3d18c1-d1e145, pl-l3d18c1-d1e148. -/
theorem uncertainty_about_the_instant_of_impassibility_preserves_the_bound_at_resurrection
    (separation resurrection onset : Nat)
    (dates : separation < resurrection)
    (candidates : onset = separation ∨ onset = resurrection) :
    onset ≤ resurrection ∧ (onset < resurrection ↔ onset = separation) := by
  omega

/-- III.18. Philippians relates the obedient humiliation to the glory of impassibility, and Lombard distinguishes the benefits to the members. SCTA pl-l3d18c1-d1e120. -/
theorem the_merit_of_the_passion_can_have_both_the_mediators_exaltation_and_his_members_release_as_its_effects {Person Good : Type}
    (christ member : Person)
    (impassibility redemption : Good)
    (obtainsByPassion : Person → Good → Prop)
    (humility : obtainsByPassion christ impassibility)
    (release : obtainsByPassion member redemption)
    (distinct : impassibility ≠ redemption) :
    (∃ p q x y, obtainsByPassion p x ∧ obtainsByPassion q y ∧ x ≠ y) ∧ ¬ (∀ p q x y, obtainsByPassion p x → obtainsByPassion q y → x = y) := by
  exact ⟨⟨christ, member, impassibility, redemption, humility, release, distinct⟩, fun rule => distinct (rule christ member impassibility redemption humility release)⟩

/-- III.17. Hilary reads the removal of the disciples’ terror as depending on Christ’s completion of the Passion. SCTA pl-l3d17c3-d1e135. -/
theorem hilarys_reading_of_the_cup_requires_the_passion_as_a_condition_of_the_disciples_release
    (petitionFulfilled deliverance drankCup : Prop)
    (objectOfPetition : petitionFulfilled → deliverance)
    (condition : deliverance → drankCup) :
    (petitionFulfilled → drankCup) ∧ ¬ (deliverance ∧ ¬ drankCup) := by
  exact ⟨fun fulfilled => condition (objectOfPetition fulfilled), fun h => h.2 (condition h.1)⟩

/-- III.18. Ambrose understands the name given in eternal generation, while Augustine speaks of its manifestation. SCTA pl-l3d18c3-d1e154. -/
theorem eternal_communication_of_a_natural_name_excludes_its_first_acquisition_as_a_reward_in_time {Time : Type}
    (before reward : Time)
    (hasNaturalName knownUnderName : Time → Prop)
    (generation : ∀ t, hasNaturalName t)
    (hidden : ¬ knownUnderName before)
    (publicReward : knownUnderName reward) :
    (hasNaturalName before ∧ ¬ knownUnderName before) ∧ (knownUnderName reward ∧ ¬ (¬ hasNaturalName before ∧ hasNaturalName reward)) := by
  have prior := generation before
  exact ⟨⟨prior, hidden⟩, publicReward, fun acquired => acquired.1 prior⟩

/-- III.17. In Augustine’s reading of John 21 Peter both shrinks from the distress and overcomes it willingly. SCTA pl-l3d17c2-d1e132. -/
theorem peters_martyrdom_and_christs_passion_exemplify_distinct_natural_and_rational_affects {Event : Type}
    (petersDeath passion : Event)
    (recoils accepts rebels : Event → Prop)
    (peter : recoils petersDeath ∧ accepts petersDeath)
    (christ : recoils passion ∧ accepts passion)
    (conflict : ∀ e, rebels e → ¬ accepts e) :
    (recoils petersDeath ∧ accepts petersDeath ∧ ¬ rebels petersDeath) ∧ (recoils passion ∧ accepts passion ∧ ¬ rebels passion) := by
  have apostle := the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will petersDeath recoils accepts rebels peter.1 peter.2 conflict
  have lord := the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will passion recoils accepts rebels christ.1 christ.2 conflict
  exact ⟨⟨apostle.1.1, peter.2, apostle.1.2⟩, lord.1.1, christ.2, lord.1.2⟩

/-- III.18. Augustine locates the rewarded exaltation in the form of the servant. Lombard explicitly traces the form of exaltation to the form of crucifixion. SCTA pl-l3d18c1-d1e120, pl-l3d18c1-d1e126, pl-l3d18c1-d1e145, pl-l3d18c3-d1e123. -/
theorem the_form_in_which_christ_suffers_is_the_form_in_which_he_receives_the_glory_of_resurrection {Person Nature Time : Type}
    (christ : Person)
    (human divine : Nature)
    (before after : Time)
    (suffersIn diedIn risenIn : Person → Nature → Prop)
    (impassible : Nature → Prop)
    (glory : Nature → Time → Prop)
    (passion : suffersIn christ human)
    (divinity : impassible divine)
    (integrity : ∀ p n, impassible n → ¬ suffersIn p n)
    (mortality : ∀ p n, diedIn p n → suffersIn p n)
    (restoration : ∀ p n, risenIn p n → diedIn p n)
    (resurrection : risenIn christ human ∨ risenIn christ divine)
    (reward : ∀ n, risenIn christ n → glory n after)
    (humbled : ¬ glory human before)
    (eternal : ∀ t, glory divine t) :
    (¬ glory human before ∧ glory human after) ∧ (glory divine before ∧ glory divine after) ∧ (diedIn christ human ∧ ¬ risenIn christ divine) ∧ ¬ (∀ n, glory n after → ¬ glory n before) := by
  have incarnate := the_human_nature_in_which_christ_dies_and_rises_is_distinguished_from_the_impassible_divinity christ human divine suffersIn diedIn risenIn impassible passion divinity integrity mortality restoration resurrection
  have risen := reward human incarnate.2.1.1
  exact ⟨⟨humbled, risen⟩, ⟨eternal before, eternal after⟩, ⟨incarnate.2.1.2, incarnate.2.2⟩, fun universal => universal divine (eternal after) (eternal before)⟩

/-- III.18. Two uses of Ambrosiaster’s commentary belong to one exposition of Philippians. The extent of humility’s reward is illustrated by a temporal exaltation. The Son’s natural name was already his. SCTA pl-l3d18c1-d1e136, pl-l3d18c3-d1e138, pl-l3d18c3-d1e142, pl-l3d18c3-d1e154. -/
theorem the_reward_of_humility_exhibits_the_natural_name_which_was_already_the_sons_before_the_passion {Time : Type}
    (before reward : Time)
    (hasNaturalName knownUnderName humbled exalted : Time → Prop)
    (generation : ∀ t, hasNaturalName t)
    (hidden : ¬ knownUnderName before)
    (obedience : humbled before)
    (rewardRule : humbled before → exalted reward)
    (display : ∀ t, exalted t → knownUnderName t) :
    (humbled before ∧ exalted reward) ∧ (hasNaturalName before ∧ ¬ knownUnderName before) ∧ (knownUnderName reward ∧ ¬ (¬ hasNaturalName before ∧ hasNaturalName reward)) := by
  have elevated := rewardRule obedience
  have interpretation := eternal_communication_of_a_natural_name_excludes_its_first_acquisition_as_a_reward_in_time before reward hasNaturalName knownUnderName generation hidden (display reward elevated)
  exact ⟨⟨obedience, elevated⟩, interpretation⟩

/-- III.18. Gregory interprets the hammered lampstand as Christ. His body advances to immortality, while the virtues of the soul have no room to increase, and his members may grow under the blows. The marginal Exodus gloss and both scholastic sources say merit of the soul. SCTA pl-l3d18c2-d1e120. -/
theorem the_hammered_lampstand_allows_bodily_and_ecclesial_progress_while_the_virtue_of_christs_soul_is_already_full {Stage : Type}
    (first later : Stage)
    (bodilyGlory memberGrowth soulVirtue : Stage → Nat)
    (fullness : Nat)
    (body : bodilyGlory first < bodilyGlory later)
    (member : memberGrowth first < memberGrowth later)
    (perfect : soulVirtue first = fullness)
    (bound : ∀ t, soulVirtue t ≤ fullness)
    (noLoss : soulVirtue first ≤ soulVirtue later) :
    (bodilyGlory first < bodilyGlory later ∧ memberGrowth first < memberGrowth later) ∧ soulVirtue first = soulVirtue later ∧ ¬ (∀ s t, memberGrowth s < memberGrowth t → soulVirtue s < soulVirtue t) := by
  have stable : soulVirtue first = soulVirtue later := Nat.le_antisymm noLoss (perfect.symm ▸ bound later)
  exact ⟨⟨body, member⟩, stable, fun all => (Nat.ne_of_lt (all first later member)) stable⟩

/-- III.18. Lombard distinguishes equal meriting power and additional meritorious acts. From the perfected obedience present from the beginning he concludes that the rewards of glory named after the Passion could already have been merited at conception. SCTA pl-l3d18c2-d1e117, pl-l3d18c2-d1e126. -/
theorem a_new_meritorious_act_at_the_passion_need_not_first_establish_a_reward_already_merited_from_conception {Stage Reward : Type}
    (conception passion : Stage)
    (number degree : Stage → Nat)
    (desertsAt : Stage → Reward → Prop)
    (groundedIn : Nat → Reward → Prop)
    (increase : number conception < number passion)
    (full : degree conception = degree passion)
    (measure : ∀ t r, desertsAt t r ↔ groundedIn (degree t) r) :
    (number conception < number passion ∧ ¬ (∀ a b, number a < number b → degree a < degree b)) ∧ (∀ r, desertsAt passion r ↔ desertsAt conception r) ∧ ¬ (∃ r, desertsAt passion r ∧ ¬ desertsAt conception r) := by
  have counts := a_greater_number_of_meritorious_acts_does_not_require_a_greater_degree_of_charity conception passion number degree increase full
  have rewards : ∀ r, desertsAt passion r ↔ desertsAt conception r := by
    intro r
    rw [measure passion r, measure conception r, full]
  exact ⟨counts, rewards, fun ⟨r, now, earlier⟩ => earlier ((rewards r).1 now)⟩

/-- III.18. The reported position restricts meriting to benefit for the members. Philippians also supplies bodily exaltation as a good of the mediator himself. Distinction both of beneficiary and of benefit defeats the proposed restriction. SCTA pl-l3d18c1-d1e117, pl-l3d18c1-d1e120. -/
theorem a_reward_of_bodily_glory_for_the_mediator_rules_out_the_claim_that_he_merited_only_for_his_members {Person Good : Type}
    (christ member : Person)
    (impassibility redemption : Good)
    (obtainsByPassion : Person → Good → Prop)
    (memberAsBeneficiary : Person → Prop)
    (humility : obtainsByPassion christ impassibility)
    (release : obtainsByPassion member redemption)
    (different : impassibility ≠ redemption)
    (roles : ¬ memberAsBeneficiary christ ∧ memberAsBeneficiary member) :
    (∃ p q x y, obtainsByPassion p x ∧ obtainsByPassion q y ∧ x ≠ y) ∧ ¬ (∀ p x, obtainsByPassion p x → memberAsBeneficiary p) ∧ (christ ≠ member ∧ impassibility ≠ redemption) := by
  have ends := the_merit_of_the_passion_can_have_both_the_mediators_exaltation_and_his_members_release_as_its_effects christ member impassibility redemption obtainsByPassion humility release different
  exact ⟨ends.1, fun onlyMembers => roles.1 (onlyMembers christ impassibility humility), ⟨fun same => roles.1 (same.symm ▸ roles.2), different⟩⟩

/-- III.17. The saying assigned to Jerome corresponds to the condensed gloss on Mark. Bede on Mark 14:38 gives the fuller contrast and names the adversaries’ one operation as well as their one will. Lombard distinguishes rational consent within the humanity from its natural aversion to death. SCTA pl-l3d17c2-d1e181. -/
theorem bedes_distinction_of_what_flesh_declines_and_what_the_divine_will_purposes_is_compatible_with_rational_consent {Respect Event : Type}
    (humanAffect divinePurpose : Respect)
    (passion : Event)
    (willsIn : Respect → Event → Prop)
    (recoils accepts rebels : Event → Prop)
    (avoidance : ¬ willsIn humanAffect passion)
    (economy : willsIn divinePurpose passion)
    (sensible : recoils passion)
    (rational : accepts passion)
    (opposition : ∀ e, rebels e → ¬ accepts e) :
    (humanAffect ≠ divinePurpose ∧ ¬ (∀ e, willsIn humanAffect e ↔ willsIn divinePurpose e)) ∧ (recoils passion ∧ accepts passion ∧ ¬ rebels passion) := by
  have peace := the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will passion recoils accepts rebels sensible rational opposition
  refine ⟨⟨?_,fun agree => avoidance ((agree passion).2 economy)⟩,peace.1.1,rational,peace.1.2⟩
  intro same
  exact avoidance (same ▸ economy)

/-- III.17. Ambrose invokes Christ’s efficacious I will at the leper’s healing and the comprehensive saying of John 16:15. The Master carries over the latter; the extended original argues from a common operation as well as nature. The natural human will assumed in the Incarnation remains distinct. SCTA pl-l3d17c2-d1e221. -/
theorem the_will_by_which_the_leper_is_cleansed_can_be_the_one_divine_will_of_the_father_and_the_son {Person Will Event : Type}
    (father son : Person)
    (paternal assumed : Will)
    (cleansing : Event)
    (divineWill : Person → Will)
    (hasInDeity : Person → Will → Prop)
    (effective : Will → Event → Prop)
    (paternalWill : divineWill father = paternal)
    (owns : hasInDeity father paternal)
    (shared : ∀ w, hasInDeity father w → hasInDeity son w)
    (unique : ∀ w, hasInDeity son w → divineWill son = w)
    (heals : effective (divineWill son) cleansing)
    (human : assumed ≠ divineWill father) :
    (divineWill father = divineWill son ∧ effective (divineWill father) cleansing) ∧ (assumed ≠ divineWill son ∧ hasInDeity son paternal) := by
  have possessed := shared paternal owns
  have one := paternalWill.trans (unique paternal possessed).symm
  exact ⟨⟨one,one ▸ heals⟩,fun same => human (same.trans one.symm),possessed⟩

/-- III.17. Macarius explicitly affirms one will and one theandric operation in the council’s acts. The definition distinguishes two natural wills and two operations in one person. The proof states the formal premise that each natural principle belongs to its corresponding nature and distinguishes nature from acting subject. SCTA pl-l3d17c2-d1e258. -/
theorem the_two_natural_wills_and_operations_confessed_against_macarius_can_belong_to_one_and_the_same_acting_person {Person Nature Will Operation End : Type}
    (christ : Person)
    (divine human : Nature)
    (purpose : End)
    (will : Nature → Will)
    (operation : Nature → Operation)
    (natureOfWill : Will → Nature)
    (natureOfOperation : Operation → Nature)
    (agent : Operation → Person)
    (wills : Will → End → Prop)
    (natures : human ≠ divine)
    (properWill : ∀ n, natureOfWill (will n) = n)
    (properAct : ∀ n, natureOfOperation (operation n) = n)
    (oneSubject : agent (operation human) = christ ∧ agent (operation divine) = christ)
    (concord : wills (will human) purpose ∧ wills (will divine) purpose) :
    (will human ≠ will divine ∧ operation human ≠ operation divine) ∧ (agent (operation human) = agent (operation divine) ∧ wills (will human) purpose ∧ wills (will divine) purpose) ∧ ¬ (∀ n m, agent (operation n) = agent (operation m) → operation n = operation m) := by
  have w : will human ≠ will divine := fun same => natures ((properWill human).symm.trans ((congrArg natureOfWill same).trans (properWill divine)))
  have o : operation human ≠ operation divine := fun same => natures ((properAct human).symm.trans ((congrArg natureOfOperation same).trans (properAct divine)))
  have one := oneSubject.1.trans oneSubject.2.symm
  exact ⟨⟨w,o⟩,⟨one,concord⟩,fun collapse => o (collapse human divine one)⟩

/-- III.18. The first possibility is an originally glorious assumption. The second starts from the assumed mortal condition. In that condition the presence of the virtues entails meriting glory. Reaching glory without the Passion remains distinguishable from reaching it without any meritorious virtue. SCTA pl-l3d18c4-d1e117, pl-l3d18c4-d1e120. -/
theorem assuming_a_glorious_humanity_at_the_outset_and_reaching_glory_from_a_passible_life_are_distinct_possibilities {History : Type}
    (originallyGlorious mortalWithoutPassion : History)
    (possible passible initialGlory reachesGlory human fullness meritsGlory passion : History → Prop)
    (fromOutset : possible originallyGlorious ∧ human originallyGlorious ∧ initialGlory originallyGlorious)
    (alternative : possible mortalWithoutPassion ∧ human mortalWithoutPassion ∧ passible mortalWithoutPassion ∧ reachesGlory mortalWithoutPassion ∧ ¬ passion mortalWithoutPassion)
    (gift : ∀ h, human h → fullness h)
    (virtue : ∀ h, passible h → fullness h → meritsGlory h)
    (impassible : ∀ h, initialGlory h → ¬ passible h) :
    (possible originallyGlorious ∧ initialGlory originallyGlorious ∧ ¬ passible originallyGlorious) ∧ (possible mortalWithoutPassion ∧ reachesGlory mortalWithoutPassion ∧ meritsGlory mortalWithoutPassion ∧ ¬ passion mortalWithoutPassion) ∧ (originallyGlorious ≠ mortalWithoutPassion ∧ ¬ (∃ h, human h ∧ passible h ∧ reachesGlory h ∧ ¬ meritsGlory h)) := by
  have spared := impassible originallyGlorious fromOutset.2.2
  have merit := virtue mortalWithoutPassion alternative.2.2.1 (gift mortalWithoutPassion alternative.2.1)
  refine ⟨⟨fromOutset.1,fromOutset.2.2,spared⟩,⟨alternative.1,alternative.2.2.2.1,merit,alternative.2.2.2.2⟩,?_,?_⟩
  · exact fun same => spared (same.symm ▸ alternative.2.2.1)
  · rintro ⟨h,man,suffering,_,missing⟩
    exact missing (virtue h suffering (gift h man))

/-- III.18. When comparing what was merited before and at the Passion, the Master restricts his own already-merited goods to the mediator as beneficiary. The disciples’ entrance supplies a counterexample to extending this equivalence to everyone. SCTA pl-l3d18c4-d1e120, pl-l3d18c5-d1e117. -/
theorem what_the_mediator_previously_merited_for_himself_does_not_exhaust_what_his_passion_merited_for_his_members {Stage Person Good : Type}
    (conception passion : Stage)
    (christ disciple : Person)
    (entry : Good)
    (number degree : Stage → Nat)
    (merited : Stage → Person → Good → Prop)
    (groundedIn : Nat → Good → Prop)
    (increase : number conception < number passion)
    (full : degree conception = degree passion)
    (personalMeasure : ∀ t g, merited t christ g ↔ groundedIn (degree t) g)
    (closed : ¬ merited conception disciple entry)
    (opened : merited passion disciple entry) :
    (∀ g, merited passion christ g ↔ merited conception christ g) ∧ (christ ≠ disciple ∧ merited passion disciple entry ∧ ¬ merited conception disciple entry) ∧ ¬ (∀ x g, merited passion x g → merited conception x g) := by
  have prior := a_new_meritorious_act_at_the_passion_need_not_first_establish_a_reward_already_merited_from_conception conception passion number degree (fun t => merited t christ) groundedIn increase full personalMeasure
  have personal := prior.2.1
  have distinct : christ ≠ disciple := by
    intro same
    subst disciple
    exact closed ((personal entry).1 opened)
  exact ⟨personal,⟨distinct,opened,closed⟩,fun all => closed (all disciple entry opened)⟩

/-- III.18. Each other candidate is a debtor whose virtue scarcely suffices for himself. A single debtor restricted to his own case cannot meet the decree’s common requirement for even two distinct beneficiaries. This excludes the other candidates without postulating uniqueness. SCTA pl-l3d18c5-d1e123. -/
theorem private_sufficiency_for_another_debtors_own_case_cannot_make_that_debtor_the_offering_for_the_whole_people {Person : Type}
    (christ first second : Person)
    (debtor member : Person → Prop)
    (covers : Person → Person → Prop)
    (people : member first ∧ member second)
    (distinct : first ≠ second)
    (debt : ∀ offerer, offerer ≠ christ → debtor offerer)
    (privateLimit : ∀ offerer beneficiary, debtor offerer → covers offerer beneficiary → beneficiary = offerer)
    (adequate : ∀ beneficiary, member beneficiary → covers christ beneficiary) :
    (∀ offerer, (∀ beneficiary, member beneficiary → covers offerer beneficiary) ↔ offerer = christ) ∧ ¬ debtor christ := by
  have cannot : ∀ offerer, debtor offerer → ¬ (∀ beneficiary, member beneficiary → covers offerer beneficiary) := by
    intro offerer owes all
    have one := privateLimit offerer first owes (all first people.1)
    have two := privateLimit offerer second owes (all second people.2)
    exact distinct (one.trans two.symm)
  refine ⟨?_, fun owes => cannot christ owes adequate⟩
  intro offerer
  constructor
  · intro coversAll
    by_contra different
    exact cannot offerer (debt offerer different) coversAll
  · intro same
    subst offerer
    exact adequate

/-- III.18. Ambrosiaster on Romans 5:14 gives the one-Adam/one-Christ divine purpose. The Master supplies the comparative argument from the enjoyment of forbidden fruit and the endurance of the bitterness of death, together with its scope for Christ’s own. SCTA pl-l3d18c5-d1e123. -/
theorem the_greater_humility_of_christs_offering_answers_adams_pride_within_the_scope_of_the_decree {Person : Type}
    (adam christ : Person)
    (belongs barred opens cancels : Person → Person → Prop)
    (wound remedy threshold : Nat)
    (fall : ∀ p, belongs adam p → barred adam p)
    (measure : threshold ≤ wound)
    (greater : wound < remedy)
    (decree : threshold ≤ remedy → (∀ p, belongs christ p → opens christ p ∧ cancels christ p)) :
    (threshold < remedy ∧ (∀ p, belongs christ p → opens christ p ∧ cancels christ p)) ∧ (∀ p, belongs adam p → belongs christ p → barred adam p ∧ opens christ p ∧ cancels christ p) := by
  have exceeds := Nat.lt_of_le_of_lt measure greater
  have access := decree (Nat.le_of_lt exceeds)
  exact ⟨⟨exceeds,access⟩,fun p old new => ⟨fall p old,access p new⟩⟩

/-- III.18. The Master compares the Christian return to the homeland with Numbers 35:25–28. Refuge gave the fugitive a place of safety before the high priest died. The death lifted the restriction on return to his own land. This concerns permission, not the time at which a refugee actually returned. SCTA pl-l3d18c5-d1e146. -/
theorem the_high_priests_death_changes_the_refugees_right_of_return_under_the_law_of_the_city_of_refuge {Person Stage : Type}
    (fugitive : Person)
    (before after : Stage)
    (sheltered canReturn : Person → Stage → Prop)
    (priestHasDied : Stage → Prop)
    (shelter : sheltered fugitive before ∧ sheltered fugitive after)
    (earlier : ¬ priestHasDied before)
    (later : priestHasDied after)
    (statute : ∀ p t, sheltered p t → (canReturn p t ↔ priestHasDied t)) :
    (sheltered fugitive before ∧ ¬ canReturn fugitive before ∧ canReturn fugitive after) ∧ before ≠ after ∧ ¬ (∀ p t, sheltered p t → canReturn p t) := by
  have stayed : ¬ canReturn fugitive before := fun returned => earlier ((statute fugitive before shelter.1).1 returned)
  have free := (statute fugitive after shelter.2).2 later
  exact ⟨⟨shelter.1,stayed,free⟩,fun same => earlier (same.symm ▸ later),fun all => stayed (all fugitive before shelter.1)⟩

end Lombard
