import Scholasticism.Lombard.SignsAndPermissionArguments
namespace Lombard

/-- I.47.1 §§3–4 and 2 §§1–3 return expressly to the signs of will and the I.46 distinction between permission and authorship. -/
theorem disobedience_can_be_permitted_without_being_an_act_of_divine_authorship {Action : Type}
    (violation : Action)
    (occurs positiveWill prevents authors permits forbidden : Action → Prop)
    (actual : occurs violation)
    (notAuthor : ¬ authors violation)
    (creation : ∀ x, positiveWill x → authors x)
    (prevention : ∀ x, prevents x → ¬ occurs x)
    (permission : permits violation)
    (prohibition : forbidden violation) :
    (forbidden violation ∧ permits violation) ∧ ¬ positiveWill violation ∧ ¬ prevents violation := by
  have distinction := a_will_to_permit_an_event_need_not_be_a_will_to_cause_it violation occurs positiveWill prevents authors permits actual notAuthor creation prevention permission
  exact ⟨⟨prohibition, distinction.1⟩, distinction.2⟩

/-- I.47.3 repeats the command to Abraham from I.45.7, while adding instruction about justice as an end of a command. -/
theorem a_command_can_make_justice_known_without_decreeing_its_completion {Action : Type}
    (immolation : Action)
    (commands decrees occurs teaches : Action → Prop)
    (command : commands immolation)
    (spared : ¬ occurs immolation)
    (efficacy : ∀ a, decrees a → occurs a)
    (instruction : ∀ a, commands a → teaches a) :
    teaches immolation ∧ ¬ (∀ a, commands a → decrees a) := by
  have test := command_to_abraham_is_not_a_decree_of_completion immolation commands decrees occurs command spared efficacy
  exact ⟨instruction immolation command, test.2⟩

/-- I.48.1 §2. A fitting object is insufficient when the will of a human agent is directed to a wrong end. -/
theorem a_fitting_object_without_a_right_end_does_not_suffice_for_good_will {Intention : Type}
    (choice : Intention)
    (fitting rightEnd good : Intention → Prop)
    (object : fitting choice)
    (distorted : ¬ rightEnd choice)
    (norm : ∀ i, good i → rightEnd i) :
    fitting choice ∧ ¬ good choice := by
  exact ⟨object, fun worthy => distorted (norm choice worthy)⟩

/-- I.48.2 §§1–2. The distinctions about permitting a fault in I.46 apply while the redemptive Passion is positively willed. -/
theorem willing_the_redemptive_passion_does_not_include_willing_the_culpable_act {Action : Type}
    (passion fault : Action)
    (occurs positiveWill prevents authors permits : Action → Prop)
    (redemption : positiveWill passion)
    (actual : occurs fault)
    (notAuthor : ¬ authors fault)
    (creation : ∀ a, positiveWill a → authors a)
    (prevention : ∀ a, prevents a → ¬ occurs a)
    (permission : permits fault) :
    positiveWill passion ∧ ¬ positiveWill fault ∧ passion ≠ fault := by
  have allowed := a_will_to_permit_an_event_need_not_be_a_will_to_cause_it fault occurs positiveWill prevents authors permits actual notAuthor creation prevention permission
  exact ⟨redemption, allowed.2.1, fun same => allowed.2.1 (same ▸ redemption)⟩

/-- I.48.4 §§1–2. A saint’s suffering may profit others while the work of redemption belongs uniquely to Christ. -/
theorem a_martyrs_suffering_can_benefit_others_without_redeeming_them {Suffering : Type}
    (paul christ : Suffering)
    (benefits redeems : Suffering → Prop)
    (profit : benefits paul)
    (distinct : paul ≠ christ)
    (unique : ∀ s, redeems s → s = christ) :
    benefits paul ∧ ¬ redeems paul := by
  exact ⟨profit, fun redemption => distinct (unique paul redemption)⟩

/-- I.47. Augustine distinguishes fulfillment by the agent’s obedience from fulfillment concerning one who sins. SCTA pll1d47c1-d1e3518. -/
theorem pardon_of_the_penitent_and_judgment_of_the_persistent_are_alternative_fulfilments_concerning_the_sinner {Person : Type}
    (penitent persistent : Person)
    (sinned repents persists pardoned judged fulfilled : Person → Prop)
    (first : sinned penitent ∧ repents penitent)
    (second : sinned persistent ∧ persists persistent)
    (mercy : ∀ p, sinned p → repents p → pardoned p)
    (justice : ∀ p, sinned p → persists p → judged p)
    (accomplishment : ∀ p, pardoned p ∨ judged p → fulfilled p) :
    (pardoned penitent ∧ fulfilled penitent) ∧ (judged persistent ∧ fulfilled persistent) := by
  have forgiven := mercy penitent first.1 first.2
  have sentence := justice persistent second.1 second.2
  exact ⟨⟨forgiven, accomplishment penitent (Or.inl forgiven)⟩, sentence, accomplishment persistent (Or.inr sentence)⟩

/-- I.48. The martyr’s hope of reward and compassionate concern for escape are both examples of right intention. SCTA pll1d48c4-d1e3519. -/
theorem two_pious_wills_can_seek_opposed_outcomes_for_paul_on_account_of_different_right_ends {Intention : Type}
    (reward compassion : Intention)
    (wantsSuffering hasRightEnd good : Intention → Prop)
    (rewardEnd : hasRightEnd reward)
    (rescueEnd : hasRightEnd compassion)
    (assent : wantsSuffering reward)
    (dissent : ¬ wantsSuffering compassion)
    (assessment : ∀ i, hasRightEnd i → good i) :
    (good reward ∧ good compassion) ∧ (wantsSuffering reward ∧ ¬ wantsSuffering compassion) ∧ ¬ (∀ i j, good i → good j → (wantsSuffering i ↔ wantsSuffering j)) := by
  have first := assessment reward rewardEnd
  have second := assessment compassion rescueEnd
  exact ⟨⟨first, second⟩, ⟨assent, dissent⟩, fun all => dissent ((all reward compassion first second).1 assent)⟩

/-- I.47. Fulfillment by the agent and concerning the agent. SCTA pll1d47c1-d1e3518. -/
theorem fulfilling_a_command_by_obedience_differs_from_being_the_subject_of_its_pardon_or_judgment {Person : Type}
    (obedient penitent persistent : Person)
    (sinned repents persists pardoned judged fulfilled obeys byAgent : Person → Prop)
    (first : sinned penitent ∧ repents penitent)
    (second : sinned persistent ∧ persists persistent)
    (mercy : ∀ p, sinned p → repents p → pardoned p)
    (justice : ∀ p, sinned p → persists p → judged p)
    (plan : ∀ p, pardoned p ∨ judged p → fulfilled p)
    (service : obeys obedient)
    (agency : ∀ p, byAgent p ↔ obeys p)
    (refusal : ¬ obeys persistent) :
    (byAgent obedient ∧ pardoned penitent ∧ fulfilled penitent) ∧ (judged persistent ∧ fulfilled persistent ∧ ¬ byAgent persistent) ∧ ¬ (∀ p, fulfilled p → byAgent p) := by
  have cases := pardon_of_the_penitent_and_judgment_of_the_persistent_are_alternative_fulfilments_concerning_the_sinner penitent persistent sinned repents persists pardoned judged fulfilled first second mercy justice plan
  have refuses : ¬ byAgent persistent := fun h => refusal ((agency persistent).1 h)
  exact ⟨⟨(agency obedient).2 service,cases.1⟩,⟨cases.2.1,cases.2.2,refuses⟩,fun all => refuses (all persistent cases.2.2)⟩

/-- I.47. The creature’s disobedience and the use of its deed. SCTA pll1d47c1-d1e3530. -/
theorem the_good_use_of_a_creatures_act_and_its_opposition_to_a_precept_can_hold_under_one_permission {Act Fruit : Type}
    (violation : Act)
    (outcome : Fruit)
    (occurs willed prevents authors permits forbidden : Act → Prop)
    (serves : Act → Fruit → Prop)
    (good : Fruit → Prop)
    (actual : occurs violation)
    (noAuthor : ¬ authors violation)
    (positive : ∀ x, willed x → authors x)
    (negative : ∀ x, prevents x → ¬ occurs x)
    (leave : permits violation)
    (precept : forbidden violation)
    (useOf : serves violation outcome)
    (fruit : good outcome) :
    ((forbidden violation ∧ permits violation) ∧ ¬ willed violation ∧ ¬ prevents violation) ∧ (∃ y, serves violation y ∧ good y) := by
  have p := disobedience_can_be_permitted_without_being_an_act_of_divine_authorship violation occurs willed prevents authors permits forbidden actual noAuthor positive negative leave precept
  exact ⟨p,⟨outcome,useOf,fruit⟩⟩

/-- I.47. The works of men in the Latin Psalter. SCTA pll1d47c2-d1e3513. -/
theorem the_psalms_works_of_men_can_be_outside_positive_approval_and_still_fall_within_voluntary_permission {Act Reality : Type}
    (fault : Act)
    (permission pleasure : Reality)
    (human permitted approved : Act → Prop)
    (eternal : Reality → Prop)
    (signifies : Reality → Reality → Prop)
    (work : human fault)
    (leave : permitted fault)
    (defect : ¬ approved fault)
    (reference : signifies permission pleasure)
    (temporal : ¬ eternal permission)
    (lasting : eternal pleasure) :
    (human fault ∧ permitted fault ∧ ¬ approved fault) ∧ (signifies permission pleasure ∧ permission ≠ pleasure) ∧ ¬ (∀ x, ¬ approved x → ¬ permitted x) := by
  have p := a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct permission pleasure eternal signifies reference temporal lasting
  exact ⟨⟨work,leave,defect⟩,p,fun all => all fault defect leave⟩

/-- I.47. How the sale of Joseph serves the end his brothers opposed. SCTA pll1d47c2-d1e3560. -/
theorem the_brothers_sale_of_joseph_furthers_the_very_outcome_they_sought_to_avoid {Event : Type}
    (sale inEgypt advancement grain famine approach homage : Event)
    (happens intendedAvoid intendedProduce : Event → Prop)
    (deed : happens sale)
    (transport : happens sale → happens inEgypt)
    (rise : happens inEgypt → happens advancement)
    (office : happens advancement → happens grain)
    (scarcity : happens famine)
    (visit : happens grain → happens famine → happens approach)
    (bow : happens approach → happens homage)
    (plan : intendedAvoid homage)
    (opposed : ∀ e, intendedAvoid e → ¬ intendedProduce e) :
    (happens inEgypt ∧ happens grain ∧ happens homage) ∧ (intendedAvoid homage ∧ ¬ intendedProduce homage) ∧ ¬ (∀ e, intendedAvoid e → ¬ happens e) := by
  have egypt := transport deed
  have stores := office (rise egypt)
  have outcome := bow (visit stores scarcity)
  exact ⟨⟨egypt,stores,outcome⟩,⟨plan,opposed homage plan⟩,fun all => all homage plan outcome⟩

/-- I.47. Gregory’s qualification about human schemes. SCTA pll1d47c2-d1e3579. -/
theorem the_fact_that_a_scheme_furthers_an_opposed_end_neither_makes_its_agent_obedient_nor_means_every_scheme_succeeds {Scheme : Type}
    (used thwarted : Scheme)
    (wrong endsDone servesOrder guilty : Scheme → Prop)
    (intents : wrong used ∧ wrong thwarted)
    (completed : endsDone used)
    (restrained : ¬ endsDone thwarted)
    (service : servesOrder used)
    (blame : ∀ s, wrong s → guilty s) :
    (servesOrder used ∧ endsDone used ∧ guilty used) ∧ (¬ endsDone thwarted ∧ guilty thwarted) ∧ ¬ (∀ s, wrong s → endsDone s) := by
  exact ⟨⟨service,completed,blame used intents.1⟩,⟨restrained,blame thwarted intents.2⟩,fun all => restrained (all thwarted intents.2)⟩

/-- I.47. An evil borne and a just judgment imposed. SCTA pll1d47c2-d1e3584. -/
theorem the_punishment_which_is_an_evil_for_the_recipient_can_be_just_without_making_the_judge_morally_evil {Sentence : Type}
    (penalty : Sentence)
    (sufferedEvil due just badJudgment : Sentence → Prop)
    (hardship : sufferedEvil penalty)
    (desert : due penalty)
    (equity : ∀ s, due s → just s)
    (quality : ∀ s, just s → ¬ badJudgment s) :
    (sufferedEvil penalty ∧ just penalty ∧ ¬ badJudgment penalty) ∧ ¬ (∀ s, sufferedEvil s → badJudgment s) := by
  have right := equity penalty desert
  have good := quality penalty right
  exact ⟨⟨hardship,right,good⟩,fun all => good (all penalty hardship)⟩

/-- I.47. A command addressed to all and the response of each. SCTA pll1d47c3-d1e3519. -/
theorem a_universal_command_can_reveal_justice_to_all_while_only_some_adhere_to_what_it_prescribes {Person : Type}
    (faithful resistant : Person)
    (commanded obeys knows excusedByIgnorance rewarded judged intended : Person → Prop)
    (universality : ∀ p, commanded p)
    (instruction : ∀ p, commanded p → knows p)
    (awareness : ∀ p, knows p → ¬ excusedByIgnorance p)
    (responses : obeys faithful ∧ ¬ obeys resistant)
    (award : ∀ p, obeys p → rewarded p)
    (penalty : ∀ p, commanded p → ¬ obeys p → judged p)
    (efficacy : ∀ p, intended p → obeys p) :
    (rewarded faithful ∧ judged resistant ∧ ¬ excusedByIgnorance resistant) ∧ ¬ (∀ p, commanded p → intended p) := by
  have known := instruction resistant (universality resistant)
  exact ⟨⟨award faithful responses.1,penalty resistant (universality resistant) responses.2,awareness resistant known⟩,fun all => responses.2 (efficacy resistant (all resistant (universality resistant)))⟩

/-- I.48. What it is fitting for this person to will. SCTA pll1d48c1-d1e3541. -/
theorem a_good_thing_can_be_unfitting_for_this_agent_and_a_fitting_thing_can_be_willed_to_a_wrong_end {Intention : Type}
    (unsuitable misdirected : Intention)
    (valuable fitting rightEnd upright : Intention → Prop)
    (objects : valuable unsuitable ∧ valuable misdirected)
    (roles : ¬ fitting unsuitable ∧ fitting misdirected)
    (wrong : ¬ rightEnd misdirected)
    (office : ∀ i, upright i → fitting i)
    (purpose : ∀ i, upright i → rightEnd i) :
    (valuable unsuitable ∧ ¬ upright unsuitable) ∧ (valuable misdirected ∧ fitting misdirected ∧ ¬ upright misdirected) ∧ unsuitable ≠ misdirected := by
  have second := a_fitting_object_without_a_right_end_does_not_suffice_for_good_will misdirected fitting rightEnd upright roles.2 wrong purpose
  exact ⟨⟨objects.1,fun h => roles.1 (office unsuitable h)⟩,⟨objects.2,second⟩,fun eq => roles.1 (eq ▸ roles.2)⟩

/-- I.48. Knowing the sitting and rising of the speaker. SCTA pll1d48c2-d1e3519. -/
theorem the_approval_expressed_by_knowing_my_sitting_depends_on_the_sense_and_speaker_of_the_psalm {Act : Type}
    (sitting passion fault : Act)
    (judged known approved : Act → Prop)
    (voice : sitting = passion)
    (reading : approved sitting)
    (verdict : judged fault)
    (justice : ∀ x, judged x → known x)
    (culpability : ¬ approved fault) :
    (approved passion ∧ known fault) ∧ passion ≠ fault ∧ ¬ (∀ x, known x → approved x) := by
  have limit := judgment_of_an_unapproved_fault_requires_knowledge_of_it fault judged known approved verdict justice culpability
  have favorable : approved passion := voice ▸ reading
  exact ⟨⟨favorable,limit.1⟩,fun eq => culpability (eq ▸ favorable),limit.2⟩

/-- I.48. One historical event under active and passive descriptions. SCTA pll1d48c2-d1e3547. -/
theorem identifying_the_assailants_in_the_description_of_the_suffering_does_not_transfer_approval_to_their_choice {Aspect Episode : Type}
    (patient fault : Aspect)
    (episode : Aspect → Episode)
    (occurs willed prevents authors permits : Aspect → Prop)
    (same : episode patient = episode fault)
    (redemption : willed patient)
    (deed : occurs fault)
    (innocence : ¬ authors fault)
    (authorship : ∀ x, willed x → authors x)
    (efficacy : ∀ x, prevents x → ¬ occurs x)
    (permission : permits fault) :
    (willed patient ∧ ¬ willed fault ∧ ¬ prevents fault) ∧ ¬ (∀ x y, episode x = episode y → willed x → willed y) := by
  have p := willing_the_redemptive_passion_does_not_include_willing_the_culpable_act patient fault occurs willed prevents authors permits redemption deed innocence authorship efficacy permission
  exact ⟨⟨p.1,p.2.1,fun h => efficacy fault h deed⟩,fun all => p.2.1 (all patient fault same p.1)⟩

/-- I.48. Why the rebuke of Peter matters. SCTA pll1d48c2-d1e3572. -/
theorem the_rebuke_of_peter_bears_on_his_refusal_of_the_announced_redemptive_suffering {Person Course : Type}
    (peter : Person)
    (passion : Course)
    (confesses : Person → Prop)
    (saving : Course → Prop)
    (refuses assents reprovedFor : Person → Course → Prop)
    (profession : confesses peter)
    (resistance : refuses peter passion)
    (redemption : saving passion)
    (contrary : ∀ p c, refuses p c → ¬ assents p c)
    (rebuke : ∀ p c, saving c → refuses p c → reprovedFor p c) :
    (confesses peter ∧ reprovedFor peter passion) ∧ ¬ (∀ p c, confesses p → saving c → assents p c) := by
  have censured := rebuke peter passion redemption resistance
  exact ⟨⟨profession,censured⟩,fun all => contrary peter passion resistance (all peter passion profession redemption)⟩

/-- I.48. Joy in deliverance and grief at the same Passion. SCTA pll1d48c3-d1e3519. -/
theorem the_same_passion_can_be_an_occasion_for_joy_in_deliverance_and_sorrow_at_the_torment {Event Ground : Type}
    (passion : Event)
    (rescue suffering : Ground)
    (liberates torments joys grieves : Event → Ground → Prop)
    (fruit : liberates passion rescue)
    (pain : torments passion suffering)
    (glad : ∀ x r, liberates x r → joys x r)
    (compassion : ∀ x r, torments x r → grieves x r ∧ ¬ joys x r) :
    (joys passion rescue ∧ grieves passion suffering) ∧ ¬ joys passion suffering ∧ rescue ≠ suffering := by
  have gladness := glad passion rescue fruit
  have sorrow := compassion passion suffering pain
  exact ⟨⟨gladness,sorrow.1⟩,sorrow.2,fun eq => sorrow.2 (eq ▸ gladness)⟩

/-- I.48. What another can receive from martyrdom. SCTA pll1d48c4-d1e3519. -/
theorem the_fruitfulness_of_a_martyrs_example_and_the_payment_of_anothers_debt_have_different_conditions {Suffering : Type}
    (martyr christ : Suffering)
    (exampleOfPatience benefits redeems paysAnother : Suffering → Prop)
    (witness : exampleOfPatience martyr)
    (profit : ∀ x, exampleOfPatience x → benefits x)
    (member : martyr ≠ christ)
    (uniqueness : ∀ x, redeems x → x = christ)
    (payment : ∀ x, paysAnother x → redeems x) :
    (exampleOfPatience martyr ∧ benefits martyr ∧ ¬ paysAnother martyr) ∧ ¬ (∀ x, benefits x → redeems x) := by
  have m := a_martyrs_suffering_can_benefit_others_without_redeeming_them martyr christ benefits redeems (profit martyr witness) member uniqueness
  exact ⟨⟨witness,m.1,fun h => m.2 (payment martyr h)⟩,fun all => m.2 (all martyr m.1)⟩

/-- I.48. Agabus’s warning and the companions’ request. SCTA pll1d48c4-d1e3536. -/
theorem a_warning_that_paul_will_be_bound_and_a_request_that_he_avoid_the_city_have_distinct_speakers_and_force {Speech Person : Type}
    (prophecy plea : Speech)
    (agabus companions : Person)
    (speaker : Speech → Person)
    (predicts asksToStay : Speech → Prop)
    (cares wantsBinding upright : Person → Prop)
    (voices : speaker prophecy = agabus ∧ speaker plea = companions)
    (distinct : agabus ≠ companions)
    (forecast : predicts prophecy)
    (request : asksToStay plea)
    (endOfPlea : ∀ s, asksToStay s → cares (speaker s) ∧ ¬ wantsBinding (speaker s))
    (compassion : ∀ p, cares p → upright p) :
    (predicts prophecy ∧ asksToStay plea ∧ prophecy ≠ plea) ∧ (upright companions ∧ ¬ wantsBinding companions) := by
  have concern := endOfPlea plea request
  rw [voices.2] at concern
  have speakers : prophecy ≠ plea := fun eq => distinct (voices.1.symm.trans ((congrArg speaker eq).trans voices.2))
  exact ⟨⟨forecast,request,speakers⟩,compassion companions concern.1,concern.2⟩

/-- I.48. The event and the price sought by Judas. SCTA pll1d48c4-d1e3563. -/
theorem sharing_the_outcome_of_christs_death_does_not_make_the_price_sought_by_judas_the_price_of_redemption {Act Fruit : Type}
    (betrayal : Act)
    (salvation price : Fruit)
    (occasions : Act → Fruit → Prop)
    (goodFruit intended procuredAsEnd : Fruit → Prop)
    (goodInItself : Act → Prop)
    (occasion : occasions betrayal salvation)
    (benefit : goodFruit salvation)
    (evil : ¬ goodInItself betrayal)
    (aim : ¬ intended salvation)
    (design : ∀ y, procuredAsEnd y → intended y)
    (payment : intended price) :
    ((∃ y, occasions betrayal y ∧ goodFruit y) ∧ ¬ goodInItself betrayal) ∧ (¬ procuredAsEnd salvation ∧ price ≠ salvation) := by
  have ends := receiving_a_good_from_the_betrayal_does_not_make_the_betrayer_the_author_of_the_good_as_such betrayal salvation occasions goodFruit intended procuredAsEnd goodInItself occasion benefit evil aim design
  exact ⟨ends.1,ends.2,fun eq => aim (eq ▸ payment)⟩

/-- I.48. Who fulfills the announcement and who acts out of piety. SCTA pll1d48c4-d1e3536. -/
theorem the_friends_who_sought_to_spare_paul_can_belong_to_god_while_the_hostile_agents_fulfill_the_announced_event {Person : Type}
    (hopeful friends assailants : Person)
    (wantsSuffering rightEnd pious fulfills : Person → Prop)
    (reward : rightEnd hopeful)
    (sympathy : rightEnd friends)
    (hope : wantsSuffering hopeful)
    (concern : ¬ wantsSuffering friends)
    (charity : ∀ p, rightEnd p → pious p)
    (history : fulfills assailants ∧ ¬ fulfills friends)
    (hostility : ¬ pious assailants) :
    (pious friends ∧ ¬ fulfills friends) ∧ (fulfills assailants ∧ ¬ pious assailants) ∧ ¬ (∀ p, pious p ↔ fulfills p) := by
  have alternatives := two_pious_wills_can_seek_opposed_outcomes_for_paul_on_account_of_different_right_ends hopeful friends wantsSuffering rightEnd pious reward sympathy hope concern charity
  have theirPiety := alternatives.1.2
  exact ⟨⟨theirPiety,history.2⟩,⟨history.1,hostility⟩,fun all => history.2 ((all friends).1 theirPiety)⟩

end Lombard
