import Scholasticism.Lombard.OrderedAffectionAndEnemiesArguments
namespace Lombard

/-- III.31.1. The present-justice inscription does not establish perseverance to the end. SCTA pl-l3d31c1-d1e115, pl-l3d31c1-d1e221, pl-l3d31c1-d1e233. -/
theorem being_good_for_a_time_does_not_entail_final_perseverance {Person : Type}
    (disciple : Person)
    (presentJust charityNow perseveres finalGood : Person → Prop)
    (entry : presentJust disciple)
    (current : ∀ p, presentJust p → charityNow p)
    (later : ¬ finalGood disciple)
    (completion : ∀ p, perseveres p → finalGood p) :
    charityNow disciple ∧ ¬ (∀ p, charityNow p → perseveres p) := by
  have gift := current disciple entry
  exact ⟨gift, fun all => later (completion disciple (all disciple gift))⟩

/-- III.31.2. The same act-type can persist while the imperfection of its prior exercise ceases. SCTA pl-l3d31c2-d1e115, pl-l3d31c2-d1e127. -/
theorem abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing {Stage : Type}
    (way glory : Stage)
    (love imperfect : Stage → Prop)
    (journey : love way ∧ imperfect way)
    (arrival : love glory ∧ ¬ imperfect glory) :
    (love way ∧ love glory) ∧ ¬ (∀ t, love t → imperfect t) := by
  exact ⟨⟨journey.1, arrival.1⟩, fun all => arrival.2 (all glory arrival.1)⟩

/-- III.32.1,5. The explicit creation-goodness syllogism and its qualification by object. SCTA pl-l3d32c1-d1e121, pl-l3d32c1-d1e134, pl-l3d32c5-d1e115. -/
theorem love_of_every_created_good_can_coexist_with_hatred_of_the_fault_committed {Object : Type}
    (person fault : Object)
    (created good loved hated : Object → Prop)
    (creation : created person)
    (works : ∀ x, created x → good x)
    (goodness : ∀ x, good x → loved x)
    (culpability : hated fault)
    (opposed : ∀ x, hated x → ¬ loved x) :
    (∀ x, created x → loved x) ∧ (loved person ∧ hated fault) ∧ person ≠ fault := by
  have all : ∀ x, created x → loved x := fun x h => goodness x (works x h)
  have creature := all person creation
  exact ⟨all, ⟨creature, culpability⟩, fun eq => opposed fault culpability (eq ▸ creature)⟩

/-- III.32.2–4. Time variation in bestowed grace does not entail variation of the divine love itself. SCTA pl-l3d32c1-d1e118, pl-l3d32c2-d1e115, pl-l3d32c2-d1e118, pl-l3d32c3-d1e112, pl-l3d32c3-d1e124, pl-l3d32c4-d1e115. -/
theorem a_new_effect_of_love_does_not_require_a_new_intrinsic_act_of_loving {Time Act : Type}
    (before after : Time)
    (intrinsic : Time → Act)
    (receives : Time → Prop)
    (unchanged : ∀ t, intrinsic t = intrinsic before)
    (earlier : ¬ receives before)
    (gift : receives after) :
    (¬ receives before ∧ receives after) ∧ intrinsic before = intrinsic after ∧ ¬ (∀ a b, intrinsic a = intrinsic b → (receives a ↔ receives b)) := by
  have same := (unchanged after).symm
  exact ⟨⟨earlier, gift⟩, same, fun all => earlier ((all before after same).2 gift)⟩

/-- III.31. What remains when the signs cease. SCTA pl-l3d31c1-d1e190, pl-l3d31c1-d1e202. -/
theorem the_spirits_continuing_assistance_does_not_require_continuous_miraculous_power {Time : Type}
    (ordinary : Time)
    (sustainsVirtue enablesSign : Time → Prop)
    (abides : ∀ t, sustainsVirtue t)
    (intermittent : ¬ enablesSign ordinary) :
    (∃ t, sustainsVirtue t ∧ ¬ enablesSign t) ∧ ¬ (∀ t, sustainsVirtue t → enablesSign t) := by
  exact ⟨⟨ordinary, abides ordinary, intermittent⟩, fun general => intermittent (general ordinary (abides ordinary))⟩

/-- III.31. The order of Christ’s love in the objection. SCTA pl-l3d31c3-d1e115, pl-l3d31c3-d1e121. -/
theorem charity_according_to_the_heavenly_order_does_not_imply_an_unfulfilled_wish_to_save_everyone {Person : Type}
    (outside : Person)
    (willsSaved elect saved : Person → Prop)
    (conformity : ∀ p, willsSaved p → elect p)
    (salvation : ∀ p, elect p → saved p)
    (other : ¬ elect outside) :
    (∀ p, willsSaved p → saved p) ∧ ¬ (∀ p, willsSaved p) := by
  exact ⟨fun p h => salvation p (conformity p h), fun universal => other (conformity outside (universal outside))⟩

/-- III.31. The advocates of indefectible charity appeal to the fountain closed to strangers. SCTA pl-l3d31c1-d1e115, pl-l3d31c1-d1e137. -/
theorem the_argument_from_the_fountain_requires_excluding_the_finally_lost_from_it_at_every_time {Person Time : Type}
    (lost stranger : Person → Prop)
    (shares : Person → Time → Prop)
    (lastWord : ∀ p, lost p → stranger p)
    (exclusion : ∀ p, stranger p → ∀ t, ¬ shares p t) :
    ∀ p, (∃ t, shares p t) → ¬ lost p := by
  intro p shared condemned
  obtain ⟨t, possession⟩ := shared
  exact exclusion p (lastWord p condemned) t possession

/-- III.31. The transmitted saying about true charity is restricted by efficacy. The claim that a lost charity fails to conduct its possessor to beatitude is compatible with its earlier reality. SCTA pl-l3d31c1-d1e127, pl-l3d31c1-d1e260. -/
theorem once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude {Person : Type}
    (disciple : Person)
    (justNow hasCharity perseveres finallyGood broughtToBeatitude : Person → Prop)
    (justice : justNow disciple)
    (possession : ∀ p, justNow p → hasCharity p)
    (endState : ¬ finallyGood disciple)
    (completion : ∀ p, perseveres p → finallyGood p)
    (endOfCharity : ∀ p, broughtToBeatitude p → finallyGood p) :
    (hasCharity disciple ∧ ¬ broughtToBeatitude disciple) ∧ ¬ (∀ p, hasCharity p → broughtToBeatitude p) ∧ ¬ (∀ p, hasCharity p → perseveres p) := by
  have counter := being_good_for_a_time_does_not_entail_final_perseverance disciple justNow hasCharity perseveres finallyGood justice possession endState completion
  have failed : ¬ broughtToBeatitude disciple := fun success => endState (endOfCharity disciple success)
  exact ⟨⟨counter.1, failed⟩, fun universal => failed (universal disciple counter.1), counter.2⟩

/-- III.31. Lombard restricts the strangers’ exclusion to the end and thus identifies the temporal overreach in his opponents’ use of the fountain. SCTA pl-l3d31c1-d1e137, pl-l3d31c1-d1e267. -/
theorem excluding_the_finally_lost_from_the_fountain_at_the_end_does_not_exclude_an_earlier_participation {Person Time : Type}
    (disciple : Person)
    (earlier last : Time)
    (lost stranger : Person → Prop)
    (shares : Person → Time → Prop)
    (past : shares disciple earlier)
    (finalLoss : lost disciple)
    (strangers : ∀ p, lost p → stranger p)
    (lastDay : ∀ p, stranger p → ¬ shares p last) :
    (shares disciple earlier ∧ ¬ shares disciple last) ∧ earlier ≠ last ∧ ¬ (∀ p, stranger p → ∀ t, ¬ shares p t) := by
  have noEnd := lastDay disciple (strangers disciple finalLoss)
  refine ⟨⟨past, noEnd⟩, fun same => noEnd (same ▸ past), ?_⟩
  intro unrestricted
  exact the_argument_from_the_fountain_requires_excluding_the_finally_lost_from_it_at_every_time lost stranger shares strangers unrestricted disciple ⟨earlier, past⟩ finalLoss

/-- III.31. On the further reading, the stability of perfected charity concerns a particular grade. Earlier grades may grow or decline. SCTA pl-l3d31c1-d1e270. -/
theorem indefectibility_assigned_to_perfected_charity_does_not_extend_to_every_grade_of_love {Person Time : Type}
    (learner mature : Person)
    (earlier later : Time)
    (hasCharity perfected : Person → Time → Prop)
    (beginning : hasCharity learner earlier)
    (failure : ¬ hasCharity learner later)
    (rooted : perfected mature earlier)
    (retention : ∀ p, perfected p earlier → hasCharity p later) :
    (hasCharity mature later ∧ ¬ perfected learner earlier) ∧ learner ≠ mature ∧ ¬ (∀ p, hasCharity p earlier → hasCharity p later) := by
  have kept := retention mature rooted
  have immature : ¬ perfected learner earlier := fun full => failure (retention learner full)
  exact ⟨⟨kept, immature⟩, fun same => immature (same ▸ rooted), fun all => failure (all learner beginning)⟩

/-- III.31. In the cited tractate Augustine compares outwardly similar confessions which differ in their inward principle. The inference concerns what an act proceeds from. SCTA pl-l3d31c1-d1e149. -/
theorem a_common_visible_act_of_confession_can_proceed_from_different_inward_roots {Act Form : Type}
    (humble proud : Act)
    (confession : Form)
    (appearance : Act → Form)
    (fromCharity fromPride good : Act → Prop)
    (outward : appearance humble = confession ∧ appearance proud = confession)
    (motives : fromCharity humble ∧ fromPride proud)
    (fruit : ∀ a, fromCharity a → good a)
    (vainglory : ∀ a, fromPride a → ¬ good a) :
    appearance humble = appearance proud ∧ (good humble ∧ ¬ good proud) ∧ ¬ (∀ a b, appearance a = appearance b → (good a ↔ good b)) := by
  have visible := outward.1.trans outward.2.symm
  have first := fruit humble motives.1
  have second := vainglory proud motives.2
  exact ⟨visible, ⟨first, second⟩, fun all => second ((all humble proud visible).mp first)⟩

/-- III.31. Charity remains a good of the present and future life. The quantification across the two states differs from lifelong retention by each present possessor. SCTA pl-l3d31c1-d1e118, pl-l3d31c1-d1e248, pl-l3d31c1-d1e257. -/
theorem charitys_presence_in_both_states_does_not_entail_its_uninterrupted_possession_by_every_person {Person Stage : Type}
    (disciple blessed : Person)
    (way glory : Stage)
    (loves : Person → Stage → Prop)
    (journey : loves disciple way)
    (arrival : loves blessed glory)
    (fall : ¬ loves disciple glory) :
    ((∃ p, loves p way) ∧ (∃ p, loves p glory)) ∧ disciple ≠ blessed ∧ ¬ (∀ p, loves p way → loves p glory) := by
  exact ⟨⟨⟨disciple, journey⟩, ⟨blessed, arrival⟩⟩, fun same => fall (same ▸ arrival), fun all => fall (all disciple journey)⟩

/-- III.31. The roots of charity and cupidity exclude one another while they govern. The proof separates the present incompatibility from the possibility of replacement. SCTA pl-l3d31c1-d1e270, pl-l3d31c1-d1e279. -/
theorem the_two_opposed_roots_exclude_a_grave_fault_while_charity_is_present_and_allow_a_later_fall {Time : Type}
    (earlier later : Time)
    (charity rulingCupidity graveFault : Time → Prop)
    (beginning : charity earlier)
    (lapse : graveFault later)
    (source : ∀ t, graveFault t → rulingCupidity t)
    (opposed : ∀ t, rulingCupidity t → ¬ charity t) :
    (∀ t, charity t → ¬ graveFault t) ∧ (charity earlier ∧ ¬ charity later) ∧ earlier ≠ later := by
  have endLove := opposed later (source later lapse)
  exact ⟨fun t good sin => opposed t (source t sin) good, ⟨beginning, endLove⟩, fun same => endLove (same ▸ beginning)⟩

/-- III.31. Partial knowledge loses its current use, while knowledge itself remains. Charity keeps its manner of loving God for himself while imperfection ceases. Faith and hope cease in glory. SCTA pl-l3d31c2-d1e115, pl-l3d31c2-d1e127. -/
theorem a_changed_exercise_of_knowledge_and_the_abiding_form_of_love_differ_from_the_cessation_of_faith_and_hope {Stage : Type}
    (way glory : Stage)
    (love imperfectLove knowledge partialKnowledge faith hope properLove : Stage → Prop)
    (journey : love way ∧ imperfectLove way)
    (arrival : love glory ∧ ¬ imperfectLove glory)
    (knowing : knowledge way ∧ knowledge glory)
    (cognition : partialKnowledge way ∧ ¬ partialKnowledge glory)
    (theological : faith way ∧ hope way)
    (fulfilment : ¬ faith glory ∧ ¬ hope glory)
    (objectOfLove : properLove way ∧ properLove glory) :
    (love way ∧ love glory ∧ properLove way ∧ properLove glory) ∧ (knowledge way ∧ knowledge glory ∧ partialKnowledge way ∧ ¬ partialKnowledge glory) ∧ ((faith way ∧ ¬ faith glory) ∧ (hope way ∧ ¬ hope glory)) ∧ ¬ (∀ t, love t → imperfectLove t) := by
  have abiding := abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing way glory love imperfectLove journey arrival
  exact ⟨⟨abiding.1.1, abiding.1.2, objectOfLove⟩, ⟨knowing.1, knowing.2, cognition⟩, ⟨⟨theological.1, fulfilment.1⟩, ⟨theological.2, fulfilment.2⟩⟩, abiding.2⟩

/-- III.31. In his explanation of love as strong as death Gregory links worldly fear to delight in the worldly possession that might be lost. SCTA pl-l3d31c1-d1e161. -/
theorem gregory_traces_fear_of_losing_a_worldly_good_to_attachment_to_that_good {Person Object : Type}
    (seeker detached : Person)
    (gain : Object)
    (worldly : Object → Prop)
    (seeks fearsLoss : Person → Object → Prop)
    (temporal : worldly gain)
    (attached : seeks seeker gain)
    (mercenaryFear : ∀ p, seeks p gain → fearsLoss p gain)
    (objectOfFear : ∀ p x, worldly x → fearsLoss p x → seeks p x)
    (heavenly : ∀ x, worldly x → ¬ seeks detached x) :
    fearsLoss seeker gain ∧ (∀ x, worldly x → ¬ fearsLoss detached x) ∧ seeker ≠ detached := by
  have fear := mercenaryFear seeker attached
  have free : ∀ x, worldly x → ¬ fearsLoss detached x := fun x temporalGood afraid => heavenly x temporalGood (objectOfFear detached x temporalGood afraid)
  exact ⟨fear, free, fun same => heavenly gain temporal (same ▸ attached)⟩

/-- III.31. Augustine distinguishes the persecutor’s present threats and the eternal judgment outside that person’s power. The heat of persecution tests the rooted anointing. SCTA pl-l3d31c1-d1e178. -/
theorem the_persecutors_power_to_threaten_temporal_harm_does_not_extend_to_the_eternal_good {Agent Harm : Type}
    (persecutor : Agent)
    (prison finalPenalty : Harm)
    (threatens canInflict : Agent → Harm → Prop)
    (temporal : Harm → Prop)
    (threat : threatens persecutor prison)
    (power : canInflict persecutor prison)
    (limit : ∀ x, canInflict persecutor x → temporal x)
    (eternal : ¬ temporal finalPenalty) :
    (threatens persecutor prison ∧ canInflict persecutor prison) ∧ ¬ canInflict persecutor finalPenalty ∧ prison ≠ finalPenalty ∧ ¬ (∀ x, canInflict persecutor x) := by
  have excluded : ¬ canInflict persecutor finalPenalty := fun h => eternal (limit finalPenalty h)
  exact ⟨⟨threat, power⟩, excluded, fun same => excluded (same ▸ power), fun all => excluded (all finalPenalty)⟩

/-- III.31. The gloss calls a charity that deserts another in adversity feigned. This tests the present profession of fidelity, whereas Lombard’s separate determination about earlier charity turns on final efficacy. SCTA pl-l3d31c1-d1e212, pl-l3d31c1-d1e260. -/
theorem deserting_a_brother_in_need_tests_the_present_claim_of_fidelity_without_revoking_every_earlier_love {Person : Type}
    (unfaithful disciple : Person)
    (abandonsInNeed professionFeigned justNow hasCharity perseveres finallyGood broughtToBeatitude : Person → Prop)
    (desertion : abandonsInNeed unfaithful)
    (testOfFriendship : ∀ p, abandonsInNeed p → professionFeigned p)
    (justice : justNow disciple)
    (possession : ∀ p, justNow p → hasCharity p)
    (endState : ¬ finallyGood disciple)
    (completion : ∀ p, perseveres p → finallyGood p)
    (endOfCharity : ∀ p, broughtToBeatitude p → finallyGood p) :
    professionFeigned unfaithful ∧ (hasCharity disciple ∧ ¬ broughtToBeatitude disciple) ∧ ¬ (∀ p, ¬ broughtToBeatitude p → ¬ hasCharity p) := by
  have former := once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude disciple justNow hasCharity perseveres finallyGood broughtToBeatitude justice possession endState completion endOfCharity
  exact ⟨testOfFriendship unfaithful desertion, former.1, fun rule => rule disciple former.1.2 former.1.1⟩

/-- III.31. John identifies the Son by the Spirit’s remaining on him. The commentary asks how this differs from the Spirit’s promised remaining with the disciples. SCTA pl-l3d31c1-d1e190. -/
theorem the_spirits_abiding_in_the_son_is_distinguished_from_both_kinds_of_assistance_in_a_saint {Person Stage : Type}
    (son saint : Person)
    (ordinary : Stage)
    (sustainsVirtue enablesSign : Person → Stage → Prop)
    (fullness : ∀ t, sustainsVirtue son t ∧ enablesSign son t)
    (abides : ∀ t, sustainsVirtue saint t)
    (withdrawn : ¬ enablesSign saint ordinary) :
    (sustainsVirtue son ordinary ∧ sustainsVirtue saint ordinary) ∧ (enablesSign son ordinary ∧ ¬ enablesSign saint ordinary) ∧ son ≠ saint ∧ ¬ (∀ t, sustainsVirtue saint t → enablesSign saint t) := by
  have common := the_spirits_continuing_assistance_does_not_require_continuous_miraculous_power ordinary (sustainsVirtue saint) (enablesSign saint) abides withdrawn
  have full := fullness ordinary
  exact ⟨⟨full.1, abides ordinary⟩, ⟨full.2, withdrawn⟩, fun same => withdrawn (same ▸ full.2), common.2⟩

/-- III.31. Saul can prophesy while pursuing David unjustly. A saint can have charity while the capacity for an outward sign is withdrawn. Each case checks one direction of an attempted equivalence. SCTA pl-l3d31c1-d1e137, pl-l3d31c1-d1e190, pl-l3d31c1-d1e202. -/
theorem neither_prophetic_power_nor_the_absence_of_an_outward_sign_settles_whether_charity_is_present {Person : Type}
    (saul saint : Person)
    (prophesies unjust charitablyLives : Person → Prop)
    (saulProphecy : prophesies saul)
    (pursuit : unjust saul)
    (opposition : ∀ p, unjust p → ¬ charitablyLives p)
    (virtue : charitablyLives saint)
    (withdrawn : ¬ prophesies saint) :
    (prophesies saul ∧ ¬ charitablyLives saul) ∧ (charitablyLives saint ∧ ¬ prophesies saint) ∧ ¬ (∀ p, prophesies p → charitablyLives p) ∧ ¬ (∀ p, charitablyLives p → prophesies p) := by
  have uncharitable := opposition saul pursuit
  exact ⟨⟨saulProphecy, uncharitable⟩, ⟨virtue, withdrawn⟩, fun all => uncharitable (all saul saulProphecy), fun all => withdrawn (all saint virtue)⟩

/-- III.32. The opening returns to the charity with which God loves us and by which we love him. The earlier account of one Spirit received in different measures protects its numerical unity. SCTA pl-l3d32c1-d1e115, pl-l3d32c1-d1e118. -/
theorem the_single_charity_by_which_people_love_god_does_not_make_their_participation_equal {Person Gift : Type}
    (first second : Person)
    (spirit : Gift)
    (received : Person → Gift)
    (participation : Person → Nat)
    (movesToLoveGod : Gift → Person → Prop)
    (identity : ∀ x, received x = spirit)
    (distinct : participation first < participation second)
    (movement : ∀ x, movesToLoveGod (received x) x) :
    (movesToLoveGod spirit first ∧ movesToLoveGod spirit second) ∧ received first = received second ∧ ¬ (∀ x y, received x = received y → participation x = participation y) := by
  have previous := same_charity_unequally_received first second spirit received participation identity (Nat.ne_of_lt distinct)
  have firstLove := identity first ▸ movement first
  have secondLove := identity second ▸ movement second
  exact ⟨⟨firstLove, secondLove⟩, previous⟩

/-- III.32. Lombard explicitly interposes rational creatures in his grading of the recipients. Augustine mentions created natures, adopted members, and the Only-begotten. A comparison of the goods does not introduce several intrinsic divine loves. SCTA pl-l3d32c1-d1e134. -/
theorem the_hierarchy_of_recipients_can_be_strict_although_the_source_of_the_gifts_is_one {Recipient Love : Type}
    (creature rational member son : Recipient)
    (orderOfGood : Recipient → Nat)
    (source : Recipient → Love)
    (oneLove : Love)
    (rationalGood : orderOfGood creature < orderOfGood rational)
    (membership : orderOfGood rational < orderOfGood member)
    (uniqueSon : orderOfGood member < orderOfGood son)
    (unity : ∀ x, source x = oneLove) :
    (orderOfGood creature < orderOfGood son ∧ orderOfGood rational < orderOfGood son) ∧ source creature = source son ∧ ¬ (∀ x y, source x = source y → orderOfGood x = orderOfGood y) := by
  have intermediate := Nat.lt_trans membership uniqueSon
  have extremes := Nat.lt_trans rationalGood intermediate
  have common := unequal_gifts_do_not_require_distinct_intrinsic_loves creature son orderOfGood source oneLove (Nat.ne_of_lt extremes) unity
  exact ⟨⟨extremes, intermediate⟩, common⟩

/-- III.32. In the continuation of the quoted tractate Augustine rejects inferring human superiority from a remedy granted to humanity. The mercy bestowed for illness and equality promised with holy angels give the counterexample. SCTA pl-l3d32c1-d1e121. -/
theorem receiving_a_greater_remedy_can_manifest_greater_need_without_entailing_superiority_to_the_holy_angels {Recipient : Type}
    (human holyAngel : Recipient)
    (remedy need naturalRank finalBlessing : Recipient → Nat)
    (medicine : remedy holyAngel < remedy human)
    (illness : need holyAngel < need human)
    (creation : naturalRank human < naturalRank holyAngel)
    (promise : finalBlessing human = finalBlessing holyAngel) :
    (remedy holyAngel < remedy human ∧ need holyAngel < need human) ∧ ¬ (naturalRank holyAngel < naturalRank human) ∧ ¬ (finalBlessing holyAngel < finalBlessing human) ∧ ¬ (∀ x y, remedy x < remedy y → naturalRank x < naturalRank y) := by
  have order : ¬ (naturalRank holyAngel < naturalRank human) := Nat.not_lt_of_ge (Nat.le_of_lt creation)
  have noExcess : ¬ (finalBlessing holyAngel < finalBlessing human) := by rw [promise]; exact Nat.lt_irrefl _
  exact ⟨⟨medicine, illness⟩, order, noExcess, fun universal => order (universal holyAngel human medicine)⟩

/-- III.32. Augustine argues that temporal reconciliation by the blood of the Son cannot be the first divine love of persons already loved before the foundation of the world. SCTA pl-l3d32c1-d1e121. -/
theorem being_reconciled_in_time_can_manifest_an_antecedent_divine_love_for_the_very_person_reconciled {Time : Type}
    (before after : Time)
    (loved reconciled : Time → Prop)
    (election : loved before)
    (former : ¬ reconciled before)
    (redemption : reconciled after)
    (constancy : ∀ t u, loved t → loved u) :
    (loved before ∧ ¬ reconciled before) ∧ (loved after ∧ reconciled after) ∧ ¬ (∀ t, loved t → reconciled t) := by
  have present := constancy before after election
  exact ⟨⟨election, former⟩, ⟨present, redemption⟩, fun uniform => former (uniform before election)⟩

/-- III.32. The healthy and diseased eye give a time-indexed counterexample to finding an intrinsic change in light from the change of how an object receives it. SCTA pl-l3d32c3-d1e124. -/
theorem the_light_can_remain_the_same_while_its_effect_on_the_healed_eye_changes {Time Light : Type}
    (before after : Time)
    (lightAt : Time → Light)
    (findsGentle eyeHealthy : Time → Prop)
    (constancy : ∀ t, lightAt t = lightAt before)
    (sick : ¬ eyeHealthy before)
    (cure : eyeHealthy after)
    (response : ∀ t, findsGentle t ↔ eyeHealthy t) :
    (¬ findsGentle before ∧ findsGentle after) ∧ lightAt before = lightAt after ∧ ¬ (∀ t u, lightAt t = lightAt u → (findsGentle t ↔ findsGentle u)) := by
  have harsh : ¬ findsGentle before := fun accepts => sick ((response before).1 accepts)
  have gentle := (response after).2 cure
  have difference := a_new_effect_of_love_does_not_require_a_new_intrinsic_act_of_loving before after lightAt findsGentle constancy harsh gentle
  exact ⟨difference.1, difference.2.1, fun all => harsh ((all before after difference.2.1).2 gentle)⟩

/-- III.32. Lombard distinguishes created goodness in a person from being prepared for the crown. The first can be predicated under a qualification even of someone not elected to glory. SCTA pl-l3d32c5-d1e115. -/
theorem love_for_a_created_nature_does_not_entail_election_to_justification_and_glory {Person : Type}
    (person : Person)
    (created approvedAsMade elected destinedForCrown : Person → Prop)
    (work : created person)
    (approval : ∀ p, created p → approvedAsMade p)
    (reprobation : ¬ elected person)
    (predestination : ∀ p, destinedForCrown p → elected p) :
    (approvedAsMade person ∧ ¬ destinedForCrown person) ∧ ¬ (∀ p, approvedAsMade p → elected p) ∧ ¬ (∀ p, created p → destinedForCrown p) := by
  have accepted := approval person work
  have noCrown : ¬ destinedForCrown person := fun h => reprobation (predestination person h)
  exact ⟨⟨accepted, noCrown⟩, (fun all => reprobation (all person accepted)), fun all => noCrown (all person work)⟩

/-- III.32. Augustines reading of as in John 17.23 compares love for members in the Son without converting adoptive sonship into natural sonship. SCTA pl-l3d32c1-d1e121. -/
theorem the_fathers_love_of_adopted_members_as_he_loves_his_son_does_not_entail_equal_sonship {Person : Type}
    (member son : Person)
    (adopted onlyBegotten lovedInSon loved : Person → Prop)
    (grace : adopted member)
    (natural : onlyBegotten son)
    (adoption : ∀ p, adopted p → lovedInSon p)
    (love : ∀ p, lovedInSon p → loved p)
    (unique : ∀ p, adopted p → ¬ onlyBegotten p) :
    (loved member ∧ ¬ onlyBegotten member) ∧ member ≠ son ∧ ¬ (∀ p, lovedInSon p → onlyBegotten p) := by
  have inSon := adoption member grace
  have excludes := unique member grace
  exact ⟨⟨love member inSon, excludes⟩, (fun eq => excludes (eq ▸ natural)), fun all => excludes (all member inSon)⟩

end Lombard
