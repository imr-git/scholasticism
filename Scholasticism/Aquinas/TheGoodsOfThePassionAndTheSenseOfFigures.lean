import Scholasticism.Aquinas.NecessityUnderAnEndAndFreedomToChooseMeans

namespace Aquinas.TheGoodsOfThePassionAndTheSenseOfFigures

/-- III.46.3, arg. 1. The objector transfers a principle of economy from nature to divine action. If two courses achieve the object in view and economy alone decides, the less complex route wins. What is at issue is which goods enter the comparison. -/
theorem a_simpler_means_would_prevail_if_the_comparison_were_exhausted_by_one_result
    {M : Type}
    (bare passion : M)
    (simpler preferred : M → M → Prop)
    (frees : M → Prop)
    (options : frees bare ∧ frees passion)
    (economy : ∀ x y, frees x → frees y → simpler x y → preferred x y)
    (parsimony : simpler bare passion) :
    preferred bare passion := economy _ _ options.1 options.2 parsimony

/-- III.46.3, ad 1. Aquinas uses the two eyes as a case in which distinct organs serve a single end more fittingly. Their distinctness contradicts a universal claim that means directed to one purpose must be identical. -/
theorem two_eyes_ordered_to_better_sight_refute_the_simple_exclusion_of_plural_means
    {M E : Type}
    (left right : M)
    (vision : E)
    (serves : M → E → Prop)
    (eyes : left ≠ right)
    (leftSight : serves left vision)
    (rightSight : serves right vision) :
    ¬ (∀ x y e, serves x e → serves y e → x = y) := fun unique => eyes (unique _ _ _ leftSight rightSight)

/-- III.46.3, arg. 2. The objector takes the Aristotelian distinction between the natural and what befalls from without as an ordering of fitness. Applying that ordering makes the proposed natural death preferable. The reply introduces the distinct end of manifesting resurrection. -/
theorem ranking_a_natural_death_above_an_imposed_death_requires_a_ranking_by_naturalness
    {D : Type}
    (naturalDeath passion : D)
    (natural fromWithout : D → Prop)
    (fitter : D → D → Prop)
    (alternatives : natural naturalDeath ∧ fromWithout passion)
    (criterion : ∀ x y, natural x → fromWithout y → fitter x y) :
    fitter naturalDeath passion := criterion _ _ alternatives.1 alternatives.2

/-- III.46.3, ad 2. Athanasius On the Incarnation 22–23 supplies the material ascribed in the Latin to Chrysostom. Since resurrection presupposes death, the witnesses who could attest a public death provide a premise missing in the private-death counterfactual. This concerns evidence available to witnesses. -/
theorem an_unwitnessed_death_would_leave_the_proclamation_without_public_evidence_for_a_necessary_antecedent
    {D : Type}
    (privateDeath : D)
    (hidden attestedDeath publiclyEvidencedResurrection : D → Prop)
    (concealed : hidden privateDeath)
    (absence : ∀ d, hidden d → ¬ attestedDeath d)
    (antecedent : ∀ d, publiclyEvidencedResurrection d → attestedDeath d) :
    ¬ attestedDeath privateDeath ∧ ¬ publiclyEvidencedResurrection privateDeath := by
  have noWitness := absence privateDeath concealed
  exact ⟨noWitness,fun proof => noWitness (antecedent _ proof)⟩

/-- III.46.3, arg. 3. The argument invokes Isaiah 52 and denies that the captor has a right arising from fraud. If payment owed to the captor presupposes a title, such a debt cannot explain redemption. The further claim for power alone needs a comparison of means. -/
theorem an_unjust_captors_lack_of_title_removes_one_proposed_reason_for_payment
    {C : Type}
    (captivity : C)
    (obtainedByFraud justTitle owedToCaptor : C → Prop)
    (invasion : obtainedByFraud captivity)
    (fraud : ∀ c, obtainedByFraud c → ¬ justTitle c)
    (debt : ∀ c, owedToCaptor c → justTitle c) :
    ¬ justTitle captivity ∧ ¬ owedToCaptor captivity := by
  have noTitle := fraud _ invasion
  exact ⟨noTitle,fun owing => noTitle (debt _ owing)⟩

/-- III.46.3, ad 3. Aquinas and Lombard III.20 distinguish divine permission in view of the captive’s fault from any right in the captor. The Master’s theorem supplies both judgments. A payment properly owed to the captor would require the title that fraud excludes. Aquinas further explains the choice of a humble and just release in the face of pride. -/
theorem divine_permission_and_the_absence_of_a_captors_title_allow_satisfaction_without_payment_owed_to_the_captor
    {C : Type}
    (captivity : C)
    (deserved permitted wrongsCaptive justTitle owedToCaptor : C → Prop)
    (culpability : deserved captivity)
    (government : ∀ c, deserved c → permitted c)
    (fraud : wrongsCaptive captivity)
    (titleRule : ∀ c, justTitle c → ¬ wrongsCaptive c)
    (creditor : ∀ c, owedToCaptor c → justTitle c) :
    permitted captivity ∧ ¬ justTitle captivity ∧ ¬ owedToCaptor captivity := by
  have master := Lombard.just_permission_of_a_captivity_does_not_give_the_captor_a_just_claim captivity deserved permitted wrongsCaptive justTitle culpability government fraud titleRule
  exact ⟨master.1.1,master.1.2,fun owing => master.1.2 (creditor _ owing)⟩

/-- III.46.3, s. c.. Augustine On the Trinity XIII.10.13 admits another means within divine power and denies that another would be more fitting for healing human misery. Maximal fitness supplies an upper bound to the alternative while distinctness excludes uniqueness of possibility. -/
theorem a_possible_alternative_to_the_chosen_way_does_not_contradict_augustines_denial_of_a_better_way
    {M : Type}
    (passion alternative : M)
    (possible better : M → Prop)
    (available : possible alternative)
    (different : alternative ≠ passion)
    (judgment : ∀ m, possible m → ¬ better m) :
    (∃ m, possible m ∧ m ≠ passion ∧ ¬ better m) ∧ ¬ (∀ m, possible m → m = passion) := ⟨⟨alternative,available,different,judgment _ available⟩,fun unique => different (unique _ available)⟩

/-- III.46.3, co.. Aquinas compares means by the goods conducive to the end that each secures. Assume all goods of bare release also belong to the proposed Passion and a further good, such as an example of humility, accrues only to the latter. Strict inclusion follows and rules out equality of their contributions. The reading formalizes the comparison rather than presupposing a numerical measure. -/
theorem strict_inclusion_of_the_goods_secured_gives_a_reason_to_prefer_one_sufficient_means
    {M G : Type}
    (passion bare : M)
    (extra : G)
    (brings : M → G → Prop)
    (preservation : ∀ g, brings bare g → brings passion g)
    (exampleGiven : brings passion extra)
    (absent : ¬ brings bare extra) :
    (∀ g, brings bare g → brings passion g) ∧ ¬ (∀ g, brings passion g → brings bare g) := ⟨preservation,fun reverse => absent (reverse extra exampleGiven)⟩

/-- III.46.4, arg. 1. The objection presumes that fulfillment preserves every feature of the antecedent sacrifice. A single missing feature would refute that universal premise. The reply identifies the respect in which the altar and the cross correspond. -/
theorem requiring_the_antitype_to_repeat_every_feature_would_extend_a_sacrificial_instance_to_the_cross
    {F : Type}
    (mode : F)
    (inFigure inFulfillment : F → Prop)
    (earlier : inFigure mode)
    (different : ¬ inFulfillment mode) :
    ¬ (∀ f, inFigure f → inFulfillment f) := fun all => different (all mode earlier)

/-- III.46.4, ad 1. Aquinas invokes the wood of the altar in Exodus 27 and reads the fire in Christ’s offering as charity. A figure and its fulfillment can share wood while differing in material fire. He invokes Damascene against demanding likeness in every respect. -/
theorem correspondence_in_the_wood_of_the_altar_can_coexist_with_difference_in_the_fire
    {F : Type}
    (wood materialFire : F)
    (altar cross : F → Prop)
    (earlier : altar wood ∧ altar materialFire)
    (later : cross wood ∧ ¬ cross materialFire) :
    (∃ f, altar f ∧ cross f) ∧ ¬ (∀ f, altar f → cross f) := ⟨⟨wood,earlier.1,later.1⟩,fun all => later.2 (all materialFire earlier.2)⟩

/-- III.46.4, arg. 2. The objection joins Damascene’s exclusion of blameworthy sufferings to Wisdom 2 on an ignominious death. The negative inference requires treating inflicted dishonor as the kind of defect Christ excludes. -/
theorem the_objection_from_disgrace_depends_on_taking_all_external_shame_as_a_disqualifying_defect
    {E : Type}
    (cross : E)
    (outwardShame disqualifying assumed : E → Prop)
    (wisdom : outwardShame cross)
    (extension : ∀ e, outwardShame e → disqualifying e)
    (excludes : ∀ e, disqualifying e → ¬ assumed e) :
    ¬ assumed cross := excludes _ (extension _ wisdom)

/-- III.46.4, ad 2. Hebrews 12 supplies the endured shame. Aquinas places the deficiency excluded by Christ’s perfection in knowledge, grace or virtue. On the given perfection, an instance of external shame occurs without that inward defect. -/
theorem externally_inflicted_dishonor_need_not_diminish_the_virtue_of_its_recipient
    {P : Type}
    (christ : P)
    (bearsShame inwardDefect completeVirtue : P → Prop)
    (hebrews : bearsShame christ)
    (fullness : completeVirtue christ)
    (incompatible : ∀ p, completeVirtue p → ¬ inwardDefect p) :
    (bearsShame christ ∧ ¬ inwardDefect christ) ∧ ¬ (∀ p, bearsShame p → inwardDefect p) := by
  have integrity := incompatible _ fullness
  exact ⟨⟨hebrews,integrity⟩,fun all => integrity (all _ hebrews)⟩

/-- III.46.4, arg. 3. Matthew 21 calls the one who comes in the Lord’s name blessed. Deuteronomy 21 attaches a curse to hanging on a tree. If blessing excluded this predicate univocally, the two scriptural descriptions could not concern the same subject. -/
theorem joining_the_blessing_and_curse_texts_as_exclusive_personal_predicates_produces_the_objects_difficulty
    {P : Type}
    (christ : P)
    (blessed cursedUponTree onTree : P → Prop)
    (matthew : blessed christ)
    (deuteronomy : ∀ p, onTree p → cursedUponTree p)
    (exclusive : ∀ p, blessed p → ¬ cursedUponTree p) :
    ¬ onTree christ := fun hanging => exclusive _ matthew (deuteronomy _ hanging)

/-- III.46.4, ad 3. Augustine Against Faustus XIV.3–5 distinguishes two senses in which Scripture says sin or curse. Mortality follows sin and may be named from it. Christ bears that consequence without having the fault. Aquinas joins Deuteronomy 21 to 2 Corinthians 5 and Galatians 3. -/
theorem bearing_the_penal_consequence_named_by_the_curse_does_not_entail_personal_fault
    {P : Type}
    (christ : P)
    (mortal bearsConsequence personallyGuilty : P → Prop)
    (death : mortal christ)
    (penalty : ∀ p, mortal p → bearsConsequence p)
    (sinless : ¬ personallyGuilty christ) :
    (bearsConsequence christ ∧ ¬ personallyGuilty christ) ∧ ¬ (∀ p, bearsConsequence p → personallyGuilty p) := by
  have bears := penalty _ death
  exact ⟨⟨bears,sinless⟩,fun all => sinless (all _ bears)⟩

/-- III.46.4, s. c.. Philippians 2 does more than report death and obedience separately. Its specification of death on the cross lets the reader identify this same act as an instance of obedient acceptance. -/
theorem the_qualified_death_named_in_philippians_belongs_to_the_obedience_it_describes
    {E : Type}
    (passion : E)
    (obedientToDeath deathOnCross : E → Prop)
    (paul : obedientToDeath passion ∧ deathOnCross passion) :
    ∃ e, deathOnCross e ∧ obedientToDeath e := ⟨passion,paul.2,paul.1⟩

/-- III.46.4, co.. One of Aquinas’s seven considerations is universal calling. Athanasius On the Incarnation 25 connects the two outstretched hands with the old people and the Gentiles united in one Christ. Their common point of union therefore differs from any claim that the two groups are numerically one. -/
theorem an_image_joining_two_peoples_does_not_require_the_peoples_to_be_identical
    {P C : Type}
    (former gentiles : P)
    (christ : C)
    (gathers : C → P → Prop)
    (distinct : former ≠ gentiles)
    (first : gathers christ former)
    (second : gathers christ gentiles) :
    (∃ c, gathers c former ∧ gathers c gentiles) ∧ ¬ (∀ a b, gathers christ a → gathers christ b → a = b) := ⟨⟨christ,first,second⟩,fun all => distinct (all _ _ first second)⟩

end Aquinas.TheGoodsOfThePassionAndTheSenseOfFigures
