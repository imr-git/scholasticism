import Scholasticism.Aquinas.ThePrincipalGiverAndThePreparationOfTheRecipient

namespace Aquinas.OneEndDifferentMeasuresAndEvidenceOfGrace

/-- I-II.112.4, arg. 1. Wisdom 6 speaks of the maker caring for small and great. The objection transfers uniformity of care to the particular measures bestowed. -/
theorem equal_care_for_small_and_great_implies_equal_gifts_only_if_care_and_its_effects_are_measured_in_the_same_way
    {P M : Type}
    (small great : P)
    (care measure : P → M)
    (wisdom : care small = care great)
    (transfer : ∀ p q, care p = care q → measure p = measure q) :
    measure small = measure great := transfer small great wisdom

/-- I-II.112.4, ad 1. Aquinas distinguishes the simplicity of God’s act from the plurality of its effects in created recipients. -/
theorem a_single_act_of_providence_may_assign_unequal_measures_to_two_recipients
    {P A M : Type}
    (small great : P)
    (source : P → A)
    (measure : P → M)
    (simple : source small = source great)
    (distribution : measure small ≠ measure great) :
    (source small = source great ∧ measure small ≠ measure great) ∧ ¬ (∀ p q, source p = source q → measure p = measure q) := ⟨⟨simple,distribution⟩,fun all => distribution (all small great simple)⟩

/-- I-II.112.4, arg. 2. The objection takes a relation to the supreme end to exclude every kind of more and less. The inference needs a collapse of rank of end and intensity. -/
theorem the_impossibility_of_an_end_greater_than_god_sets_no_direct_bound_on_different_recipients_degrees_of_participation
    {G : Type}
    (gift : G)
    (hasHighestEnd admitsDegrees : G → Prop)
    (endOfGrace : hasHighestEnd gift)
    (singleScale : ∀ g, hasHighestEnd g → ¬ admitsDegrees g) :
    ¬ admitsDegrees gift := singleScale gift endOfGrace

/-- I-II.112.4, ad 2. Aquinas distinguishes how great the object is from how perfectly a person participates in it, applying the distinction to present grace and final glory. -/
theorem a_common_supreme_object_is_compatible_with_a_difference_in_the_subjects_measure_of_participation
    {P G D : Type}
    (a b : P)
    (endOf : P → G)
    (measure : P → D)
    (common : endOf a = endOf b)
    (different : measure a ≠ measure b) :
    (endOf a = endOf b ∧ measure a ≠ measure b) ∧ ¬ (∀ x y, endOf x = endOf y → measure x = measure y) := ⟨⟨common,different⟩,Aquinas.MoralCauseOfGrace.a_common_end_permits_diverse_measures_of_grace endOf measure a b common different⟩

/-- I-II.112.4, arg. 3. The third objection follows from the univocal transfer of substantial life to life by grace. -/
theorem calling_grace_the_life_of_the_soul_would_exclude_degrees_if_every_use_of_life_were_substantial
    {L : Type}
    (graceLife : L)
    (substantial gradable : L → Prop)
    (transfer : substantial graceLife)
    (indivisible : ∀ x, substantial x → ¬ gradable x) :
    ¬ gradable graceLife := indivisible graceLife transfer

/-- I-II.112.4, ad 3. Natural life concerns the substance, whereas the soul participates in grace as an accidental perfection. Aquinas assigns the predicate of increase according to this mode. -/
theorem substantial_natural_life_and_accidentally_participated_life_do_not_share_the_same_rule_for_increase
    {L : Type}
    (natural graced : L)
    (substantial accidental gradable : L → Prop)
    (modes : substantial natural ∧ accidental graced)
    (fixed : ∀ x, substantial x → ¬ gradable x)
    (degrees : ∀ x, accidental x → gradable x) :
    (¬ gradable natural ∧ gradable graced) ∧ natural ≠ graced := by
  have n := fixed natural modes.1
  have g := degrees graced modes.2
  exact ⟨⟨n,g⟩,fun eq => n (eq.symm ▸ g)⟩

/-- I-II.112.4, s. c.. Ephesians 4:7 says that grace is given according to Christ’s measure. The nonuniformity of measures is a separate reading, illuminated by the variety which follows in the chapter. -/
theorem a_gift_measured_out_to_each_recipient_in_ephesians_establishes_inequality_when_the_measures_themselves_vary
    {P M : Type}
    (a b : P)
    (apportioned received : P → M)
    (variety : apportioned a ≠ apportioned b)
    (rule : ∀ p, received p = apportioned p) :
    received a ≠ received b := fun eq => variety ((rule a).symm.trans (eq.trans (rule b)))

/-- I-II.112.4, co.. The differentiated measures in Ephesians 4 serve the common body. Aquinas distinguishes their proximate explanation in the recipients from the divine preparation of those recipients. -/
theorem differing_preparations_can_explain_differing_receptions_proximately_without_displacing_the_giver_as_the_source_of_preparation
    {P M : Type}
    (a b : P)
    (preparation measure : P → M)
    (preparedByGod contributes : P → Prop)
    (different : preparation a ≠ preparation b)
    (correspondence : ∀ p q, preparation p ≠ preparation q → measure p ≠ measure q)
    (giver : ∀ p, preparedByGod p)
    (members : contributes a ∧ contributes b) :
    (measure a ≠ measure b ∧ preparedByGod a ∧ preparedByGod b) ∧ (contributes a ∧ contributes b) := ⟨⟨correspondence a b different,giver a,giver b⟩,members⟩

/-- I-II.112.5, arg. 1. The print’s ab eo identifies the human possessor as the proposed knower. The electronic a Deo changes the subject. The objection assumes what is intrinsically present is known with certainty. -/
theorem the_knowledge_in_the_leonine_first_objection_belongs_to_the_person_who_has_the_grace
    {P F : Type}
    (person : P)
    (grace : F)
    (present knowsCertainly : P → F → Prop)
    (inhabits : present person grace)
    (augustinianRule : ∀ p f, present p f → knowsCertainly p f) :
    knowsCertainly person grace := augustinianRule person grace inhabits

/-- I-II.112.5, ad 1. Augustine’s account is restricted to experience of interior principles through their acts. Immediate awareness of an act is distinguished from certainty about every habitual principle. -/
theorem the_will_is_experienced_through_willing_and_life_through_vital_operations_without_direct_inspection_of_every_intrinsic_principle
    {P A F : Type}
    (disciple : P)
    (act : A)
    (will : F)
    (perceives : P → A → Prop)
    (manifests : A → F → Prop)
    (experiences : P → F → Prop)
    (exercise : perceives disciple act)
    (sign : manifests act will)
    (recognition : ∀ p a f, perceives p a → manifests a f → experiences p f) :
    experiences disciple will ∧ (∃ a, perceives disciple a ∧ manifests a will) := ⟨recognition disciple act will exercise sign,⟨act,exercise,sign⟩⟩

/-- I-II.112.5, arg. 2. Wisdom 7:17 concerns knowledge received of God. The objection concludes that the same certitude follows the reception of grace. -/
theorem knowing_one_has_received_scientific_knowledge_transfers_to_grace_only_if_all_divine_gifts_are_equal_in_self_disclosure
    {G : Type}
    (knowledge grace : G)
    (given known : G → Prop)
    (wisdom : given knowledge ∧ known knowledge)
    (graceGiven : given grace)
    (transfer : ∀ g h, given g → known g → given h → known h) :
    known grace := transfer knowledge grace wisdom.1 wisdom.2 graceGiven

/-- I-II.112.5, ad 2. Aquinas distinguishes the proper operation of these dispositions of intellect from the appetitive perfection of grace and charity. -/
theorem certainty_belonging_to_science_and_faith_as_intellectual_perfections_does_not_follow_merely_from_grace_being_a_gift
    {G : Type}
    (science charity : G)
    (intellectual appetitive selfCertain : G → Prop)
    (sciences : intellectual science)
    (love : appetitive charity)
    (certainty : ∀ g, intellectual g → selfCertain g)
    (limit : ¬ selfCertain charity) :
    (selfCertain science ∧ appetitive charity) ∧ ¬ (∀ g, appetitive g → selfCertain g) := ⟨⟨certainty science sciences,love⟩,fun all => limit (all charity love)⟩

/-- I-II.112.5, arg. 3. The objection appeals to Ephesians 5:13 and the known darkness of a particular fault. It assumes that intensity of light is always favorable for this knower. -/
theorem the_analogy_of_light_and_dark_transfers_knowledge_of_sin_to_grace_only_on_a_common_scale_of_visibility
    {G : Type}
    (fault grace : G)
    (moreLuminous : G → G → Prop)
    (known : G → Prop)
    (visibleFault : known fault)
    (light : moreLuminous grace fault)
    (transfer : ∀ g h, moreLuminous g h → known h → known g) :
    known grace := transfer grace fault light visibleFault

/-- I-II.112.5, ad 3. The excessive brightness of the end, illustrated by 1 Timothy 6:16, prevents an argument from the knowability of sins to certitude about grace. -/
theorem a_familiar_changeable_object_and_inaccessible_divine_light_supply_different_principles_of_self_knowledge
    {O : Type}
    (finiteGood divineEnd : O)
    (accessible knowsFromObject : O → Prop)
    (familiar : accessible finiteGood)
    (inaccessible : ¬ accessible divineEnd)
    (judging : ∀ a, knowsFromObject a → accessible a) :
    (accessible finiteGood ∧ ¬ knowsFromObject divineEnd) ∧ finiteGood ≠ divineEnd := ⟨⟨familiar,fun h => inaccessible (judging divineEnd h)⟩,fun eq => inaccessible (eq ▸ familiar)⟩

/-- I-II.112.5, arg. 4. The objection reads the object of knowing in 1 Corinthians 2:12 as covering every received gift including this person’s present state. -/
theorem knowing_by_the_spirit_what_has_been_given_establishes_self_knowledge_of_grace_under_an_unrestricted_reading_of_what_is_given
    {P G : Type}
    (disciple : P)
    (grace : G)
    (given knowsGift : P → G → Prop)
    (gift : given disciple grace)
    (reading : ∀ p g, given p g → knowsGift p g) :
    knowsGift disciple grace := reading disciple grace gift

/-- I-II.112.5, ad 4. Aquinas gives two interpretations of 1 Corinthians 2. The common grant in hope and a privileged revelation are alternative scopes for the knowledge mentioned. -/
theorem the_certitude_of_faith_about_promised_glory_and_a_particular_revelation_about_a_person_have_different_objects
    {P : Type}
    (disciple : P)
    (promisedGlory privileged knowsPromise knowsOwnState : P → Prop)
    (text : promisedGlory disciple ∨ privileged disciple)
    (faith : ∀ p, promisedGlory p → knowsPromise p)
    (revelation : ∀ p, privileged p → knowsOwnState p) :
    knowsPromise disciple ∨ knowsOwnState disciple := text.elim (fun h => Or.inl (faith disciple h)) (fun h => Or.inr (revelation disciple h))

/-- I-II.112.5, arg. 5. Genesis 22:12 supplies the attribution. Aquinas records the gloss indicating knowledge given to Abraham, as distinct from learning on God’s side. -/
theorem reading_now_i_know_as_i_made_you_know_would_give_abraham_knowledge_of_his_grace_if_knowledge_of_chaste_fear_transfers_to_its_precondition
    {P : Type}
    (abraham : P)
    (knowsFear knowsGrace : P → Prop)
    (disclosure : knowsFear abraham)
    (bridge : ∀ p, knowsFear p → knowsGrace p) :
    knowsGrace abraham := bridge abraham disclosure

/-- I-II.112.5, ad 5. Aquinas offers two readings of Genesis 22. On one the exhibited act supplies experience; on the other God reveals the matter to Abraham. -/
theorem abrahams_act_can_be_experiential_evidence_of_fear_while_revelation_is_a_second_way_to_read_the_disclosure
    {P : Type}
    (abraham : P)
    (acts reverenceRevealed experiences knowsByRevelation : P → Prop)
    (alternatives : acts abraham ∨ reverenceRevealed abraham)
    (sign : ∀ p, acts p → experiences p)
    (disclosure : ∀ p, reverenceRevealed p → knowsByRevelation p) :
    experiences abraham ∨ knowsByRevelation abraham := alternatives.elim (fun h => Or.inl (sign abraham h)) (fun h => Or.inr (disclosure abraham h))

/-- I-II.112.5, s. c.. The counterauthority denies access to a criterion of worthiness. The conclusion is later qualified by a possible special revelation. -/
theorem ecclesiastess_language_about_hate_and_love_blocks_a_natural_certainty_of_grace_if_such_certainty_would_decide_worthiness
    {P : Type}
    (disciple : P)
    (knowsOfLove ordinaryCertainty : P → Prop)
    (ecclesiastes : ¬ knowsOfLove disciple)
    (consequence : ∀ p, ordinaryCertainty p → knowsOfLove p) :
    ¬ ordinaryCertainty disciple := fun h => ecclesiastes (consequence disciple h)

/-- I-II.112.5, co.. Aquinas distinguishes three modes of knowing. The evidence may be genuine when the proper divine principle for an independent demonstration is unavailable. A privileged revelation supplies a separate title to certainty. -/
theorem a_good_conscience_provides_experiential_evidence_while_certainty_by_revelation_and_ordinary_demonstration_have_different_conditions
    {P : Type}
    (believer favored : P)
    (signs knowsPrinciple ordinary revelation assured : P → Prop)
    (experiences : signs believer)
    (hidden : ¬ knowsPrinciple believer)
    (demonstration : ∀ p, ordinary p → knowsPrinciple p)
    (privilege : revelation favored)
    (disclosure : ∀ p, revelation p → assured p) :
    (signs believer ∧ ¬ ordinary believer) ∧ assured favored ∧ ¬ (∀ p, signs p → ordinary p) := by
  have ordinaryLimit := Aquinas.MoralCauseOfGrace.ordinary_signs_of_grace_are_not_infallible_self_knowledge signs knowsPrinciple ordinary believer experiences hidden demonstration
  exact ⟨ordinaryLimit,disclosure favored privilege,fun all => ordinaryLimit.2 (all believer experiences)⟩

end Aquinas.OneEndDifferentMeasuresAndEvidenceOfGrace
