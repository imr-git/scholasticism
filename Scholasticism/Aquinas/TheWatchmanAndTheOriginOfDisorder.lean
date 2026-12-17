import Scholasticism.Aquinas.ProvidenceAndTheDifferentRespectsInACalamity
import Scholasticism.Aquinas.MoralDivineCausality
import Scholasticism.Aquinas.TheThreeGroundsForComparingMaliceAndPassion

namespace Aquinas.TheWatchmanAndTheOriginOfDisorder

/-- I-II.79.1, arg. 1. The objection combines Romans 1:28 with Augustine’s language transmitted in the Pauline gloss. Its conclusion requires that handing someone over actually produces the unruly condition followed. -/
theorem the_roman_handing_over_would_imply_authorship_of_fault_if_it_meant_producing_the_disordered_disposition
    {P : Type}
    (person : P)
    (handed actsWrong producesDisposition causesFault : P → Prop)
    (apostle : handed person ∧ actsWrong person)
    (reading : ∀ p, handed p → producesDisposition p)
    (cause : ∀ p, producesDisposition p → actsWrong p → causesFault p) :
    causesFault person := cause _ (reading _ apostle.1) apostle.2

/-- I-II.79.1, ad 1. Aquinas construes Romans 1 in light of the prior fault. Augustine and the gloss distinguish mercy in the good from prior desert in the evil. Aquinas adds his account of nonprevention. -/
theorem a_person_can_follow_an_already_disordered_judgment_when_left_to_it_without_the_judgment_being_first_produced_by_the_handing_over
    {P T : Type}
    (person : P)
    (earlier later : T)
    (hasDisorder handed : P → T → Prop)
    (firstAcquired : P → T → Prop)
    (precedes : T → T → Prop)
    (prior : hasDisorder person earlier ∧ precedes earlier later)
    (permission : handed person later)
    (onset : ∀ p t, firstAcquired p t → ¬ (∃ s, precedes s t ∧ hasDisorder p s)) :
    (handed person later ∧ ¬ firstAcquired person later) ∧ ¬ (∀ p t, handed p t → firstAcquired p t) := by
  have n := fun f => onset person later f ⟨earlier,prior.2,prior.1⟩
  exact ⟨⟨permission,n⟩,fun all => n (all _ _ permission)⟩

/-- I-II.79.1, arg. 2. The objection appeals to Wisdom 14:11 and reads the preposition translated as for as a causal explanation of why the things were made. -/
theorem the_wisdom_text_about_a_snare_would_ascribe_provocation_to_the_creator_if_a_result_of_misuse_were_the_purpose_of_creation
    {C : Type}
    (thing : C)
    (created becomesSnare madeToProvoke provocation : C → Prop)
    (wisdom : created thing ∧ becomesSnare thing)
    (reading : ∀ x, created x → becomesSnare x → madeToProvoke x)
    (motive : ∀ x, madeToProvoke x → provocation x) :
    provocation thing := motive _ (reading _ wisdom.1 wisdom.2)

/-- I-II.79.1, ad 2. The further clause about the feet of the foolish controls the reading of Wisdom 14:11. The creature’s proper end and the use made of it can diverge. -/
theorem the_use_of_a_creature_as_a_snare_can_be_a_consequence_of_foolish_use_without_describing_its_creators_purpose
    {C E : Type}
    (thing : C)
    (due misuse : E)
    (intended usedFor : C → E → Prop)
    (trapped : C → Prop)
    (order : intended thing due)
    (user : usedFor thing misuse)
    (difference : due ≠ misuse)
    (proper : ∀ x e, intended x e → e = due)
    (consequence : ∀ x, usedFor x misuse → trapped x) :
    (trapped thing ∧ intended thing due ∧ ¬ intended thing misuse) ∧ ¬ (∀ x, trapped x → intended x misuse) := by
  have t := consequence _ user
  have n := fun h => difference (proper thing misuse h).symm
  exact ⟨⟨t,order,n⟩,fun all => n (all _ t)⟩

/-- I-II.79.1, arg. 3. Aquinas repeats the difficulty in the Prima about a cause of a cause. The universal transfer gives the contested conclusion about the effects of dependence. -/
theorem the_unrestricted_transfer_of_secondary_effects_would_carry_even_the_defective_effect_of_free_choice_to_its_first_cause
    {K : Type}
    (god : K)
    (evil good : K → Prop)
    (originates produces : K → K → Prop)
    (secondary : ∀ e, evil e → (∃ g, good g ∧ produces g e))
    (first : ∀ g, good g → originates god g)
    (transfer : ∀ x y z, originates x y → produces y z → produces x z) :
    ∀ e, evil e → produces god e := by
  intro e w
  obtain ⟨g,_,p⟩ := Aquinas.Prima.unrestricted_transfer_from_every_secondary_effect_to_the_first_cause_would_include_its_defective_character K god evil good originates produces secondary first transfer e w
  exact p.2

/-- I-II.79.1, ad 3. Aquinas restricts transfer to an effect attributable to a secondary agent in its subordination. The disobedient servant exemplifies the special respect in which this condition fails. -/
theorem a_servants_deed_contrary_to_the_masters_order_can_exercise_a_dependent_power_without_being_done_under_that_order
    {A : Type}
    (order breach : A)
    (powerReceived conforms attributed : A → Prop)
    (cases : (powerReceived order ∧ conforms order) ∧ (powerReceived breach ∧ ¬ conforms breach))
    (imputation : ∀ a, attributed a ↔ powerReceived a ∧ conforms a) :
    (attributed order ∧ ¬ attributed breach) ∧ ¬ (∀ a, powerReceived a → attributed a) := by
  have a := (imputation _).2 cases.1
  have n := fun h => cases.2.2 ((imputation _).1 h).2
  exact ⟨⟨a,n⟩,fun all => n (all _ cases.2.1)⟩

/-- I-II.79.1, arg. 4. Amos 3:6 and Isaiah 45:7 call a penal loss evil. The objection generalizes divine compatibility under that description to culpable aversion. -/
theorem amos_and_isaiah_support_the_attribution_of_a_calamity_called_evil_before_any_transfer_of_that_attribution_to_fault
    {K : Type}
    (calamity fault : K)
    (publicCalamity calledEvil attributed : K → Prop)
    (prophets : publicCalamity calamity ∧ attributed calamity)
    (language : ∀ e, publicCalamity e → calledEvil e)
    (offense : calledEvil fault)
    (transfer : (∃ e, calledEvil e ∧ attributed e) → ∀ e, calledEvil e → attributed e) :
    attributed fault := by
  have p := Aquinas.Prima.the_prophetic_use_of_evil_for_a_calamity_can_support_divine_authorship_of_something_so_named K calamity publicCalamity calledEvil attributed prophets language
  exact transfer p.1 _ offense

/-- I-II.79.1, ad 4. The reply assigns different opposed goods to penalty and fault. The order that justifies a punishment cannot as such explain the offender’s departure from that order. -/
theorem a_just_penalty_can_deprive_a_person_of_a_good_while_the_fault_it_judges_violates_the_order_of_divine_goodness
    {K : Type}
    (penalty fault : K)
    (justResponseTo : K → K → Prop)
    (ordained disordered removesPrivateGood : K → Prop)
    (judgment : justResponseTo penalty fault)
    (justice : ∀ p f, justResponseTo p f → ordained p)
    (wrong : disordered fault)
    (agency : ∀ f, disordered f → ¬ ordained f)
    (cost : removesPrivateGood penalty) :
    (removesPrivateGood penalty ∧ ordained penalty ∧ ¬ ordained fault) ∧ penalty ≠ fault := by
  have r := Aquinas.Prima.the_good_of_just_order_can_explain_the_penalty_without_entering_the_origin_of_the_fault_it_punishes K penalty fault justResponseTo ordained disordered judgment justice wrong agency
  exact ⟨⟨cost,r.1⟩,r.2⟩

/-- I-II.79.1, s. c.. Aquinas joins Wisdom 11:24 with Wisdom 14:9, selecting impiety itself from the second text as the prohibited object. -/
theorem wisdoms_denial_that_god_hates_what_he_makes_combines_with_its_condemnation_of_impiety_to_exclude_making_impiety
    {K : Type}
    (impiety : K)
    (made hated : K → Prop)
    (wisdomEleven : ∀ x, made x → ¬ hated x)
    (wisdomFourteen : hated impiety) :
    ¬ made impiety ∧ ¬ (∀ x, hated x → made x) := by
  have n := fun h => wisdomEleven impiety h wisdomFourteen
  exact ⟨n,fun all => n (all _ wisdomFourteen)⟩

/-- I-II.79.1, co.. Aquinas distinguishes directly inclining will away from the divine end from culpably omitting intervention. Ezekiel’s watchman has a commission and the pilot case presupposes capability and duty. The final argument appeals to the divine order of wisdom and justice. -/
theorem the_order_to_the_last_end_and_the_condition_of_an_owed_intervention_exclude_two_distinct_accounts_of_divine_authorship
    {A : Type}
    (act : A)
    (direct aversion divineMotion aidDue imputableOmission justWithholding : A → Prop)
    (account : ∀ a, direct a → divineMotion a ∧ aversion a)
    (order : ∀ a, divineMotion a → ¬ aversion a)
    (justice : justWithholding act)
    (obligation : ∀ a, justWithholding a → ¬ aidDue a)
    (omission : ∀ a, imputableOmission a → aidDue a) :
    ¬ direct act ∧ ¬ imputableOmission act := by
  have n := Aquinas.MoralDivineCausality.an_omission_is_imputable_only_if_aid_was_due aidDue imputableOmission justWithholding act justice obligation omission
  exact ⟨fun d => order _ (account _ d).1 (account _ d).2,n⟩

end Aquinas.TheWatchmanAndTheOriginOfDisorder
