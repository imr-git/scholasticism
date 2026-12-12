import Scholasticism.Lombard.FirstCreationArguments
namespace Lombard

/-- II.3.1 §2 and 2 §§4–5. SCTA pll2d3c2-d1e3538. Two available choices exclude both forms of necessity even in the angel of lesser facility. -/
theorem unequal_natural_facility_does_not_make_a_lesser_angel_act_by_necessity {Angel : Type}
    (lesser higher : Angel)
    (facility : Angel → Nat)
    (mayGood mayEvil fixedGood fixedEvil : Angel → Prop)
    (lower : facility lesser < facility higher)
    (canGood : mayGood lesser)
    (canEvil : mayEvil lesser)
    (constraintGood : ∀ p, fixedGood p → ¬ mayEvil p)
    (constraintEvil : ∀ p, fixedEvil p → ¬ mayGood p) :
    facility lesser < facility higher ∧ ¬ fixedGood lesser ∧ ¬ fixedEvil lesser := by
  exact ⟨lower, fun h => constraintGood lesser h canEvil, fun h => constraintEvil lesser h canGood⟩

/-- II.3.4 §§7–11. SCTA pll2d3c4-d1e3697, pll2d3c4-d1e3771. Falling from an earlier good and being evil at every stage are incompatible. -/
theorem an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout {Stage : Type}
    (before after : Stage)
    (good evil : Stage → Prop)
    (origin : good before)
    (fall : evil after)
    (opposition : ∀ t, good t → ¬ evil t) :
    before ≠ after ∧ ¬ (∀ t, evil t) := by
  have innocence := opposition before origin
  exact ⟨fun same => innocence (same ▸ fall), fun constant => innocence (constant before)⟩

/-- II.4 §§1–3. SCTA pll2d4c1-d1e3517, pll2d4c1-d1e3564. Absent certainty, innocence can coexist with neither consummate beatitude nor penal misery. -/
theorem an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable {Angel : Type}
    (angel : Angel)
    (certain blessed guilty miserable : Angel → Prop)
    (uncertain : ¬ certain angel)
    (innocent : ¬ guilty angel)
    (consummation : ∀ p, blessed p → certain p)
    (penalty : ∀ p, miserable p → guilty p) :
    ¬ blessed angel ∧ ¬ miserable angel := by
  exact ⟨fun h => uncertain (consummation angel h), fun h => innocent (penalty angel h)⟩

/-- II.4, concluding account of three senses of perfection. SCTA pll2d4c1-d1e3595. An absent future good separates stage-relative from glorified completeness. -/
theorem present_completeness_for_a_stage_does_not_imply_glorified_completeness {Good : Type}
    (glory : Good)
    (dueNow dueForGlory possessed : Good → Prop)
    (complete : ∀ g, dueNow g → possessed g)
    (finalGood : dueForGlory glory)
    (notYet : ¬ possessed glory) :
    (∀ g, dueNow g → possessed g) ∧ ¬ (∀ g, dueForGlory g → possessed g) := by
  exact ⟨complete, fun allGoods => notYet (allGoods glory finalGood)⟩

/-- II.3. The proposed original condition combines ability not to fall by the gift of creation, ability to sin by free judgment, absence of vice, and inability to merit life without added grace. SCTA pll2d3c4-d1e3593. -/
theorem natural_innocence_and_the_capacity_to_stand_can_precede_the_meritorious_exercise_of_virtue {Angel : Type}
    (angel : Angel)
    (vicious innocent exercises activelyJust lovesNaturally canStand canFall meritsLife hasGrace : Angel → Prop)
    (withoutVice : ¬ vicious angel)
    (innocence : ∀ p, ¬ vicious p → innocent p)
    (exercise : ∀ p, activelyJust p → exercises p)
    (unexercised : ¬ exercises angel)
    (love : lovesNaturally angel)
    (alternatives : canStand angel ∧ canFall angel)
    (initial : ¬ hasGrace angel)
    (graceNeeded : ∀ p, meritsLife p → hasGrace p) :
    (innocent angel ∧ lovesNaturally angel ∧ ¬ activelyJust angel) ∧ (canStand angel ∧ canFall angel ∧ ¬ meritsLife angel) ∧ ¬ (∀ p, canStand p → meritsLife p) := by
  have first := angelic_innocence_precedes_exercised_virtue angel vicious innocent exercises activelyJust lovesNaturally withoutVice innocence exercise unexercised love
  have noMerit : ¬ meritsLife angel := fun earns => initial (graceNeeded angel earns)
  exact ⟨⟨first.1,first.2.2,first.2.1⟩,⟨alternatives.1,alternatives.2,noMerit⟩,fun enough => noMerit (enough angel alternatives.1)⟩

/-- II.3. Augustine asks whether a holy angel produces its first good willing by no will, a bad will, or a good will already possessed. This argument in City XII.9 addresses the origin of the holy angels’ good love, distinguished from the natural love specified in the Master’s chapter. SCTA pll2d3c6-d1e3517. -/
theorem a_first_good_will_cannot_originate_from_the_holy_angels_own_previously_good_or_evil_willing {Angel : Type}
    (holy : Angel)
    (selfOrigin actsByWill alreadyGood formerlyEvil creatorGives : Angel → Prop)
    (first : ¬ alreadyGood holy)
    (agency : ∀ p, selfOrigin p → actsByWill p)
    (cases : ∀ p, selfOrigin p → actsByWill p → alreadyGood p ∨ formerlyEvil p)
    (noGoodFromEvil : ∀ p, formerlyEvil p → ¬ selfOrigin p)
    (source :  selfOrigin holy ∨ creatorGives holy) :
    ¬ selfOrigin holy ∧ creatorGives holy := by
  have impossible : ¬ selfOrigin holy := by
    intro produces
    rcases cases holy produces (agency holy produces) with prior | evil
    · exact first prior
    · exact (noGoodFromEvil holy evil) produces
  exact ⟨impossible,source.resolve_left impossible⟩

/-- II.3. The conclusion about the holy angels is distinguished from two accounts of the fallen. Augustine allows an initially lesser gift to the latter or initial equality with greater later help for the persevering. SCTA pll2d3c4-d1e3593. -/
theorem augustines_two_accounts_of_the_fallen_leave_the_initial_measure_of_grace_open_while_agreeing_on_the_persevering_angels_further_good {Account : Type}
    (lesser equalStart : Account)
    (fallenGift holyGift : Account → Nat)
    (perseveres receivesHelp : Account → Prop)
    (difference : fallenGift lesser < holyGift lesser)
    (equality : fallenGift equalStart = holyGift equalStart)
    (steadfast : perseveres lesser ∧ perseveres equalStart)
    (assistance : receivesHelp equalStart) :
    (perseveres lesser ∧ fallenGift lesser ≠ holyGift lesser) ∧ (perseveres equalStart ∧ fallenGift equalStart = holyGift equalStart ∧ receivesHelp equalStart) ∧ lesser ≠ equalStart ∧ ¬ (∀ x, perseveres x → fallenGift x < holyGift x) := by
  have unequal := Nat.ne_of_lt difference
  have separate : lesser ≠ equalStart := fun e => unequal (e ▸ equality)
  have limit : ¬ (∀ x, perseveres x → fallenGift x < holyGift x) := by
    intro all
    have lt := all equalStart steadfast.2
    omega
  exact ⟨⟨steadfast.1,unequal⟩,⟨steadfast.2,equality,assistance⟩,separate,limit⟩

/-- II.3. The comparison relates both natural subtlety and acuity to the order of gracious gifts and assigns higher and lower dignity accordingly. The full contrast is preserved by SCTA and Magister. SCTA pll2d3c2-d1e3538. -/
theorem the_two_orders_of_angelic_rank_follow_the_apportionment_of_gifts_in_the_masters_comparison {Angel Gift : Type}
    (lower higher : Angel)
    (subtlety acuity : Angel → Nat)
    (allotted : Angel → Gift)
    (measure : Gift → Nat)
    (dignity : Angel → Nat)
    (natural : subtlety lower < subtlety higher ∧ acuity lower < acuity higher)
    (apportionment : ∀ x y, subtlety x < subtlety y → acuity x < acuity y → measure (allotted x) < measure (allotted y))
    (ranks : ∀ x y, measure (allotted x) < measure (allotted y) → dignity x < dignity y) :
    (measure (allotted lower) < measure (allotted higher) ∧ dignity lower < dignity higher) ∧ allotted lower ≠ allotted higher ∧ ¬ dignity higher < dignity lower := by
  have giftOrder := apportionment lower higher natural.1 natural.2
  have rankOrder := ranks lower higher giftOrder
  have different : allotted lower ≠ allotted higher := fun both => (Nat.ne_of_lt giftOrder) (congrArg measure both)
  exact ⟨⟨giftOrder,rankOrder⟩,different,Nat.not_lt_of_ge (Nat.le_of_lt rankOrder)⟩

/-- II.3. Origen compares a good creation with the later hostile serpent. The Master describes the interval as extremely brief. Distinguishing the stages establishes no numerical temporal measure. The construction assigns arbitrary positive units to the two endpoint readings. SCTA pll2d3c4-d1e3709. -/
theorem the_serpents_created_goodness_and_later_hostility_give_distinct_stages_without_fixing_the_measure_between_them {Stage : Type}
    (creation fall : Stage)
    (good hostile : Stage → Prop)
    (ticks : Nat)
    (original : good creation)
    (turned : hostile fall)
    (opposed : ∀ t, good t → ¬ hostile t)
    (positive : 0 < ticks) :
    creation ≠ fall ∧ ¬ (∀ t, hostile t) ∧ (∃ clock : Stage → Nat, clock creation = 0 ∧ clock fall = ticks ∧ clock creation < clock fall) := by
  letI := Classical.typeDecidableEq Stage
  have onset := an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout creation fall good hostile original turned opposed
  let clock : Stage → Nat := fun t => if t = creation then 0 else ticks
  have zero : clock creation = 0 := by simp [clock]
  have measured : clock fall = ticks := by simp [clock, Ne.symm onset.1]
  exact ⟨onset.1,onset.2,clock,zero,measured,by simpa [zero,measured] using positive⟩

/-- II.3. The homily compares two subjects. The pair’s sin and the serpent’s accursed posture are later descriptions. It does not identify the human and angelic changes or say they have equal duration. SCTA pll2d3c4-d1e3709. -/
theorem the_serpents_walk_after_the_curse_and_the_sin_of_the_first_humans_are_predicates_acquired_after_their_creation {Creature Stage : Type}
    (serpent humanPair : Creature)
    (created fell : Creature → Stage)
    (hostile : Stage → Prop)
    (sins creeps : Creature → Stage → Prop)
    (first : ¬ sins humanPair (created humanPair))
    (humanFall : sins humanPair (fell humanPair))
    (beforeCurse : ¬ creeps serpent (created serpent))
    (afterCurse : creeps serpent (fell serpent))
    (laterHostile : hostile (fell serpent))
    (original : ¬ hostile (created serpent)) :
    created humanPair ≠ fell humanPair ∧ created serpent ≠ fell serpent ∧ ¬ (∀ x t, creeps x t → creeps x (created x)) ∧ (hostile (fell serpent) ∧ ¬ (∀ t, hostile t)) := by
  have humans : created humanPair ≠ fell humanPair := fun eq => first (eq ▸ humanFall)
  have snake : created serpent ≠ fell serpent := fun eq => beforeCurse (eq ▸ afterCurse)
  have onset : hostile (fell serpent) ∧ ¬ hostile (created serpent) := ⟨laterHostile,original⟩
  exact ⟨humans,snake,fun innate => beforeCurse (innate serpent (fell serpent) afterCurse),⟨onset.1,fun alwaysHostile => onset.2 (alwaysHostile (created serpent))⟩⟩

/-- II.3. Hugh distinguishes equal distribution to recipients from equality of the gifts received. For any of the three dimensions, a uniform model and one differing only at that dimension each give a positive endowment to every recipient. Read also pll2d3c2-d1e3526. SCTA pll2d3c2-d1e3514. -/
theorem having_every_angelic_endowment_in_common_leaves_open_equality_in_each_of_the_three_respects {Angel Aspect : Type}
    (lower higher : Angel)
    (aspect : Aspect)
    (distinct : lower ≠ higher) :
    (∃ measure : Angel → Aspect → Nat, (∀ p k, 0 < measure p k) ∧ (∀ p k, measure p k = measure lower k)) ∧ (∃ measure : Angel → Aspect → Nat, (∀ p k, 0 < measure p k) ∧ measure lower aspect < measure higher aspect ∧ (∀ p k, k ≠ aspect → measure p k = measure lower k)) := by
  letI := Classical.typeDecidableEq Angel
  letI := Classical.typeDecidableEq Aspect
  constructor
  · exact ⟨fun _ _ => 1,fun _ _ => Nat.zero_lt_succ 0,fun _ _ => rfl⟩
  · let measure : Angel → Aspect → Nat := fun p k => if p = higher ∧ k = aspect then 2 else 1
    refine ⟨measure, ?_, ?_, ?_⟩
    · intro p k
      simp only [measure]
      split <;> decide
    · simp [measure,distinct]
    · intro p k other
      simp [measure,other]

/-- II.3. Greater or lesser aptitude of choice is assessed in relation to natural vigor and cognition. Its variability has a natural ground even where the lesser recipient can choose either good or evil. Hugh states the differentiation conditionally and disallows an inference to compelled choice. SCTA pll2d3c2-d1e3538. -/
theorem a_difference_of_facility_grounded_in_nature_and_knowledge_requires_a_difference_in_at_least_one_ground_without_compelling_either_choice {Angel : Type}
    (lower higher : Angel)
    (vigor acuity facility : Angel → Nat)
    (mayGood mayEvil fixedGood fixedEvil : Angel → Prop)
    (measure : ∀ x y, vigor x = vigor y → acuity x = acuity y → facility x = facility y)
    (difference : facility lower < facility higher)
    (canGood : mayGood lower)
    (canEvil : mayEvil lower)
    (constraintGood : ∀ p, fixedGood p → ¬ mayEvil p)
    (constraintEvil : ∀ p, fixedEvil p → ¬ mayGood p) :
    (vigor lower ≠ vigor higher ∨ acuity lower ≠ acuity higher) ∧ (¬ fixedGood lower ∧ ¬ fixedEvil lower) ∧ ¬ (∀ x y, facility x < facility y → fixedGood x ∨ fixedEvil x) := by
  have freedom := unequal_natural_facility_does_not_make_a_lesser_angel_act_by_necessity lower higher facility mayGood mayEvil fixedGood fixedEvil difference canGood canEvil constraintGood constraintEvil
  have ground : vigor lower ≠ vigor higher ∨ acuity lower ≠ acuity higher := by
    by_cases sameVigor : vigor lower = vigor higher
    · exact Or.inr (fun sameAcuity => (Nat.ne_of_lt difference) (measure lower higher sameVigor sameAcuity))
    · exact Or.inl sameVigor
  exact ⟨ground,freedom.2,fun all => (all lower higher difference).elim freedom.2.1 freedom.2.2⟩

/-- II.3. The Master reserves full knowledge of the distinctions among invisible natures to their creator and invokes Wisdom. Hugh reserves their exact measure, mode and limit. An ordered positive scale admits another scale with exactly the same comparisons and different values at every point. SCTA pll2d3c3-d1e3514. -/
theorem knowledge_of_the_order_of_created_endowments_does_not_determine_their_exact_measures {Angel : Type}
    (sample : Angel)
    (amount : Angel → Nat)
    (possessed : ∀ p, 0 < amount p) :
    ∃ other : Angel → Nat, (∀ p, 0 < amount p ∧ 0 < other p) ∧ (∀ x y, amount x < amount y ↔ other x < other y) ∧ (∀ p, amount p ≠ other p) ∧ other sample ≠ amount sample := by
  refine ⟨fun p => amount p + 1,fun p => ?_,?_,?_,?_⟩
  · exact ⟨possessed p,Nat.zero_lt_succ _⟩
  · intro x y
    exact (Nat.succ_lt_succ_iff).symm
  · intro p
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  · exact Nat.ne_of_gt (Nat.lt_succ_self _)

end Lombard
