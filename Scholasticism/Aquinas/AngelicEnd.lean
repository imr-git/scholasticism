import Scholasticism.Aquinas.AngelicLove

namespace Aquinas.Prima

/-- ST I.62.1. Two grades of initial happiness. -/
theorem initial_natural_perfection_and_later_glory
    (E : Type)
    (angel : E)
    (naturallyComplete alreadySees acquiredByNature : E → Prop)
    (initial : naturallyComplete angel)
    (mode : ∀ x, alreadySees x → acquiredByNature x)
    (excess : ¬ acquiredByNature angel)
    : naturallyComplete angel ∧ ¬ alreadySees angel := ⟨initial, fun h => excess (mode angel h)⟩

/-- ST I.62.2. Grace as principle of conversion. -/
theorem conversion_to_glory_requires_grace
    (E : Type)
    (angel : E)
    (turnsToGlory naturallySufficient helpedByGrace : E → Prop)
    (motion : ∀ x, turnsToGlory x → naturallySufficient x ∨ helpedByGrace x)
    (proportion : ¬ naturallySufficient angel)
    : turnsToGlory angel → helpedByGrace angel := by
  intro turn
  rcases motion angel turn with nature | grace
  · exact (proportion nature).elim
  · exact grace

/-- ST I.62.3. Initial grace as a probable account. -/
theorem grace_at_creation_on_the_analogy_of_a_seed
    (E F : Type)
    (angel : E)
    (glory grace : F)
    (seedOf : F → F → Prop)
    (intended : E → F → Prop)
    (initiallyGiven : E → F → Prop)
    (endOfCreation : intended angel glory)
    (seminal : seedOf grace glory)
    (analogy : ∀ a f g, intended a g → seedOf f g → initiallyGiven a f)
    : initiallyGiven angel grace := analogy angel grace glory endOfCreation seminal

/-- ST I.62.4. Meriting an end and enjoying it. -/
theorem merit_requires_grace_before_fruition
    (T : Type)
    (meriting enjoying initialGrace perfectedGrace : T → Prop)
    (principleOfMerit : ∀ t, meriting t → initialGrace t)
    (enjoyment : ∀ t, enjoying t → perfectedGrace t)
    (difference : ∀ t, initialGrace t → ¬ perfectedGrace t)
    : ∀ t, meriting t → initialGrace t ∧ ¬ enjoying t := fun t m => ⟨principleOfMerit t m, fun joy => difference t (principleOfMerit t m) (enjoyment t joy)⟩

/-- ST I.62.5. One act of charity in the angelic mode. -/
theorem one_act_of_charity_and_immediate_fruition
    (E T : Type)
    (angel : E)
    (firstAct : T)
    (charitable meritorious : E → T → Prop)
    (fruitionAfter : E → T → Prop)
    (freeAct : charitable angel firstAct)
    (merit : ∀ x t, charitable x t → meritorious x t)
    (angelicMode : ∀ t, meritorious angel t → fruitionAfter angel t)
    : meritorious angel firstAct ∧ fruitionAfter angel firstAct := ⟨merit angel firstAct freeAct, angelicMode firstAct (merit angel firstAct freeAct)⟩

/-- ST I.62.6. Natural capacity and the degree of a gift. -/
theorem different_capacities_and_degrees_of_glory
    (E : Type)
    (moreGifted strongerConversion moreGrace moreGlory : E → E → Prop)
    (response : ∀ a b, moreGifted a b → strongerConversion a b)
    (grace : ∀ a b, strongerConversion a b → moreGrace a b)
    (glory : ∀ a b, strongerConversion a b → moreGlory a b)
    : ∀ a b, moreGifted a b → moreGrace a b ∧ moreGlory a b := fun a b h => ⟨grace a b (response a b h), glory a b (response a b h)⟩

/-- ST I.62.7. Preservation of nature in glory. -/
theorem natural_acts_preserved_in_beatitude
    (E F : Type)
    (angel : E)
    (knowing loving : F)
    (naturalAct preservedInGlory : E → F → Prop)
    (nature : naturalAct angel knowing ∧ naturalAct angel loving)
    (perfection : ∀ x f, naturalAct x f → preservedInGlory x f)
    : preservedInGlory angel knowing ∧ preservedInGlory angel loving := ⟨perfection angel knowing nature.1, perfection angel loving nature.2⟩

/-- ST I.62.8. Why a blessed angel cannot sin. -/
theorem the_vision_of_goodness_excludes_sin
    (E F : Type)
    (blessed : E → Prop)
    (willedBy attendsToGod sinful : F → E → Prop)
    (vision : ∀ a f, blessed a → willedBy f a → attendsToGod f a)
    (aversion : ∀ f a, sinful f a → willedBy f a ∧ ¬ attendsToGod f a)
    : ∀ a, blessed a → ∀ f, ¬ sinful f a := fun a h f sin => (aversion f a sin).2 (vision a f h (aversion f a sin).1)

/-- ST I.62.9. A determinate degree as the end of predestination. -/
theorem attained_grade_is_the_determinate_end
    (E F : Type)
    (a : E)
    (granted reached : E → F)
    (higher : F → F → Prop)
    (canAdvance : E → Prop)
    (attainment : reached a = granted a)
    (assignedEnd : ∀ g, higher g (granted a) → ¬ g = granted a)
    (finality : canAdvance a → ∃ g, higher g (reached a) ∧ g = granted a)
    : ¬ canAdvance a := by
  intro increase
  obtain ⟨g, above, destined⟩ := finality increase
  exact assignedEnd g (attainment ▸ above) destined

/-- ST I.63.1. Created nature considered apart from confirmation. -/
theorem a_created_will_has_a_rule_beyond_itself
    (E : Type)
    (angel : E)
    (identicalToRule whollySelfMeasured naturallyIndefectible : E → Prop)
    (identity : ∀ x, naturallyIndefectible x → whollySelfMeasured x)
    (rule : ∀ x, whollySelfMeasured x → identicalToRule x)
    (creature : ¬ identicalToRule angel)
    : ¬ naturallyIndefectible angel := fun fixed => creature (rule angel (identity angel fixed))

/-- ST I.63.2. Pride before envy. -/
theorem envy_depends_on_the_desire_for_singular_excellence
    (E F : Type)
    (a : E)
    (goodOfOther : F)
    (envies : E → F → Prop)
    (seenAsObstacle : F → E → Prop)
    (wantsSingularRank : E → Prop)
    (envy : envies a goodOfOther)
    (obstacle : ∀ x f, envies x f → seenAsObstacle f x)
    (pride : ∀ x, seenAsObstacle goodOfOther x → wantsSingularRank x)
    : wantsSingularRank a := pride a (obstacle a goodOfOther envy)

/-- ST I.63.3. The disordered claim to divine likeness. -/
theorem two_readings_of_the_aspiration_to_be_like_god
    (E : Type)
    (a : E)
    (treatsNatureAsEnd claimsGloryByNature seeksSelfSufficiency : E → Prop)
    (alternatives : treatsNatureAsEnd a ∨ claimsGloryByNature a)
    (firstRoute : ∀ x, treatsNatureAsEnd x → seeksSelfSufficiency x)
    (secondRoute : ∀ x, claimsGloryByNature x → seeksSelfSufficiency x)
    : seeksSelfSufficiency a := alternatives.elim (firstRoute a) (secondRoute a)

/-- ST I.63.4. The goodness of a created nature. -/
theorem a_demon_is_not_evil_by_nature
    (E : Type)
    (demon hasNature naturalOrientation essentiallyEvil : E → Prop)
    (creation : ∀ x, demon x → hasNature x)
    (naturalGood : ∀ x, hasNature x → naturalOrientation x)
    (perversity : ∀ x, essentiallyEvil x → ¬ naturalOrientation x)
    : ∀ x, demon x → ¬ essentiallyEvil x := fun x h evil => perversity x evil (naturalGood x (creation x h))

/-- ST I.63.5. The first instant of angelic action. -/
theorem no_first_instant_fault_caused_by_the_creator
    (E : Type)
    (angel : E)
    (firstFault faultFromMaker : E → Prop)
    (dependence : ∀ x, firstFault x → faultFromMaker x)
    (perfection : ¬ faultFromMaker angel)
    : ¬ firstFault angel := fun h => perfection (dependence angel h)

/-- ST I.63.6. The timing of the fall as a conditional account. -/
theorem the_early_fall_on_the_initial_grace_hypothesis
    (E : Type)
    (a : E)
    (firstMerit immediateGlory obstacle : E → Prop)
    (initial : firstMerit a)
    (consequence : ∀ x, firstMerit x → ¬ obstacle x → immediateGlory x)
    (fallen : ¬ immediateGlory a)
    : obstacle a := Classical.byContradiction (fun clear => fallen (consequence a initial clear))

/-- ST I.63.7. Natural proneness and a motive for pride. -/
theorem two_considerations_in_ranking_the_first_fallen_angel
    (E : Type)
    (higher lower : E)
    (lessProne strongerMotive : E → E → Prop)
    (higherRank : E → E → Prop)
    (rank : higherRank higher lower)
    (nature : ∀ a b, higherRank a b → lessProne a b)
    (pride : ∀ a b, higherRank a b → strongerMotive a b)
    : lessProne higher lower ∧ strongerMotive higher lower := ⟨nature higher lower rank, pride higher lower rank⟩

/-- ST I.63.8. The first angel and the consent of others. -/
theorem suggestion_and_free_consent_in_the_fall
    (E : Type)
    (chief follower : E)
    (suggests consentsTo subjectTo : E → E → Prop)
    (culpable : E → Prop)
    (influence : suggests chief follower)
    (assent : consentsTo follower chief)
    (fault : ∀ x y, suggests x y → consentsTo y x → culpable y)
    (justice : ∀ x y, culpable x → consentsTo x y → subjectTo x y)
    : culpable follower ∧ subjectTo follower chief := by
  have guilt := fault chief follower influence assent
  exact ⟨guilt, justice follower chief guilt assent⟩

/-- ST I.63.9. A qualitative argument about the number who fell. -/
theorem rarity_of_what_is_contrary_to_inclination
    (E : Type)
    (steadfast fallen : Nat)
    (regular exceptional : E)
    (frequency : E → Nat)
    (natural : frequency regular = steadfast)
    (contrary : frequency exceptional = fallen)
    (normally : frequency exceptional < frequency regular)
    : fallen < steadfast := by
  rw [← contrary, ← natural]
  exact normally

/-- ST I.64.1. The kinds of cognition remaining after the fall. -/
theorem loss_of_charity_and_retention_of_natural_science
    (E : Type)
    (fallen naturalCapacity naturalKnowledge charity affectiveVision : E → Prop)
    (preserved : ∀ x, fallen x → naturalCapacity x)
    (knowledge : ∀ x, naturalCapacity x → naturalKnowledge x)
    (loss : ∀ x, fallen x → ¬ charity x)
    (friendship : ∀ x, affectiveVision x → charity x)
    : ∀ x, fallen x → naturalKnowledge x ∧ ¬ affectiveVision x := fun x h => ⟨knowledge x (preserved x h), fun v => loss x h (friendship x v)⟩

/-- ST I.64.2. Fixity of an angelic final choice. -/
theorem a_fixed_angelic_choice_and_later_obstinacy
    (E T : Type)
    (a : E)
    (first later : T)
    (holdsBadEnd : E → T → Prop)
    (subsequent : T → T → Prop)
    (choice : holdsBadEnd a first)
    (laterTime : subsequent first later)
    (immobility : ∀ x t u, holdsBadEnd x t → subsequent t u → holdsBadEnd x u)
    : holdsBadEnd a first ∧ holdsBadEnd a later := ⟨choice, immobility a first later choice laterTime⟩

/-- ST I.64.3. Sorrow in a spiritual will. -/
theorem rational_sorrow_without_sensory_passion
    (E : Type)
    (demon : E)
    (frustrated rationalSorrow sensoryPassion embodied : E → Prop)
    (deprivation : frustrated demon)
    (reluctance : ∀ x, frustrated x → rationalSorrow x)
    (organs : ∀ x, sensoryPassion x → embodied x)
    (spiritual : ¬ embodied demon)
    : rationalSorrow demon ∧ ¬ sensoryPassion demon := ⟨reluctance demon deprivation, fun p => spiritual (organs demon p)⟩

/-- ST I.64.4. An interim assignment and final punishment. -/
theorem punishment_and_an_interim_providential_task
    (E T : Type)
    (demon : E)
    (interim : T)
    (punished tests : E → T → Prop)
    (punitiveRole trialRole : E → T → Prop)
    (condition : punished demon interim)
    (task : tests demon interim)
    (retribution : ∀ x t, punished x t → punitiveRole x t)
    (governance : ∀ x t, tests x t → trialRole x t)
    : punitiveRole demon interim ∧ trialRole demon interim := ⟨retribution demon interim condition, governance demon interim task⟩

end Aquinas.Prima
