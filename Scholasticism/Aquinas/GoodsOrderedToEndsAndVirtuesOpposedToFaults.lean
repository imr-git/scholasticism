import Scholasticism.Aquinas.CommonLiabilityAndUnequalDisorders

namespace Aquinas.GoodsOrderedToEndsAndVirtuesOpposedToFaults

/-- I-II.73.3, arg. 1. The objection assigns gravity to quality and the object to matter. Its conclusion requires those roles to exclude one another. -/
theorem calling_the_object_matter_excludes_its_role_in_gravity_only_if_matter_cannot_also_specify_the_form_of_the_act
    {O : Type}
    (objectChosen : O)
    (matter specifies affectsGravity : O → Prop)
    (objectIsMatter : matter objectChosen)
    (firstExclusion : ∀ x, matter x → ¬ specifies x)
    (needsForm : ∀ x, affectsGravity x → specifies x) :
    ¬ affectsGravity objectChosen := fun h => firstExclusion objectChosen objectIsMatter (needsForm objectChosen h)

/-- I-II.73.3, ad 1. Aquinas answers by reference to the act of will. The object is what the outward act concerns while also entering its formal specification through intention. -/
theorem one_object_can_be_the_matter_about_which_a_deed_is_done_and_the_intended_end_that_gives_it_its_form
    {A O G : Type}
    (act : A)
    (matterAbout intended : A → O)
    (grade : O → G)
    (gravity : A → G)
    (same : matterAbout act = intended act)
    (byEnd : ∀ a, gravity a = grade (intended a)) :
    gravity act = grade (matterAbout act) := (byEnd act).trans (congrArg grade same.symm)

/-- I-II.73.3, arg. 2. The objection assigns attractiveness to the changeable object and malice to aversion. It takes the latter to be independent of differences on the former side. -/
theorem measuring_the_badness_of_an_act_only_by_aversion_discounts_object_differences_if_they_are_assumed_irrelevant_to_aversion
    {A O V G : Type}
    (x y : A)
    (objectOf : A → O)
    (aversion : A → V)
    (assess : V → G)
    (objects : objectOf x ≠ objectOf y)
    (presumedIndependence : aversion x = aversion y) :
    objectOf x ≠ objectOf y ∧ assess (aversion x) = assess (aversion y) := ⟨objects,congrArg assess presumedIndependence⟩

/-- I-II.73.3, ad 2. According to the reply, aversion follows from an undue conversion to a changeable good. It therefore need not be invariant across choices. -/
theorem disordered_conversion_can_vary_the_aversion_that_is_measured_even_if_the_object_is_appetible_as_a_good
    {A : Type}
    (x y : A)
    (choiceDisorder aversion : A → Nat)
    (appetible : A → Prop)
    (goodSought : appetible x ∧ appetible y)
    (unequal : choiceDisorder x < choiceDisorder y)
    (consequence : ∀ a b, choiceDisorder a < choiceDisorder b → aversion a < aversion b) :
    (appetible x ∧ appetible y) ∧ aversion x ≠ aversion y := ⟨goodSought,Nat.ne_of_lt (consequence x y unequal)⟩

/-- I-II.73.3, arg. 3. The objection appeals to Physics VII and to the different genera distinguished by objects. Its conclusion requires the lack of any common order. -/
theorem mutually_incomparable_genera_would_preclude_ranking_two_faults_if_their_immediate_genera_exhausted_all_possible_measures
    {A G : Type}
    (x y : A)
    (genus : A → G)
    (comparable : A → A → Prop)
    (genera : genus x ≠ genus y)
    (restriction : ∀ a b, comparable a b → genus a = genus b) :
    ¬ comparable x y := fun h => genera (restriction x y h)

/-- I-II.73.3, ad 3. The reply locates human actions in a shared order by their ultimate end. A measure taken within that order can compare otherwise diverse kinds. -/
theorem different_immediate_ends_can_be_compared_under_the_one_ultimate_end_to_which_each_is_ordered
    {A G : Type}
    (x y : A)
    (last : G)
    (proximate : A → G)
    (ordered : G → G → Prop)
    (comparable : G → G → Prop)
    (difference : proximate x ≠ proximate y)
    (orderToEnd : ∀ a, ordered (proximate a) last)
    (commonMeasure : ∀ g h, ordered g last → ordered h last → comparable g h) :
    proximate x ≠ proximate y ∧ comparable (proximate x) (proximate y) := ⟨difference,commonMeasure _ _ (orderToEnd x) (orderToEnd y)⟩

/-- I-II.73.3, s. c.. The counterauthority combines specific grading with specification by the object. The proof witnesses an unequal pair when the grades are measured at the level of objects. -/
theorem the_specific_difference_between_an_offense_against_life_and_theft_demonstrates_an_object_based_difference_in_gravity
    {A O : Type}
    (injury theft : A)
    (objectOf : A → O)
    (gravity : O → Nat)
    (priority : gravity (objectOf theft) < gravity (objectOf injury)) :
    objectOf theft ≠ objectOf injury ∧ ¬ (∀ x y, gravity (objectOf x) = gravity (objectOf y)) := ⟨fun e => Nat.ne_of_lt priority (congrArg gravity e),fun all => Nat.ne_of_lt priority (all theft injury)⟩

/-- I-II.73.3, co.. Aquinas orders possessions to the person and the person to God. The specific grading follows the priority of the proper object under that order. -/
theorem goods_of_possession_life_and_worship_give_an_ordered_three_term_comparison_of_faults_when_the_object_alone_is_considered
    {A G : Type}
    (theft injury unbelief : A)
    (harms : A → G)
    (higher : G → G → Prop)
    (graver : A → A → Prop)
    (personPrior : higher (harms injury) (harms theft))
    (worshipPrior : higher (harms unbelief) (harms injury))
    (objective : ∀ x y, higher (harms x) (harms y) → graver x y)
    (transitive : ∀ x y z, graver x y → graver y z → graver x z) :
    graver injury theft ∧ graver unbelief injury ∧ graver unbelief theft := by
  have first := Aquinas.MoralSinGravity.the_goods_harmed_supply_a_primary_comparison harms higher graver injury theft personPrior objective
  have second := objective unbelief injury worshipPrior
  exact ⟨first,second,transitive _ _ _ second first⟩

/-- I-II.73.4, arg. 1. The objector joins a Vulgate clause in Proverbs 15 with Matthew 5. A stronger virtue can restrain a lesser fault, so the least violation prevented cannot alone determine the virtue’s rank. -/
theorem abundant_justice_restrains_anger_as_well_as_the_graver_external_act_against_which_a_lesser_measure_of_justice_guards
    {V A : Type}
    (abundant lesser : V)
    (anger graveAct : A)
    (restrains : V → A → Prop)
    (higher : V → V → Prop)
    (worse : A → A → Prop)
    (justice : higher abundant lesser)
    (commandments : restrains abundant anger ∧ restrains lesser graveAct)
    (gravity : worse graveAct anger)
    (asymmetry : ∀ x y, worse x y → ¬ worse y x) :
    ¬ (∀ v w x y, higher v w → restrains v x → restrains w y → worse x y) := fun all => asymmetry _ _ gravity (all abundant lesser anger graveAct justice commandments.1 commandments.2)

/-- I-II.73.4, ad 1. The lesser fault belongs to justice’s preventive reach. The same conclusion about every fault prevented does not follow for its direct object. -/
theorem what_abundant_justice_prevents_can_include_a_lesser_fault_leading_to_its_principal_contrary
    {V A : Type}
    (justice : V)
    (anger graveAct : A)
    (checks : V → A → Prop)
    (leadsTo : A → A → Prop)
    (forestalls : V → Prop)
    (abundant : forestalls justice)
    (tendency : leadsTo anger graveAct)
    (rule : ∀ w x y, forestalls w → leadsTo x y → checks w x)
    (difference : anger ≠ graveAct) :
    checks justice anger ∧ anger ≠ graveAct := ⟨Aquinas.MoralSinGravity.a_greater_virtue_can_exclude_a_lesser_fault checks leadsTo forestalls justice anger graveAct abundant tendency rule,difference⟩

/-- I-II.73.4, arg. 2. The objection combines the difficulty of the greater virtue with an excuse for failing in greater difficulty. -/
theorem a_premise_about_lesser_blame_for_failing_a_harder_good_grades_the_failure_under_that_description
    {A : Type}
    (hard easy : A)
    (difficulty blameForFailure : A → Nat)
    (harder : difficulty easy < difficulty hard)
    (excuse : ∀ a b, difficulty a < difficulty b → blameForFailure b < blameForFailure a) :
    blameForFailure hard < blameForFailure easy := excuse easy hard harder

/-- I-II.73.4, ad 2. Aquinas distinguishes inability to master a difficulty from a will overcoming difficulty for the sake of evil. In the latter the obstacle manifests the agent’s strong inclination. -/
theorem failure_to_do_a_difficult_good_and_deliberate_pursuit_of_a_difficult_evil_show_different_dispositions
    {A : Type}
    (omitted sought : A)
    (difficultyOvercomesAgent agentOvercomesDifficulty deliberate : A → Prop)
    (contrast : difficultyOvercomesAgent omitted ∧ agentOvercomesDifficulty sought)
    (willing : ∀ a, agentOvercomesDifficulty a → deliberate a)
    (opposed : ∀ a, difficultyOvercomesAgent a → ¬ agentOvercomesDifficulty a) :
    (difficultyOvercomesAgent omitted ∧ deliberate sought) ∧ omitted ≠ sought := ⟨⟨contrast.1,willing sought contrast.2⟩,fun e => opposed omitted contrast.1 (e ▸ contrast.2)⟩

/-- I-II.73.4, arg. 3. The objection measures charity against faith and hope and compares generic hatred with their opposites. A counterexample to the proposed rank requires the correctly opposed instances. -/
theorem comparing_every_hatred_with_unbelief_would_require_every_hatred_to_be_the_direct_contrary_of_charity
    {V A : Type}
    (charity faith : V)
    (ordinaryHatred unbelief : A)
    (worth : V → Nat)
    (blame : A → Nat)
    (opposed : V → A → Prop)
    (superior : worth faith < worth charity)
    (proposedOpposites : opposed faith unbelief ∧ opposed charity ordinaryHatred)
    (smaller : blame ordinaryHatred < blame unbelief) :
    ¬ (∀ v w x y, worth v < worth w → opposed v x → opposed w y → blame x < blame y) := fun all => Nat.lt_asymm smaller (all faith charity unbelief ordinaryHatred superior proposedOpposites.1 proposedOpposites.2)

/-- I-II.73.4, ad 3. Charity concerns love of God. Aquinas restricts the direct contrary in the argument to hatred having that same object. -/
theorem hatred_directed_to_something_other_than_god_is_not_directly_opposed_to_charity_simply_by_being_hatred
    {A O : Type}
    (ordinary hatredOfGod : A)
    (god : O)
    (objectOf : A → O)
    (direct : A → Prop)
    (objects : objectOf ordinary ≠ god ∧ objectOf hatredOfGod = god)
    (sameObject : ∀ a, direct a → objectOf a = god)
    (specifying : direct hatredOfGod) :
    (direct hatredOfGod ∧ ¬ direct ordinary) ∧ hatredOfGod ≠ ordinary := ⟨⟨specifying,fun h => objects.1 (sameObject ordinary h)⟩,fun e => objects.1 ((congrArg objectOf e).symm.trans objects.2)⟩

/-- I-II.73.4, s. c.. The counterauthority cites Ethics VIII on the worst as opposite the best. The direct opposition at issue is within one ordered family. -/
theorem the_aristotelian_extremes_principle_places_the_direct_contrary_of_the_higher_good_at_the_lower_moral_extreme
    {V A : Type}
    (foremost : V)
    (contrary : V → A)
    (best : V → Prop)
    (worst : A → Prop)
    (excellence : best foremost)
    (opposedExtremes : ∀ v, best v → worst (contrary v)) :
    ∃ a, a = contrary foremost ∧ worst a := ⟨contrary foremost,rfl,opposedExtremes foremost excellence⟩

/-- I-II.73.4, co.. Both virtue and direct contrary are specified by their common object. The indirect reach of prevention can extend to faults with another object. -/
theorem a_common_measure_of_objects_preserves_the_rank_of_direct_opposites_even_when_the_greater_virtue_also_prevents_a_lesser_act
    {V A G : Type}
    (greater lesser : V)
    (grave light : A)
    (virtueObject : V → G)
    (faultObject : A → G)
    (worth : G → Nat)
    (prevents : V → A → Prop)
    (objects : virtueObject greater = faultObject grave ∧ virtueObject lesser = faultObject light)
    (rank : worth (virtueObject lesser) < worth (virtueObject greater))
    (alsoPrevents : prevents greater light) :
    (worth (faultObject light) < worth (faultObject grave) ∧ prevents greater light) ∧ faultObject light ≠ faultObject grave := by
  have order : worth (faultObject light) < worth (faultObject grave) := by simpa only [← objects.1,← objects.2] using rank
  exact ⟨⟨order,alsoPrevents⟩,fun eq => Nat.ne_of_lt order (congrArg worth eq)⟩

end Aquinas.GoodsOrderedToEndsAndVirtuesOpposedToFaults
