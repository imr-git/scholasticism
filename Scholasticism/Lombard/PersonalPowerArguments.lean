import Scholasticism.Lombard.VoluntaryGenerationArguments
namespace Lombard

/-- I.7.1 §2. Augustine’s regress applies the same test at each prospective end of the line. -/
theorem the_test_of_omnipotence_would_exclude_every_terminal_descendant {Person : Type}
    (omnipotent terminal : Person → Prop)
    (begets later : Person → Person → Prop)
    (maximinus : ∀ p, omnipotent p → (∃ q, begets p q))
    (descends : ∀ p q, begets p q → later q p)
    (last : ∀ p, terminal p → (∀ q, ¬ later q p)) :
    ∀ p, omnipotent p → ¬ terminal p := by
  intro p power ends
  obtain ⟨q, born⟩ := maximinus p power
  exact last p ends q (descends p q born)

/-- I.7.2 §1, At inquiunt illi. Personal positions in the willed generation remain different. -/
theorem the_same_generation_can_be_willed_by_both_persons {Person Event : Type}
    (father son : Person)
    (birth : Event)
    (wills : Person → Event → Prop)
    (begetter begotten : Event → Person)
    (oneWill : wills father birth ∧ wills son birth)
    (originator : begetter birth = father)
    (recipient : begotten birth = son)
    (distinct : father ≠ son) :
    (∃ e, wills father e ∧ wills son e) ∧ begetter birth ≠ begotten birth := by
  refine ⟨⟨birth, oneWill⟩, ?_⟩
  intro eq
  exact distinct (originator.symm.trans (eq.trans recipient))

/-- The nth prospective generation in Augustine's argument against Maximinus.
The successor function chooses the offspring demanded by the opponent's test. -/
def prospectiveGeneration {Person : Type} (next : Person → Person) (root : Person) : Nat → Person
  | 0 => root
  | n + 1 => next (prospectiveGeneration next root n)

/-- I.7 c.1 §2. Iterating the proposed generation test leaves every stage
nonterminal and produces proper descent beyond every finite stage. SCTA pll1d7c1-d1e3500. -/
theorem maximinuss_test_forces_a_strictly_later_descendant_at_every_finite_distance {Person : Type} (root : Person) (next : Person → Person)
    (omnipotent terminal : Person → Prop) (begets later : Person → Person → Prop)
    (first : omnipotent root)
    (demand : ∀ p, omnipotent p → begets p (next p) ∧ omnipotent (next p))
    (descends : ∀ p q, begets p q → later q p)
    (ancestry : ∀ a b c, later a b → later b c → later a c)
    (ends : ∀ p, terminal p → ∀ q, ¬ later q p) :
    (∀ n, omnipotent (prospectiveGeneration next root n) ∧
      ¬ terminal (prospectiveGeneration next root n)) ∧
    (∀ m k, later (prospectiveGeneration next root (m + k + 1))
      (prospectiveGeneration next root m)) := by
  have power : ∀ n, omnipotent (prospectiveGeneration next root n) := by
    intro n
    induction n with
    | zero => exact first
    | succ n previous => exact (demand _ previous).2
  have neverLast := the_test_of_omnipotence_would_exclude_every_terminal_descendant
    omnipotent terminal begets later (fun p h => ⟨next p, (demand p h).1⟩) descends ends
  refine ⟨fun n => ⟨power n, neverLast _ (power n)⟩, ?_⟩
  intro m k
  induction k with
  | zero => exact descends _ _ (demand _ (power m)).1
  | succ k previous => exact ancestry _ _ _ (descends _ _ (demand _ (power (m + k + 1))).1) previous

/-- I.7 c.1 §§2–3. A literal power to generate an offspring is the apparent reading of Augustine. The objectors close the Holy Spirit case by appealing to immutability. SCTA pll1d7c1-d1e3500, pll1d7c1-d1e3537, pll1d7c1-d1e3540. -/
theorem the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son {Person : Type}
    (father son spirit : Person)
    (mightBeget : Person → Person → Prop)
    (couldBeSon isSon mutable : Person → Prop)
    (fitting : Prop)
    (scope : ∀ p, mightBeget son p → p = father ∨ p = son ∨ p = spirit)
    (unbegottenFather : ∀ p, ¬ mightBeget p father)
    (noSelf : ∀ p, ¬ mightBeget p p)
    (generation : ∀ p q, mightBeget p q → couldBeSon q)
    (distinctOrigin : ¬ isSon spirit)
    (changeOfOrigin : ∀ q, ¬ isSon q → couldBeSon q → mutable q)
    (immutable : ¬ mutable spirit) :
    (¬ ∃ p, mightBeget son p) ∧ ¬ ((∃ p, mightBeget son p) ∧ ¬ fitting) := by
  have notBorn : ∀ p, ¬ mightBeget p spirit := by
    intro p birth
    exact immutable (changeOfOrigin spirit distinctOrigin (generation p spirit birth))
  have exclusion := son_has_no_possible_offspring_in_the_trinity father son spirit mightBeget scope unbegottenFather noSelf notBorn
  exact ⟨exclusion, fun apparent => exclusion apparent.1⟩

/-- I.7 c.1 §5. Lombard tentatively reads the denial of weakness through common natural power and incommunicable personal properties. SCTA pll1d7c1-d1e3555. -/
theorem the_same_natural_power_can_ground_distinct_personal_roles_without_an_exchange_of_fatherhood_and_sonship {Person Nature Power : Type}
    (father son : Person)
    (nature : Person → Nature)
    (power : Nature → Power)
    (begets : Person → Person → Prop)
    (canBeFather canBeSon : Person → Prop)
    (birth : begets father son)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (noSelf : ∀ p, ¬ begets p p)
    (paternity : ∀ p, canBeFather p ↔ p = father)
    (filiation : ∀ p, canBeSon p ↔ p = son) :
    power (nature father) = power (nature son) ∧ (canBeFather father ∧ ¬ canBeFather son) ∧ (canBeSon son ∧ ¬ canBeSon father) ∧ ¬ (∀ x y, power (nature x) = power (nature y) → canBeFather x → canBeFather y) := by
  obtain ⟨equalPower, distinct⟩ := same_power_with_distinct_personal_roles father son nature power begets birth naturalBirth noSelf
  have paternal := (paternity father).2 rfl
  have filial := (filiation son).2 rfl
  have noPaternity : ¬ canBeFather son := fun h => distinct ((paternity son).1 h).symm
  have noFiliation : ¬ canBeSon father := fun h => distinct ((filiation father).1 h)
  exact ⟨equalPower, ⟨paternal, noPaternity⟩, ⟨filial, noFiliation⟩, fun transfer => noPaternity (transfer father son equalPower paternal)⟩

/-- I.7. The Master asks how to take the two negatives and expressly acknowledges his uncertainty. His tentative reading follows in §5. Aquinas distinguishes simple negation from a privation of a power due to the subject, and Jan Hus explicitly states what happens to the outer negation in each case. Read also pll1d7c1-d1e3555. SCTA pll1d7c1-d1e3552. -/
theorem denying_a_privation_of_power_and_denying_a_negation_of_possible_generation_have_different_truth_conditions {Person : Type}
    (father son spirit : Person)
    (mightBeget : Person → Person → Prop)
    (couldBeSon isSon mutable due deprived : Person → Prop)
    (fitting : Prop)
    (scope : ∀ p, mightBeget son p → p = father ∨ p = son ∨ p = spirit)
    (unbegottenFather : ∀ p, ¬ mightBeget p father)
    (noSelf : ∀ p, ¬ mightBeget p p)
    (generation : ∀ p q, mightBeget p q → couldBeSon q)
    (distinctOrigin : ¬ isSon spirit)
    (changeOfOrigin : ∀ q, ¬ isSon q → couldBeSon q → mutable q)
    (immutable : ¬ mutable spirit)
    (privative : ∀ p, deprived p ↔ (due p ∧ ¬ (∃ q, mightBeget p q)))
    (filial : ¬ due son) :
    (¬ deprived son ∧ ¬ (∃ q, mightBeget son q)) ∧ ¬ (¬ deprived son ↔ ¬ ¬ (∃ q, mightBeget son q)) ∧ ¬ (∀ p, (¬ (∃ q, mightBeget p q)) → deprived p) := by
  have exclusive := the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son father son spirit mightBeget couldBeSon isSon mutable fitting scope unbegottenFather noSelf generation distinctOrigin changeOfOrigin immutable
  have sound : ¬ deprived son := fun h => filial ((privative son).mp h).1
  exact ⟨⟨sound,exclusive.1⟩,fun eq => (eq.mp sound) exclusive.1,fun all => sound (all son exclusive.1)⟩

/-- I.7. Lombard removes the generation of the Son from the class of things subject to making power. At the close of Augustine II.12.3 the appeal to John 5:19 expressly distinguishes what both do from the Son whom the Father’s nature begot. The formal consequences test that domain restriction. SCTA pll1d7c1-d1e3482. -/
theorem the_sons_sharing_every_work_of_the_father_does_not_put_his_own_generation_among_the_things_made {Person : Type}
    (father son : Person)
    (makes begets : Person → Person → Prop)
    (works : ∀ x, makes father x → makes son x)
    (unmadeBySelf : ∀ p, ¬ makes p p)
    (birth : begets father son) :
    (begets father son ∧ ¬ makes father son) ∧ ¬ (∀ x, begets father x → makes father x) ∧ ¬ (∀ x, begets father x → makes son x) := by
  have unmade : ¬ makes father son := fun creation => unmadeBySelf son (works son creation)
  exact ⟨⟨birth,unmade⟩,fun convert => unmade (convert son birth),fun transfer => unmadeBySelf son (transfer son birth)⟩

/-- I.7. Both the power objection and the attribution of a divergent will turn on taking something first as a personal act and then as an object subject to divine agency. SCTA pll1d7c1-d1e3482. -/
theorem a_difference_with_respect_to_personal_generation_supplies_no_counterexample_among_the_common_objects_of_power_and_will {Person Description : Type}
    (father son : Person)
    (generation : Description)
    (subject : Description → Prop)
    (can wills : Person → Description → Prop)
    (personal : can father generation ∧ wills father generation)
    (filial : ¬ can son generation ∧ ¬ wills son generation)
    (common : ∀ x, subject x → (can father x ↔ can son x) ∧ (wills father x ↔ wills son x)) :
    (∃ x, can father x ∧ ¬ can son x ∧ wills father x ∧ ¬ wills son x) ∧ ¬ subject generation ∧ ¬ (∃ x, subject x ∧ ((can father x ∧ ¬ can son x) ∨ (wills father x ∧ ¬ wills son x))) := by
  refine ⟨⟨generation,personal.1,filial.1,personal.2,filial.2⟩,fun sub => filial.1 ((common generation sub).1.mp personal.1),?_⟩
  rintro ⟨x,sub,either⟩
  rcases either with ⟨yes,no⟩ | ⟨yes,no⟩
  · exact no ((common x sub).1.mp yes)
  · exact no ((common x sub).2.mp yes)

/-- I.7. The divine existence and the eternal generation exclude a time of existence, willing, or ability preceding the generation. The precedence ascribed to generation over the works has a different term of comparison. SCTA pll1d7c1-d1e3482. -/
theorem eternal_generation_excludes_an_earlier_stage_of_existing_willing_or_having_power_before_the_son_is_begotten {Time : Type}
    (existsFather generates wills hasPower : Time → Prop)
    (workBegan : Time → Prop)
    (eternal : ∀ t, existsFather t ∧ generates t)
    (living : ∀ t, (wills t ∨ hasPower t) → existsFather t)
    (beforeWorks : ∃ t, ¬ workBegan t) :
    (¬ (∃ t, existsFather t ∧ ¬ generates t) ∧ ¬ (∃ t, (wills t ∨ hasPower t) ∧ ¬ generates t)) ∧ (∃ t, existsFather t ∧ generates t ∧ ¬ workBegan t) := by
  have together : ∀ t, existsFather t → generates t := fun t _ => (eternal t).2
  obtain ⟨t,early⟩ := beforeWorks
  exact ⟨⟨(fun ⟨s,present,absent⟩ => absent (together s present)),fun ⟨s,act,absent⟩ => absent (together s (living s act))⟩,⟨t,(eternal t).1,(eternal t).2,early⟩⟩

/-- I.7. Lombard points forward to I.28 c.5. Being the Father answers the relative question and supplies no difference in the essential answer about the two. SCTA pll1d7c1-d1e3485. -/
theorem the_two_personal_descriptions_differ_although_they_answer_the_same_question_about_what_the_persons_are {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begets : Person → Person → Prop)
    (isFather : Person → Prop)
    (birth : begets father son)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (noSelf : ∀ p, ¬ begets p p)
    (designation : ∀ p, isFather p ↔ p = father) :
    (isFather father ∧ ¬ isFather son ∧ nature father = nature son) ∧ ¬ (∃ propertyOfNature : Nature → Prop, ∀ p, isFather p ↔ propertyOfNature (nature p)) := by
  obtain ⟨ground,distinct⟩ := same_power_with_distinct_personal_roles father son nature id begets birth naturalBirth noSelf
  have shared : nature father = nature son := ground
  have yes := (designation father).2 rfl
  have no : ¬ isFather son := fun title => distinct ((designation son).1 title).symm
  refine ⟨⟨yes,no,shared⟩,?_⟩
  rintro ⟨feature,rule⟩
  exact no ((rule son).2 (shared ▸ (rule father).1 yes))

/-- I.7. The fourth candidate is excluded by the requirement that a divine offspring be eternal and the absence of another eternal person. The three named objections then use distinct further grounds. SCTA pll1d7c1-d1e3540. -/
theorem the_requirement_of_eternal_existence_excludes_a_fourth_candidate_before_the_three_personal_objections_are_applied {Person : Type}
    (father son spirit : Person)
    (mightBeget : Person → Person → Prop)
    (eternal couldBeSon isSon mutable : Person → Prop)
    (fitting : Prop)
    (divineBirth : ∀ p q, mightBeget p q → eternal q)
    (noFourth : ∀ p, eternal p → p = father ∨ p = son ∨ p = spirit)
    (unborn : ∀ p, ¬ mightBeget p father)
    (noSelf : ∀ p, ¬ mightBeget p p)
    (generation : ∀ p q, mightBeget p q → couldBeSon q)
    (origin : ¬ isSon spirit)
    (change : ∀ p, ¬ isSon p → couldBeSon p → mutable p)
    (stable : ¬ mutable spirit) :
    (∀ q, q ≠ father → q ≠ son → q ≠ spirit → ¬ mightBeget son q) ∧ ¬ (∃ q, mightBeget son q) ∧ ¬ ((∃ q, mightBeget son q) ∧ ¬ fitting) := by
  have inside := fun q (birth : mightBeget son q) => noFourth q (divineBirth son q birth)
  have excluded := the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son father son spirit mightBeget couldBeSon isSon mutable fitting inside unborn noSelf generation origin change stable
  refine ⟨?_,excluded⟩
  intro q outsideF outsideS outsideH birth
  rcases inside q birth with eq | eq | eq
  · exact outsideF eq
  · exact outsideS eq
  · exact outsideH eq

/-- I.7. The Father is powerful by nature alone because his power is the essence. A relative difference in generation thus supplies no additional underlying power in either person. SCTA pll1d7c2-d1e3479. -/
theorem when_power_is_the_divine_essence_every_intrinsic_power_of_either_person_is_possessed_by_the_other {Person Ground : Type}
    (father son : Person)
    (essence : Person → Ground)
    (hasPower : Person → Ground → Prop)
    (canGenerate canBeBorn : Person → Prop)
    (simplicity : ∀ p x, hasPower p x ↔ x = essence p)
    (oneNature : essence father = essence son)
    (active : canGenerate father ∧ ¬ canGenerate son)
    (filialRole : canBeBorn son ∧ ¬ canBeBorn father) :
    (∀ x, hasPower father x ↔ hasPower son x) ∧ (¬ (∃ x, hasPower father x ∧ ¬ hasPower son x) ∧ ¬ (∃ x, hasPower son x ∧ ¬ hasPower father x)) ∧ ((canGenerate father ∧ ¬ canGenerate son) ∧ (canBeBorn son ∧ ¬ canBeBorn father)) := by
  have common : ∀ x, hasPower father x ↔ hasPower son x := by
    intro x
    rw [simplicity father x,simplicity son x,oneNature]
  exact ⟨common,⟨(fun ⟨x,inF,notS⟩ => notS ((common x).1 inF)),fun ⟨x,inS,notF⟩ => notF ((common x).2 inS)⟩,active,filialRole⟩

/-- I.7. Lombard distinguishes which personal origin each wills for himself and for the other; their willing of exactly the same generation supplies both descriptions. SCTA pll1d7c2-d1e3500. -/
theorem the_two_persons_will_both_sides_of_the_generation_although_the_self_description_of_each_is_different {Person Event : Type}
    (father son : Person)
    (birth : Event)
    (wills : Person → Event → Prop)
    (begetter begotten : Event → Person)
    (willsAsFather willsAsSon : Person → Person → Prop)
    (oneWill : wills father birth ∧ wills son birth)
    (active : begetter birth = father)
    (filialRole : begotten birth = son)
    (distinct : father ≠ son)
    (paternal : ∀ p q, willsAsFather p q ↔ wills p birth ∧ begetter birth = q)
    (filial : ∀ p q, willsAsSon p q ↔ wills p birth ∧ begotten birth = q) :
    (∃ e, wills father e ∧ wills son e) ∧ (willsAsFather father father ∧ willsAsSon father son ∧ ¬ willsAsSon father father) ∧ (willsAsSon son son ∧ willsAsFather son father ∧ ¬ willsAsFather son son) := by
  have event := the_same_generation_can_be_willed_by_both_persons father son birth wills begetter begotten oneWill active filialRole distinct
  have notFilial : ¬ willsAsSon father father := fun h => distinct (((filial father father).mp h).2.symm.trans filialRole)
  have notPaternal : ¬ willsAsFather son son := fun h => distinct (active.symm.trans ((paternal son son).mp h).2)
  exact ⟨event.1,⟨(paternal father father).2 ⟨oneWill.1,active⟩,(filial father son).2 ⟨oneWill.1,filialRole⟩,notFilial⟩,(filial son son).2 ⟨oneWill.2,filialRole⟩,(paternal son father).2 ⟨oneWill.2,active⟩,notPaternal⟩

/-- I.7. Augustine II.12.3 invokes John 5:19 before distinguishing the Father’s natural generation from a work of making. The Master transmits the conclusion in abridgment. SCTA pll1d7c1-d1e3500. -/
theorem sharing_all_the_fathers_creative_works_transmits_the_test_for_omnipotence_without_making_the_son_his_own_creator {Person : Type}
    (father son : Person)
    (makes canMake begets : Person → Person → Prop)
    (eligibleWork : Person → Prop)
    (omnipotent : Person → Prop)
    (worksInCommon : ∀ x, makes father x → makes son x)
    (self : ∀ p, ¬ makes p p)
    (birth : begets father son)
    (commonAbility : ∀ x, canMake father x → canMake son x)
    (cannotMakeSelf : ∀ p, ¬ canMake p p)
    (complete : ∀ x, eligibleWork x → canMake father x)
    (test : ∀ p, (∀ x, eligibleWork x → canMake p x) → omnipotent p) :
    (omnipotent father ∧ omnipotent son) ∧ (begets father son ∧ ¬ makes father son) ∧ ¬ eligibleWork son := by
  have unmade := the_sons_sharing_every_work_of_the_father_does_not_put_his_own_generation_among_the_things_made father son makes begets worksInCommon self birth
  have shares := fun x (w : eligibleWork x) => commonAbility x (complete x w)
  exact ⟨⟨test father complete,test son shares⟩,unmade.1,fun w => cannotMakeSelf son (shares son w)⟩

end Lombard
