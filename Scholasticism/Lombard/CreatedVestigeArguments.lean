import Scholasticism.Lombard.TrinitarianWitnessArguments
namespace Lombard

/-- I.3.1 §2. The universal over creatures is stronger than the comparison with human art. -/
theorem the_work_beyond_every_created_power_has_an_uncreated_maker {Being : Type}
    (work : Being)
    (created : Being → Prop)
    (makes : Being → Being → Prop)
    (produced : ∃ p, makes p work)
    (limit : ∀ p, created p → ¬ makes p work) :
    ∃ p, makes p work ∧ ¬ created p := by
  obtain ⟨p, hp⟩ := produced
  exact ⟨p, hp, fun hc => limit p hc hp⟩

/-- I.3.1 §3. Apply the grounding premise before excluding identity. -/
theorem a_mutable_being_differs_from_its_immutable_ground {Being : Type}
    (work : Being)
    (mutable immutable : Being → Prop)
    (grounds : Being → Being → Prop)
    (change : mutable work)
    (origin : ∀ b, mutable b → (∃ a, immutable a ∧ grounds a b))
    (opposed : ∀ a, immutable a → ¬ mutable a) :
    ∃ a, grounds a work ∧ immutable a ∧ a ≠ work := by
  obtain ⟨a, stable, cause⟩ := origin work change
  refine ⟨a, cause, stable, ?_⟩
  intro eq
  exact opposed work (eq ▸ stable) change

/-- I.3.1 §4. The strict hierarchy has two links. -/
theorem maker_of_body_and_spirit_exceeds_both {Being : Type}
    (maker spirit body : Being)
    (better : Being → Being → Prop)
    (spiritual : better spirit body)
    (productive : better maker spirit)
    (transitive : ∀ a b c, better a b → better b c → better a c) :
    better maker spirit ∧ better maker body := by
  exact ⟨productive, transitive maker spirit body productive spiritual⟩

/-- I.3.1 §5. Participation in the exemplar and mutability separate the recipient from its source. -/
theorem changing_formed_thing_differs_from_its_first_exemplar {Being : Type}
    (item : Being)
    (receivesForm varies immutable : Being → Prop)
    (exemplarOf : Being → Being → Prop)
    (beauty : receivesForm item)
    (degrees : varies item)
    (exemplar : ∀ x, receivesForm x → (∃ e, exemplarOf e x ∧ immutable e))
    (fixity : ∀ e, immutable e → ¬ varies e) :
    ∃ e, exemplarOf e item ∧ e ≠ item := by
  obtain ⟨e, form, stable⟩ := exemplar item beauty
  refine ⟨e, form, ?_⟩
  intro heq
  exact fixity item (heq ▸ stable) degrees

/-- I.3.1 §9. Sufficiency requires one of two modes of revelation. -/
theorem recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge {Person : Type}
    (observer : Person)
    (seesVestige instructed inspired sufficient : Person → Prop)
    (works : seesVestige observer)
    (untaught : ¬ instructed observer)
    (unaided : ¬ inspired observer)
    (revelation : ∀ p, sufficient p → instructed p ∨ inspired p) :
    ∃ p, seesVestige p ∧ ¬ sufficient p := by
  refine ⟨observer, works, ?_⟩
  intro h
  rcases revelation observer h with teaching | inspiration
  · exact untaught teaching
  · exact unaided inspiration

/-- I.3.2 §1. The image depends on capacity for God, which can persist after actual participation ceases. -/
theorem capacity_preserves_the_image_after_lost_participation {Mind : Type}
    (fallen : Mind)
    (capable participates image : Mind → Prop)
    (retained : capable fallen)
    (loss : ¬ participates fallen)
    (criterion : ∀ m, capable m → image m) :
    ∃ m, image m ∧ ¬ participates m := by
  exact ⟨fallen, criterion fallen retained, loss⟩

/-- I.3.2 §§3, 5–6. Distinguish different faculties from different possessors. -/
theorem distinct_faculties_can_belong_to_one_mind {Faculty Mind : Type}
    (memory understanding : Faculty)
    (self : Mind)
    (bearer : Faculty → Mind)
    (different : memory ≠ understanding)
    (one : bearer memory = self)
    (two : bearer understanding = self) :
    ∃ f g, f ≠ g ∧ bearer f = bearer g := by
  exact ⟨memory, understanding, different, one.trans two.symm⟩

/-- I.3.2 c.2 after §4, Ecce illius. The mind remembers its own present reality. -/
theorem self_memory_requires_memory_to_reach_the_present {Object : Type}
    (self : Object)
    (remembered present past : Object → Prop)
    (remembers : remembered self)
    (current : present self)
    (notPast : ¬ past self) :
    (∃ x, remembered x ∧ present x) ∧ ¬ (∀ x, remembered x → past x) := by
  exact ⟨⟨self, remembers, current⟩, fun rule => notPast (rule self remembers)⟩

/-- I.3.2 §8. The power is borne inseparably, unlike the example of color. -/
theorem separable_color_cannot_be_a_natural_power_in_the_stated_sense {Feature State : Type}
    (color : Feature)
    (uncolored : State)
    (mindExists : State → Prop)
    (present : Feature → State → Prop)
    (inseparablePower : Feature → Prop)
    (subject : mindExists uncolored)
    (absence : ¬ present color uncolored)
    (natural : ∀ f t, inseparablePower f → mindExists t → present f t) :
    ¬ inseparablePower color := by
  intro power
  exact absence (natural color uncolored power subject)

/-- I.3.3 §1. A person-to-person assignment cannot send one bearer to two distinct persons. -/
theorem one_human_bearer_cannot_represent_each_divine_person_by_identity {Mind Person : Type}
    (self : Mind)
    (father son : Person)
    (assigned : Mind → Person)
    (distinct : father ≠ son) :
    ¬ (assigned self = father ∧ assigned self = son) := by
  intro both
  exact distinct (both.1.symm.trans both.2)

/-- I.3.2 §7 and I.3.3 §§3, 5. Self-love has known content. -/
theorem self_love_requires_the_self_knowledge_it_embraces {Mind : Type}
    (self : Mind)
    (lovesItself knowsItself generatesKnowledge : Mind → Prop)
    (love : lovesItself self)
    (known : ∀ m, lovesItself m → knowsItself m)
    (origin : ∀ m, knowsItself m → generatesKnowledge m) :
    knowsItself self ∧ generatesKnowledge self := by
  have knowledge := known self love
  exact ⟨knowledge, origin self knowledge⟩

/-- I.3.3 §6. The equality requires the qualification of adequate knowledge and matching love. -/
theorem adequate_self_knowledge_and_love_share_the_minds_measure
    (mindMeasure knowledgeMeasure loveMeasure : Nat)
    (adequacy : knowledgeMeasure = mindMeasure)
    (correspondence : loveMeasure = knowledgeMeasure) :
    loveMeasure = mindMeasure ∧ knowledgeMeasure = loveMeasure := by
  exact ⟨correspondence.trans adequacy, correspondence.symm⟩

/-- I.3.4, Hic de summae Trinitatis unitate. The two proposed collapses fail under different articles of the confession. -/
theorem one_person_or_divided_natures_contradicts_the_confession
    (onePerson threePersons diverseNatures oneGod : Prop)
    (faith : threePersons ∧ oneGod)
    (singularity : onePerson → ¬ threePersons)
    (division : diverseNatures → ¬ oneGod) :
    ¬ onePerson ∧ ¬ diverseNatures := by
  exact ⟨fun h => singularity h faith.1, fun h => division h faith.2⟩

/-- I.3.3 §8. Make explicit what a second nonredundant principle would contribute. -/
theorem a_complete_first_principle_cannot_require_a_supplementary_perfection {Principle Perfection : Type}
    (first second : Principle)
    (has : Principle → Perfection → Prop)
    (needed : Principle → Principle → Prop)
    (full : ∀ k, has first k)
    (contribution : ∀ a b, needed a b → (∃ k, has b k ∧ ¬ has a k)) :
    ¬ needed first second := by
  intro rival
  obtain ⟨k, _, missing⟩ := contribution first second rival
  exact missing (full k)

/-- I.3 c.1 §6, SCTA pll1d3c1-d1e3583. Romans uses the plural for the ways visible works disclose one simple divine essence. -/
theorem several_ways_of_discerning_the_creator_do_not_count_several_creators {Evidence Being : Type}
    (duration orderliness : Evidence)
    (maker : Being)
    (discloses : Evidence → Being)
    (different : duration ≠ orderliness)
    (eternity : discloses duration = maker)
    (wisdom : discloses orderliness = maker) :
    ∃ x y, x ≠ y ∧ discloses x = discloses y := by
  exact ⟨duration, orderliness, different, eternity.trans wisdom.symm⟩

/-- I.3 c.4, SCTA pll1d3c4-d1e3495. The Augustinian rule against self-generation applies to the previously confessed generation. -/
theorem generation_without_self_generation_distinguishes_father_and_son {Person : Type}
    (father son : Person)
    (begets : Person → Person → Prop)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p) :
    father ≠ son ∧ ¬ (∃ p, p = father ∧ p = son) := by
  have distinct : father ≠ son := by
    intro same
    exact noSelf son (same ▸ generation)
  exact ⟨distinct, fun ⟨_, hf, hs⟩ => distinct (hf.symm.trans hs)⟩

/-- I.3 c.1 §7. Augustine points to a thing’s unity, form, and order before assigning their exemplary comparisons. SCTA pll1d3c1-d1e3604. -/
theorem one_created_thing_can_supply_three_distinct_respects_of_a_vestige {Creature Aspect : Type}
    (creature : Creature)
    (unity form order : Aspect)
    (displays : Creature → Aspect → Prop)
    (one : displays creature unity)
    (formed : displays creature form)
    (ordered : displays creature order)
    (uf : unity ≠ form)
    (fo : form ≠ order)
    (uo : unity ≠ order) :
    ∃ c a b d, displays c a ∧ displays c b ∧ displays c d ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d := by
  exact ⟨creature, unity, form, order, one, formed, ordered, uf, fo, uo⟩

/-- I.3 c.1 §1. Lombard distinguishes the rational power of the observer from the evidence supplied through creation. SCTA pll1d3c1-d1e3476. -/
theorem the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work {Human Work Perfection : Type}
    (observer : Human)
    (effect : Work)
    (power : Perfection)
    (rational : Human → Prop)
    (accessible : Human → Work → Prop)
    (shows : Work → Perfection → Prop)
    (canDiscern : Human → Perfection → Prop)
    (capacity : rational observer)
    (evidence : accessible observer effect)
    (manifestation : shows effect power)
    (reading : ∀ p w x, rational p → accessible p w → shows w x → canDiscern p x) :
    canDiscern observer power ∧ (∃ w, accessible observer w ∧ shows w power) := by
  exact ⟨reading observer effect power capacity evidence manifestation, ⟨effect, evidence, manifestation⟩⟩

/-- I.3. Augustine remembers that he understands and wills what he understands and wills. SCTA pll1d3c2-d1e3545. -/
theorem self_knowledge_of_understanding_and_willing_gives_memory_of_both_kinds_of_act {Object Act : Type}
    (understands wills : Object → Prop)
    (understandingOf willingOf : Object → Act)
    (knowsAct remembersAct : Act → Prop)
    (awarenessOfUnderstanding : ∀ x, understands x → knowsAct (understandingOf x))
    (awarenessOfWilling : ∀ x, wills x → knowsAct (willingOf x))
    (retention : ∀ a, knowsAct a → remembersAct a) :
    (∀ x, understands x → remembersAct (understandingOf x)) ∧ (∀ x, wills x → remembersAct (willingOf x)) := by
  exact ⟨fun x h => retention _ (awarenessOfUnderstanding x h), fun x h => retention _ (awarenessOfWilling x h)⟩

/-- I.3. The argument is restricted to intelligibles and uses the ignorance condition. SCTA pll1d3c2-d1e3557. -/
theorem absence_of_understanding_on_the_stated_class_excludes_both_remembrance_and_willing {Object : Type}
    (intelligible understands ignorant remembers wills : Object → Prop)
    (ignorance : ∀ x, intelligible x → ¬ understands x → ignorant x)
    (limits : ∀ x, ignorant x → ¬ remembers x ∧ ¬ wills x) :
    ∀ x, intelligible x → (remembers x ∨ wills x) → understands x := by
  intro x domain act
  apply Classical.byContradiction
  intro failure
  have excluded := limits x (ignorance x domain failure)
  exact act.elim excluded.1 excluded.2

/-- I.3. Augustine gives use of understanding and memory as the ground of the will’s reach. SCTA pll1d3c2-d1e3569. -/
theorem the_wills_command_of_remembering_and_understanding_extends_to_the_use_of_both_faculties {Object Act : Type}
    (understands remembers : Object → Prop)
    (understandingOf rememberingOf : Object → Act)
    (uses underCommand : Act → Prop)
    (useOfIntellect : ∀ x, understands x → uses (understandingOf x))
    (useOfMemory : ∀ x, remembers x → uses (rememberingOf x))
    (command : ∀ a, uses a → underCommand a) :
    (∀ x, understands x → underCommand (understandingOf x)) ∧ (∀ x, remembers x → underCommand (rememberingOf x)) := by
  exact ⟨fun x h => command _ (useOfIntellect x h), fun x h => command _ (useOfMemory x h)⟩

/-- I.3. Augustine relates remembering, contemplating and loving the eternal immutable nature to the image discovered in one mind. SCTA pll1d3c2-d1e3688. -/
theorem the_powers_by_which_one_mind_remembers_contemplates_and_loves_can_reach_one_divine_object {Faculty Mind Good : Type}
    (memory intellect will : Faculty)
    (mind : Mind)
    (god : Good)
    (bearer : Faculty → Mind)
    (object : Faculty → Good)
    (powers : memory ≠ intellect)
    (oneSubject : bearer memory = mind ∧ bearer intellect = mind ∧ bearer will = mind)
    (sharedEnd : object memory = god ∧ object intellect = god ∧ object will = god) :
    (∃ f g, f ≠ g ∧ bearer f = bearer g) ∧ (object memory = object intellect ∧ object intellect = object will) ∧ ¬ (∀ f g, object f = object g → f = g) ∧ bearer will = mind := by
  have faculties := distinct_faculties_can_belong_to_one_mind memory intellect mind bearer powers oneSubject.1 oneSubject.2.1
  have common := sharedEnd.1.trans sharedEnd.2.1.symm
  exact ⟨faculties, ⟨common, sharedEnd.2.1.trans sharedEnd.2.2.symm⟩, fun identifies => powers (identifies memory intellect common), oneSubject.2.2⟩

/-- I.3. Augustine confesses one creator and three distinct related persons, while distinguishing the beginning of knowledge in faith from its completion face to face. The Master quotes the profession after comparing created vestiges and the image. The stages of inquiry are explicit in Augustine’s surrounding words. SCTA pll1d3c4-d1e3476. -/
theorem the_confession_with_which_augustine_begins_inquiry_exceeds_the_vestige_and_precedes_the_completion_of_understanding {Person : Type}
    (observer believer : Person)
    (seesVestige instructed inspired sufficient assents beginsKnowledge complete faceToFace : Person → Prop)
    (works : seesVestige observer)
    (untaught : ¬ instructed observer)
    (unaided : ¬ inspired observer)
    (revelation : ∀ p, sufficient p → instructed p ∨ inspired p)
    (faith : assents believer)
    (beginning : ∀ p, assents p → beginsKnowledge p)
    (completion : ∀ p, complete p → faceToFace p)
    (present : ¬ faceToFace believer) :
    (∃ p, seesVestige p ∧ ¬ sufficient p) ∧ (assents believer ∧ beginsKnowledge believer ∧ ¬ complete believer) ∧ ¬ (∀ p, assents p → complete p) := by
  have sign := recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge observer seesVestige instructed inspired sufficient works untaught unaided revelation
  have incomplete : ¬ complete believer := fun h => present (completion believer h)
  exact ⟨sign,⟨faith,beginning believer faith,incomplete⟩,fun all => incomplete (all believer faith)⟩

/-- I.3. The Augustinian exclusion of self-generation has two terms. For the third participant the Latin under Augustine’s name, actually Fulgentius I.6, distinguishes procession from generation and from being born. Its exclusive personal predicates supply separate tests of the three identifications. SCTA pll1d3c4-d1e3495. -/
theorem excluding_self_generation_distinguishes_two_persons_while_the_spirits_proper_procession_supplies_the_other_two_distinctions {Person : Type}
    (father son spirit : Person)
    (begets : Person → Person → Prop)
    (begetter born proceeding : Person → Prop)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (paternal : begetter father)
    (filial : born son)
    (pneumatic : proceeding spirit)
    (marks : ∀ p, proceeding p → ¬ begetter p ∧ ¬ born p) :
    (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧ ¬ (∃ p, p = father ∧ p = son) ∧ (¬ begetter spirit ∧ ¬ born spirit) := by
  have first := generation_without_self_generation_distinguishes_father_and_son father son begets generation noSelf
  have distinct := marks spirit pneumatic
  have paternalTest : father ≠ spirit := fun h => distinct.1 (h ▸ paternal)
  have filialTest : son ≠ spirit := fun h => distinct.2 (h ▸ filial)
  exact ⟨⟨first.1,paternalTest,filialTest⟩,first.2,distinct⟩

/-- I.3. Augustine, On the Trinity X.11.18, treats memory, understanding and will as three relatively and one life, mind and essence. Lombard expressly denies that distinct natural powers are numerically one in the strict sense, and sets the ground of unity in their substantial presence in the mind, I.3 c.2 §§6–8, SCTA pll1d3c2-d1e3630. SCTA pll1d3c2-d1e3524. -/
theorem three_relative_descriptions_of_one_mind_do_not_identify_the_powers_by_which_it_remembers_understands_and_wills {Faculty Mind Respect : Type}
    (memory intellect will : Faculty)
    (mind : Mind)
    (bearer : Faculty → Mind)
    (role : Faculty → Respect)
    (one : bearer memory = mind)
    (two : bearer intellect = mind)
    (three : bearer will = mind)
    (mi : role memory ≠ role intellect)
    (mw : role memory ≠ role will)
    (iw : role intellect ≠ role will) :
    (bearer memory = bearer intellect ∧ bearer intellect = bearer will) ∧ (memory ≠ intellect ∧ memory ≠ will ∧ intellect ≠ will) ∧ (∃ f g, f ≠ g ∧ bearer f = bearer g) ∧ ¬ (∃ assign : Mind → Respect, assign (bearer memory) = role memory ∧ assign (bearer intellect) = role intellect ∧ assign (bearer will) = role will) := by
  have apart : memory ≠ intellect := fun e => mi (congrArg role e)
  have contrast := distinct_faculties_can_belong_to_one_mind memory intellect mind bearer apart one two
  refine ⟨⟨one.trans two.symm, two.trans three.symm⟩, ⟨apart, fun e => mw (congrArg role e), fun e => iw (congrArg role e)⟩, contrast, ?_⟩
  rintro ⟨assign, m, u, _⟩
  exact mi (m.symm.trans ((congrArg assign (one.trans two.symm)).trans u))

/-- I.3. Lombard adds self-remembrance to Augustine’s inference about self-love and self-knowledge in IX.3.3, then abridges the unity and reciprocal reference of the Book IX triad from IX.5.8. The extra disjunct in the consequent principle requires its own premise. The conditional counterexample concerns possible assignments to terms, not a historical mind in the author’s psychology. SCTA pll1d3c2-d1e3633. -/
theorem adding_self_remembrance_to_the_argument_from_self_love_requires_a_separate_premise_about_knowledge {State : Type}
    (loves knows remembers : State → Prop)
    (love : ∀ s, loves s → knows s) :
    ((∀ s, (loves s ∨ remembers s) → knows s) ↔ (∀ s, remembers s → knows s)) ∧ (∀ s, ¬ knows s → ¬ loves s) ∧ (∀ s, remembers s → ¬ knows s → ¬ (∀ t, (loves t ∨ remembers t) → knows t)) := by
  constructor
  · constructor
    · intro both s memory
      exact both s (Or.inr memory)
    · intro additional s either
      exact either.elim (love s) (additional s)
  · exact ⟨fun s absent loving => absent (love s loving),fun s memory absent extension => absent (extension s (Or.inr memory))⟩

/-- I.3. Lombard’s example of a separable color and Augustine IX.4.5 make distinguishable arguments. Augustine points out that the same particular color does not inhere in two bodies whereas the mind can use the love with which it loves itself to love another, and likewise know other objects. The apparent crossing of subjects concerns an object of the power. SCTA pll1d3c2-d1e3666. -/
theorem the_capacity_to_know_or_love_another_extends_beyond_the_bearer_in_a_different_sense_from_a_colour_belonging_to_two_bodies {Being Quality : Type}
    (self other : Being)
    (color love knowledge : Quality)
    (inheres reaches : Quality → Being → Prop)
    (distinct : self ≠ other)
    (particular : inheres color self)
    (oneBearer : ∀ x y, inheres color x → inheres color y → x = y)
    (selfLoved : reaches love self)
    (anotherLoved : reaches love other)
    (selfKnown : reaches knowledge self)
    (anotherKnown : reaches knowledge other) :
    (inheres color self ∧ ¬ inheres color other) ∧ (reaches love self ∧ reaches love other ∧ reaches knowledge self ∧ reaches knowledge other) ∧ ¬ (∀ x y, reaches love x → reaches love y → x = y) ∧ ¬ (∀ x y, reaches knowledge x → reaches knowledge y → x = y) := by
  have excluded : ¬ inheres color other := fun h => distinct (oneBearer self other particular h)
  exact ⟨⟨particular,excluded⟩,⟨selfLoved,anotherLoved,selfKnown,anotherKnown⟩,fun h => distinct (h self other selfLoved anotherLoved),fun h => distinct (h self other selfKnown anotherKnown)⟩

/-- I.3. Quaracchi I p.32 §38, SCTA and Magister preserve both measures, willing and capacity. Vetera Novis drops the first. Augustine, On True Religion 55.113, first connects making and preservation with supreme goodness, then varies the measure of remaining in good among natures. SCTA pll1d3c1-d1e3623. -/
theorem the_goodness_from_which_things_are_made_and_preserved_can_give_distinct_measures_for_remaining_in_good {Creature : Type}
    (volitional other : Creature)
    (made preserved byWill byCapacity : Creature → Prop)
    (stays wills can : Creature → Nat)
    (supremelyGood : Prop)
    (work : made volitional ∧ preserved other)
    (source : ∀ x, made x ∨ preserved x → supremelyGood)
    (twoCases : byWill volitional ∧ byCapacity other)
    (willMeasure : ∀ x, byWill x → stays x = wills x)
    (capacityMeasure : ∀ x, byCapacity x → stays x = can x) :
    (supremelyGood ∧ stays volitional = wills volitional ∧ stays other = can other) ∧ ((wills volitional ≠ can volitional) → ¬ (∀ x, stays x = can x)) ∧ ((wills other ≠ can other) → ¬ (∀ x, stays x = wills x)) := by
  have good := source volitional (Or.inl work.1)
  have first := willMeasure volitional twoCases.1
  have second := capacityMeasure other twoCases.2
  exact ⟨⟨good,first,second⟩,fun different all => different (first.symm.trans (all volitional)),fun different all => different ((all other).symm.trans second)⟩

/-- I.3. In Augustine and the checked Sentences editions, the Gift is equally immutable with Father and Son. The preceding interpretive clause separately names the Spirit as their gift. Being from a person and being equal to him in immutability are different relations. SCTA pll1d3c1-d1e3623. -/
theorem the_gifts_origin_from_father_and_son_and_his_equal_immutability_with_them_have_distinct_consequences {Person : Type}
    (father son spirit : Person)
    (degree : Person → Nat)
    (fromSomeone : Person → Person → Prop)
    (divine worthyOfWorship : Person → Prop)
    (gift : fromSomeone spirit father ∧ fromSomeone spirit son)
    (equal : degree spirit = degree father ∧ degree spirit = degree son)
    (divinity : divine father ∧ divine son ∧ divine spirit)
    (fatherHonored : worthyOfWorship father)
    (worship : ∀ p q, divine p → divine q → degree p = degree q → worthyOfWorship q → worthyOfWorship p) :
    (fromSomeone spirit father ∧ fromSomeone spirit son ∧ worthyOfWorship spirit) ∧ (degree father = degree son ∧ worthyOfWorship son) ∧ ¬ (∀ p q, fromSomeone p q → degree p < degree q) := by
  have common := equal.1.symm.trans equal.2
  have spiritHonored := worship spirit father divinity.2.2 divinity.1 equal.1 fatherHonored
  have sonHonored := worship son father divinity.2.1 divinity.1 common.symm fatherHonored
  exact ⟨⟨gift.1,gift.2,spiritHonored⟩,⟨common,sonHonored⟩,fun lower => (Nat.ne_of_lt (lower spirit father gift.1)) equal.1⟩

/-- I.3. Lombard qualifies the preceding interpretation. The goodness invoked as necessary for making and preservation and the appropriations identifying the three persons have different evidential premises. A vestige can assist faith without furnishing sufficient knowledge in the absence of instruction or interior revelation. SCTA pll1d3c1-d1e3654. -/
theorem inferring_goodness_from_created_preservation_does_not_by_itself_supply_sufficient_knowledge_of_the_personal_trinity {Person Creature : Type}
    (observer : Person)
    (creature : Creature)
    (made kept : Creature → Prop)
    (good : Prop)
    (sees instructed inspired sufficient : Person → Prop)
    (preservation : kept creature)
    (divineGoodness : ∀ x, made x ∨ kept x → good)
    (work : sees observer)
    (withoutTeaching : ¬ instructed observer)
    (withoutInspiration : ¬ inspired observer)
    (needs : ∀ o, sufficient o → instructed o ∨ inspired o) :
    good ∧ (∃ o, sees o ∧ ¬ sufficient o) ∧ ¬ (∀ o, sees o → good → sufficient o) := by
  have goodness := divineGoodness creature (Or.inr preservation)
  obtain ⟨o,recognizes,lacks⟩ := recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge observer sees instructed inspired sufficient work withoutTeaching withoutInspiration needs
  exact ⟨goodness,⟨o,recognizes,lacks⟩,fun all => lacks (all o recognizes goodness)⟩

/-- I.3. The Master identifies the creature of the world as the human through superiority or through sharing features with the other creatures. His Pauline gloss separately reads the phrase as a temporal origin of the works. SCTA pll1d3c1-d1e3476. -/
theorem the_readings_of_pauls_creature_as_a_knower_and_as_a_temporal_start_leave_the_act_of_understanding_to_the_rational_observer {Human Work Perfection : Type}
    (reader : Human)
    (world : Work)
    (perfection : Perfection)
    (greater shares rational : Human → Prop)
    (accessible : Human → Work → Prop)
    (manifests : Work → Perfection → Prop)
    (canDiscern : Human → Perfection → Prop)
    (sinceCreation : Work → Prop)
    (grounds : greater reader ∨ shares reader)
    (observer : ∀ p, (greater p ∨ shares p) → rational p)
    (witness : accessible reader world ∧ manifests world perfection)
    (temporal : sinceCreation world)
    (understanding : ∀ p w x, rational p → accessible p w → manifests w x → canDiscern p x) :
    (rational reader ∧ canDiscern reader perfection) ∧ (∃ w, sinceCreation w ∧ accessible reader w ∧ manifests w perfection) := by
  have endowed := observer reader grounds
  have result := the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work reader world perfection rational accessible manifests canDiscern endowed witness.1 witness.2 understanding
  exact ⟨⟨endowed,result.1⟩,⟨world,temporal,witness⟩⟩

/-- I.3. The impossibility for a human being in the Pauline commentary becomes an impossibility for every creature in the Master’s challenge to make such a heaven and earth. He also mentions the inability of the creatures to destroy these works. SCTA pll1d3c1-d1e3519. -/
theorem a_visible_work_beyond_human_art_alone_does_not_yet_exclude_a_maker_among_other_creatures {Being Work : Type}
    (other : Being)
    (heaven art : Work)
    (creature humanAgent : Being → Prop)
    (makes destroys : Being → Work → Prop)
    (artMaker : creature other ∧ makes other art)
    (humanLimit : ∀ x, humanAgent x → ¬ makes x art)
    (world : ∃ p, makes p heaven)
    (limits : ∀ p, creature p → ¬ makes p heaven ∧ ¬ destroys p heaven) :
    (∃ p, makes p heaven ∧ ¬ creature p) ∧ (∀ p, creature p → ¬ destroys p heaven) ∧ (∃ w, (∀ p, humanAgent p → ¬ makes p w) ∧ (∃ p, creature p ∧ makes p w)) := by
  obtain ⟨source,createdWorld⟩ := world
  have beyond : ¬ creature source := fun given => (limits source given).1 createdWorld
  exact ⟨⟨source,createdWorld,beyond⟩,fun p given => (limits p given).2,⟨art,humanLimit,⟨other,artMaker⟩⟩⟩

/-- I.3. Philosophers go beyond all bodies and mutable spirits. The Master adds that the simple immutable ground itself cannot be made. This conclusion uses the further premise that anything made among the class under discussion is dependent and mutable. SCTA pll1d3c1-d1e3540. -/
theorem excluding_bodies_and_mutable_spirits_does_not_make_the_simple_source_an_effect_of_one_of_its_own_creatures {Being : Type}
    (creator soul : Being)
    (body mutable immutable simple made : Being → Prop)
    (grounds : Being → Being → Prop)
    (cause : immutable creator ∧ simple creator ∧ grounds creator soul)
    (subject : mutable soul)
    (excludeBody : ∀ x, body x → ¬ simple x)
    (opposed : ∀ x, immutable x → ¬ mutable x)
    (dependence : ∀ x, made x → mutable x) :
    (¬ body creator ∧ ¬ mutable creator ∧ ¬ made creator) ∧ (grounds creator soul ∧ creator ≠ soul) ∧ (∀ x, body x ∨ mutable x → x ≠ creator) := by
  have imm := opposed creator cause.1
  have notBody : ¬ body creator := fun corporeal => excludeBody creator corporeal cause.2.1
  have notMade : ¬ made creator := fun madeIt => imm (dependence creator madeIt)
  refine ⟨⟨notBody,imm,notMade⟩,⟨cause.2.2,fun eq => imm (eq.symm ▸ subject)⟩,?_⟩
  intro x either eq
  subst x
  exact either.elim notBody imm

/-- I.3. Augustine’s text divides body and life and lists plants, beasts, humans and angels in the surrounding comparison. Lombard’s wording divides body and spirit. The ranking of the maker over the spirit and over the body is retained; a living body need not itself be an incorporeal spirit. SCTA pll1d3c1-d1e3562. -/
theorem the_masters_spirit_and_augustines_life_preserve_a_comparison_with_body_without_identifying_every_living_body_as_an_incorporeal_spirit {Being : Type}
    (creator spirit plant : Being)
    (living incorporeal corporeal : Being → Prop)
    (better : Being → Being → Prop)
    (cases : living spirit ∧ incorporeal spirit ∧ living plant ∧ corporeal plant)
    (limits : ∀ x, corporeal x → ¬ incorporeal x)
    (relative : better spirit plant)
    (source : better creator spirit)
    (order : ∀ x y z, better x y → better y z → better x z) :
    (better creator spirit ∧ better creator plant) ∧ (∃ x, living x ∧ ¬ incorporeal x) ∧ ¬ (∀ x, living x → incorporeal x) := by
  have hierarchy := maker_of_body_and_spirit_exceeds_both creator spirit plant better relative source order
  have nonSpirit := limits plant cases.2.2.2
  exact ⟨hierarchy,⟨plant,cases.2.2.1,nonSpirit⟩,fun all => nonSpirit (all plant cases.2.2.1)⟩

/-- I.3. Bodies are beautiful to bodily sense, souls to intellectual sight. Complete loss of form would mean ceasing to be. The changing recipients of form are distinguished from the first immutable exemplar. SCTA pll1d3c1-d1e3574. -/
theorem the_absence_of_all_form_would_preclude_both_sensible_and_intelligible_instances_while_their_forms_can_differ_in_degree {Being : Type}
    (body soul : Being)
    (existsAs hasForm varies immutable : Being → Prop)
    (sensed understood : Being → Prop)
    (exemplar : Being → Being → Prop)
    (works : existsAs body ∧ existsAs soul)
    (powers : sensed body ∧ understood soul)
    (absence : ∀ x, ¬ hasForm x → ¬ existsAs x)
    (degrees : varies body ∧ varies soul)
    (source : ∀ x, hasForm x → ∃ y, exemplar y x ∧ immutable y)
    (fixity : ∀ x, immutable x → ¬ varies x) :
    (sensed body ∧ understood soul ∧ hasForm body ∧ hasForm soul) ∧ (∃ a, exemplar a body ∧ a ≠ body) ∧ (∃ a, exemplar a soul ∧ a ≠ soul) := by
  have formed : ∀ x, existsAs x → hasForm x := by
    intro x present
    exact Classical.byContradiction (fun no => absence x no present)
  have one := formed body works.1
  have two := formed soul works.2
  exact ⟨⟨powers.1,powers.2,one,two⟩,changing_formed_thing_differs_from_its_first_exemplar body hasForm varies immutable exemplar one degrees.1 source fixity,changing_formed_thing_differs_from_its_first_exemplar soul hasForm varies immutable exemplar two degrees.2 source fixity⟩

/-- I.3. The Master correlates four aspects of the created order with four divine predicates. The multiplicity of the approaches is compatible with the one simple essence of their object. SCTA pll1d3c1-d1e3583. -/
theorem four_discoveries_from_the_works_can_belong_to_one_simple_creator_without_being_four_parts_of_its_essence {Evidence Being : Type}
    (duration magnitude arrangement governance : Evidence)
    (creator : Being)
    (discloses : Evidence → Being)
    (eternal omnipotent wise good : Being → Prop)
    (testimonies : discloses duration = creator ∧ discloses magnitude = creator ∧ discloses arrangement = creator ∧ discloses governance = creator)
    (evidence : duration ≠ arrangement)
    (first : eternal (discloses duration))
    (second : omnipotent (discloses magnitude))
    (third : wise (discloses arrangement))
    (fourth : good (discloses governance)) :
    (eternal creator ∧ omnipotent creator ∧ wise creator ∧ good creator) ∧ (∃ x y, x ≠ y ∧ discloses x = discloses y) := by
  have distinct := several_ways_of_discerning_the_creator_do_not_count_several_creators duration arrangement creator discloses evidence testimonies.1 testimonies.2.2.1
  obtain ⟨hd,hm,ha,hg⟩ := testimonies
  exact ⟨⟨hd ▸ first,hm ▸ second,ha ▸ third,hg ▸ fourth⟩,distinct⟩

/-- I.3. The Master unfolds the threefold appropriation from creation to restoration. The created thing proceeds from the author through his Word; the likeness reforms it toward unity and the gift preserves the reconciled creature in peace. SCTA pll1d3c1-d1e3623. -/
theorem creation_by_the_word_and_reconciliation_in_the_gift_join_the_three_distinct_relations_to_the_same_created_beneficiary {Creature Origin Form Gift : Type}
    (person : Creature)
    (creator : Origin)
    (word : Form)
    (grace : Gift)
    (createdBy returnsTo : Creature → Origin → Prop)
    (madeThrough followsLikeness : Creature → Form → Prop)
    (benefits restored : Creature → Gift → Prop)
    (united preserved : Creature → Prop)
    (creation : createdBy person creator ∧ madeThrough person word)
    (returnRule : ∀ p, createdBy p creator → benefits p grace → returnsTo p creator)
    (formation : ∀ p, madeThrough p word → restored p grace → followsLikeness p word)
    (mercy : benefits person grace ∧ restored person grace)
    (peace : ∀ p, followsLikeness p word → restored p grace → united p ∧ preserved p) :
    (createdBy person creator ∧ returnsTo person creator) ∧ (madeThrough person word ∧ followsLikeness person word) ∧ (restored person grace ∧ united person ∧ preserved person) := by
  have returnTo := returnRule person creation.1 mercy.1
  have follows := formation person creation.2 mercy.2
  exact ⟨⟨creation.1,returnTo⟩,⟨creation.2,follows⟩,mercy.2,peace person follows mercy.2⟩

/-- I.3. The failure of Pharaoh’s magicians at the third sign supplies a limitation on the argument. The Master’s gloss on Romans compares their first two signs with philosophical discussion of the highest good and of mind. Neither that comparison nor a recognisable vestige supplies sufficient knowledge of the Trinity without revelation. SCTA pll1d3c1-d1e3654. -/
theorem failure_at_the_third_sign_can_coexist_with_real_earlier_recognition_without_yielding_sufficient_knowledge_of_the_personal_trinity {Observer Sign : Type}
    (reader : Observer)
    (first second third : Sign)
    (performs : Sign → Prop)
    (sees instructed inspired sufficient : Observer → Prop)
    (signs : performs first ∧ performs second ∧ ¬ performs third)
    (trace : sees reader)
    (noTeaching : ¬ instructed reader)
    (noInspiration : ¬ inspired reader)
    (limits : ∀ p, sufficient p → instructed p ∨ inspired p) :
    (third ≠ first ∧ third ≠ second) ∧ ¬ (∀ s, performs s) ∧ (∃ p, sees p ∧ ¬ sufficient p) := by
  have lacks := recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge reader sees instructed inspired sufficient trace noTeaching noInspiration limits
  exact ⟨⟨fun eq => signs.2.2 (eq ▸ signs.1),fun eq => signs.2.2 (eq ▸ signs.2.1)⟩,fun all => signs.2.2 (all third),lacks⟩

/-- I.3. Lombard transfers the name image to a panel through the painting it bears and to the human through an image within it. The carrier and the depiction remain distinct. Compare the corresponding explanation in II.16. SCTA pll1d3c3-qboiee. -/
theorem the_painted_panel_can_bear_the_name_image_without_becoming_its_painting_and_the_human_can_bear_it_without_becoming_the_divine_trinity {Item : Type}
    (panel painting human mentalImage : Item)
    (bears : Item → Item → Prop)
    (depicts calledImage : Item → Prop)
    (instances : bears panel painting ∧ bears human mentalImage)
    (images : depicts painting ∧ depicts mentalImage)
    (transfer : ∀ x y, bears x y → depicts y → calledImage x)
    (distinction : panel ≠ painting ∧ human ≠ mentalImage) :
    (calledImage panel ∧ calledImage human) ∧ (∃ x y, bears x y ∧ depicts y ∧ calledImage x ∧ x ≠ y) ∧ ¬ (∀ x y, bears x y → calledImage x → x = y) := by
  have onPanel := transfer panel painting instances.1 images.1
  have inHuman := transfer human mentalImage instances.2 images.2
  exact ⟨⟨onPanel,inHuman⟩,⟨panel,painting,instances.1,images.1,onPanel,distinction.1⟩,fun all => distinction.2 (all human mentalImage instances.2 inHuman)⟩

/-- I.3. Memory remembers itself and its whole retained contents. If something belonging to memory were excluded entirely from remembrance, the stated rule would already exclude it from memory. This argument precedes the further argument from understanding and willing. SCTA pll1d3c2-d1e3545. -/
theorem self_presence_and_the_remembering_of_each_retained_content_make_memory_an_object_to_itself_in_the_stated_sense {Object : Type}
    (memory : Object)
    (inMemory remembered present past : Object → Prop)
    (selfPresence : inMemory memory ∧ present memory ∧ ¬ past memory)
    (test : ∀ x, ¬ remembered x → ¬ inMemory x) :
    (remembered memory ∧ (∀ x, inMemory x → remembered x)) ∧ ¬ (∀ x, remembered x → past x) := by
  have retained : ∀ x, inMemory x → remembered x := by
    intro x kept
    exact Classical.byContradiction (fun missing => test x missing kept)
  have selfKnown := retained memory selfPresence.1
  have here := self_memory_requires_memory_to_reach_the_present memory remembered present past selfKnown selfPresence.2.1 selfPresence.2.2
  exact ⟨⟨selfKnown,retained⟩,here.2⟩

/-- I.3. The mind is sole parent specifically of its self-knowledge. Augustine first gives the general argument from a knower and a known thing as joint sources of knowledge. Only when knower and known coincide does a single source fill both positions. SCTA pll1d3c3-d1e3593. -/
theorem the_mind_alone_is_parent_of_its_own_knowledge_because_it_is_both_knower_and_known {Being Act : Type}
    (mind other : Being)
    (selfAct otherAct : Act)
    (knower known : Act → Being)
    (parent : Being → Act → Prop)
    (own : knower selfAct = mind ∧ known selfAct = mind)
    (elsewhere : knower otherAct = mind ∧ known otherAct = other)
    (different : mind ≠ other)
    (origins : ∀ p a, parent p a ↔ p = knower a ∨ p = known a) :
    (∀ p, parent p selfAct ↔ p = mind) ∧ (parent mind otherAct ∧ parent other otherAct) ∧ ¬ (∀ a p q, parent p a → parent q a → p = q) := by
  have uniqueOwn : ∀ p, parent p selfAct ↔ p = mind := by
    intro p
    rw [origins,own.1,own.2,or_self]
  have one := (origins mind otherAct).2 (Or.inl elsewhere.1.symm)
  have two := (origins other otherAct).2 (Or.inr elsewhere.2.symm)
  exact ⟨uniqueOwn,⟨one,two⟩,fun universal => different (universal otherAct mind other one two)⟩

/-- I.3. The love of the mind embracing its knowledge is presented as a bond of parent and offspring. Reciprocal presence in mental acts is distinct from being the parent of one’s own parent. SCTA pll1d3c3-d1e3593. -/
theorem the_mind_its_knowledge_and_its_love_can_be_present_in_one_another_without_collapsing_their_roles_of_origin {Term : Type}
    (mind knowledge love : Term)
    (inAct embraced sourceOf : Term → Term → Prop)
    (origin : sourceOf mind knowledge)
    (opposed : ¬ sourceOf knowledge mind)
    (locations : inAct mind love ∧ inAct love knowledge ∧ inAct knowledge mind)
    (bond : embraced love mind ∧ embraced love knowledge) :
    (sourceOf mind knowledge ∧ ¬ sourceOf knowledge mind) ∧ (inAct mind love ∧ inAct love knowledge ∧ inAct knowledge mind) ∧ (embraced love mind ∧ embraced love knowledge) ∧ ¬ (∀ x y, inAct x y → sourceOf x y) := by
  exact ⟨⟨origin,opposed⟩,locations,bond,fun all => opposed (all knowledge mind locations.2.2)⟩

/-- I.3. The author moves from one perfect maker to wisdom and love. He identifies wisdom as begotten and takes love as love of that wisdom. The argument from first-principle uniqueness alone does not identify these as the personal Son and Spirit. SCTA pll1d3c3-d1e3611. -/
theorem the_comparison_from_a_wise_first_maker_to_generated_wisdom_and_love_requires_the_analogical_assignments {Mind : Type}
    (philosopher : Mind)
    (oneMaker wise lovesWisdom : Prop)
    (sees taught inspired full : Mind → Prop)
    (creator : oneMaker)
    (wisdom : oneMaker → wise)
    (love : wise → lovesWisdom)
    (trace : sees philosopher)
    (untaught : ¬ taught philosopher)
    (unaided : ¬ inspired philosopher)
    (condition : ∀ p, full p → taught p ∨ inspired p) :
    (oneMaker ∧ wise ∧ lovesWisdom) ∧ (∃ p, sees p ∧ ¬ full p) ∧ ¬ (∀ p, sees p → wise → lovesWisdom → full p) := by
  have intellect := wisdom creator
  have affection := love intellect
  obtain ⟨p,clue,lack⟩ := recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge philosopher sees taught inspired full trace untaught unaided condition
  exact ⟨⟨creator,intellect,affection⟩,⟨p,clue,lack⟩,fun all => lack (all p clue intellect affection)⟩

/-- I.3. Mind can stand for the rational soul as holder of the image and also, more strictly, for what is highest in that soul. Distinguish the two readings before interpreting the three powers as a substance. See pll1d3c2-d1e3630 and pll1d3c3-d1e3559. SCTA pll1d3c2-d1e3581. -/
theorem the_mind_can_name_the_whole_rational_soul_or_what_is_highest_in_it_without_making_every_natural_power_the_whole_soul {Being Sense : Type}
    (soul highest : Being)
    (wide strict : Sense)
    (denotes : Sense → Being)
    (inheres : Being → Being → Prop)
    (usage : denotes wide = soul ∧ denotes strict = highest)
    (seat : inheres highest soul)
    (proper : highest ≠ soul) :
    (inheres (denotes strict) (denotes wide) ∧ denotes strict ≠ denotes wide) ∧ strict ≠ wide ∧ ¬ (∀ s, denotes s = soul) := by
  have distinct : denotes strict ≠ denotes wide := fun eq => proper (usage.2.symm.trans (eq.trans usage.1))
  have belongs : inheres (denotes strict) (denotes wide) := by rw [usage.2,usage.1]; exact seat
  exact ⟨⟨belongs,distinct⟩,fun eq => distinct (congrArg denotes eq),fun all => proper (usage.2.symm.trans (all strict))⟩

/-- I.3. Memory, knowledge and love of self do not exhaust the basis of divine imaging. The rational mind’s retained capacity to remember, understand and love its maker can persist even when it does not currently participate. SCTA pll1d3c3-d1e3530. -/
theorem self_recollection_understanding_and_love_can_disclose_an_image_through_the_capacity_for_the_maker_beyond_the_mere_presence_of_reflexive_acts {Mind : Type}
    (fallen : Mind)
    (remembersSelf knowsSelf lovesSelf canRememberMaker canKnowMaker canLoveMaker capable participates image : Mind → Prop)
    (reflexive : remembersSelf fallen ∧ knowsSelf fallen ∧ lovesSelf fallen)
    (divineCapacity : canRememberMaker fallen ∧ canKnowMaker fallen ∧ canLoveMaker fallen)
    (scope : ∀ p, canRememberMaker p → canKnowMaker p → canLoveMaker p → capable p)
    (loss : ¬ participates fallen)
    (criterion : ∀ p, capable p → image p) :
    (remembersSelf fallen ∧ knowsSelf fallen ∧ lovesSelf fallen) ∧ (capable fallen ∧ image fallen) ∧ (∃ p, image p ∧ ¬ participates p) := by
  have openToGod := scope fallen divineCapacity.1 divineCapacity.2.1 divineCapacity.2.2
  exact ⟨reflexive,⟨openToGod,criterion fallen openToGod⟩,capacity_preserves_the_image_after_lost_participation fallen capable participates image openToGod loss criterion⟩

/-- I.3. Lombard expressly writes that the human could see or even did see. A power given to the rational observer through the works does not entail that every person in possession of those means made the actual inference. SCTA pll1d3c1-d1e3476. -/
theorem the_power_to_discern_from_the_makers_works_leaves_open_whether_every_rational_observer_actually_did_so {Person Work Perfection : Type}
    (learner witness : Person)
    (work : Work)
    (wisdom : Perfection)
    (rational : Person → Prop)
    (accessible : Person → Work → Prop)
    (manifests : Work → Perfection → Prop)
    (able actual : Person → Perfection → Prop)
    (persons : rational learner ∧ rational witness)
    (access : accessible learner work ∧ accessible witness work)
    (sign : manifests work wisdom)
    (capacity : ∀ h w k, rational h → accessible h w → manifests w k → able h k)
    (cases : actual witness wisdom ∧ ¬ actual learner wisdom) :
    (able learner wisdom ∧ able witness wisdom ∧ actual witness wisdom) ∧ ¬ (∀ h, able h wisdom → actual h wisdom) ∧ learner ≠ witness := by
  have first := the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work learner work wisdom rational accessible manifests able persons.1 access.1 sign capacity
  have second := the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work witness work wisdom rational accessible manifests able persons.2 access.2 sign capacity
  exact ⟨⟨first.1,second.1,cases.1⟩,fun universal => cases.2 (universal learner first.1),fun eq => cases.2 (eq ▸ cases.1)⟩

/-- I.3. The first maker has wisdom, wisdom is described as begotten of him, and he loves his wisdom. To speak here of the Son and Spirit requires identification of wisdom and love under the relata of the earlier analogies. SCTA pll1d3c3-d1e3611. -/
theorem generated_wisdom_and_the_love_of_that_wisdom_complete_the_personal_reading_only_with_the_extra_appropriations {Person : Type}
    (father son spirit : Person)
    (wisdomOf loveOf : Person → Person)
    (generatedBy : Person → Person → Prop)
    (loves : Person → Person → Prop)
    (originOfLove : Person → Person → Person → Prop)
    (wisdom : generatedBy (wisdomOf father) father)
    (affection : loves father (wisdomOf father))
    (comparison : ∀ x, loves x (wisdomOf x) → originOfLove (loveOf x) x (wisdomOf x))
    (titles : wisdomOf father = son ∧ loveOf father = spirit)
    (noGenerationOfSelf : ∀ x, ¬ generatedBy x x) :
    (generatedBy son father ∧ son ≠ father) ∧ (loves father son ∧ originOfLove spirit father son) := by
  have related := comparison father affection
  have born : generatedBy son father := titles.1 ▸ wisdom
  have orderedLove : loves father son := titles.1 ▸ affection
  rw [titles.2,titles.1] at related
  exact ⟨⟨born,fun eq => noGenerationOfSelf father (eq ▸ born)⟩,orderedLove,related⟩

/-- I.3. Augustine distinguishes the characteristics that instantiate form and order in a body from those in a soul. These support the threefold vestige without making the loves of the soul bodily positions. SCTA pll1d3c1-d1e3604. -/
theorem a_bodys_position_and_a_minds_delight_exemplify_the_same_respect_of_order_through_different_characteristics {Being Aspect Feature : Type}
    (body soul : Being)
    (form order : Aspect)
    (figure art position delight : Feature)
    (exhibits : Being → Feature → Prop)
    (indicates : Feature → Aspect)
    (displays : Being → Aspect → Prop)
    (instances : exhibits body figure ∧ exhibits soul art ∧ exhibits body position ∧ exhibits soul delight)
    (assignments : indicates figure = form ∧ indicates art = form ∧ indicates position = order ∧ indicates delight = order)
    (reading : ∀ x f, exhibits x f → displays x (indicates f))
    (distinct : position ≠ delight) :
    (displays body form ∧ displays soul form) ∧ (displays body order ∧ displays soul order) ∧ (∃ x y, x ≠ y ∧ indicates x = order ∧ indicates y = order) := by
  obtain ⟨bf,sa,bp,sd⟩ := instances
  obtain ⟨fig,skill,place,joy⟩ := assignments
  exact ⟨⟨fig ▸ reading body figure bf,skill ▸ reading soul art sa⟩,⟨place ▸ reading body position bp,joy ▸ reading soul delight sd⟩,⟨position,delight,distinct,place,joy⟩⟩

/-- I.3. Augustine contrasts faculties of one person with the Trinity being God. Making the Trinity a proper part of God contradicts the positive identity confessed in his reply. SCTA pll1d3c3-d1e3506. -/
theorem the_three_faculties_belong_to_the_human_while_identifying_the_trinity_as_a_proper_part_of_god_contradicts_the_professed_identity {Person Faculty Reality : Type}
    (human : Person)
    (memory understanding : Faculty)
    (belongs : Faculty → Person)
    (god trinity : Reality)
    (properPart : Reality → Reality → Prop)
    (faculties : memory ≠ understanding ∧ belongs memory = human ∧ belongs understanding = human)
    (confession : trinity = god)
    (proper : ∀ x y, properPart x y → x ≠ y) :
    (∃ x y, x ≠ y ∧ belongs x = human ∧ belongs y = human) ∧ (trinity = god ∧ ¬ properPart trinity god) := by
  exact ⟨⟨memory,understanding,faculties⟩,confession,fun h => proper trinity god h confession⟩

/-- I.3. The Son is called the truth of the Father, with no dissimilarity. He is worshipped with the Father and the common form is traced through him for the things that are made. SCTA pll1d3c1-d1e3623. -/
theorem the_fathers_truth_is_worshipped_with_him_and_supplies_the_form_of_what_is_made_through_him {Person Creature : Type}
    (father son : Person)
    (workItem : Creature)
    (fromFather made : Creature → Prop)
    (through hasForm : Creature → Person → Prop)
    (like worshipWith : Person → Person → Prop)
    (work : made workItem)
    (creation : ∀ c, made c → fromFather c ∧ through c son)
    (exemplar : ∀ c, fromFather c → through c son → hasForm c son)
    (likeness : like son father)
    (adoration : ∀ x, like x father → worshipWith x father) :
    worshipWith son father ∧ (∀ c, made c → hasForm c son) ∧ (∃ c, fromFather c ∧ hasForm c son) := by
  have formed : ∀ c, made c → hasForm c son := by
    intro c madeHere
    have route := creation c madeHere
    exact exemplar c route.1 route.2
  exact ⟨adoration son likeness,formed,⟨workItem,(creation workItem work).1,formed workItem work⟩⟩

end Lombard
