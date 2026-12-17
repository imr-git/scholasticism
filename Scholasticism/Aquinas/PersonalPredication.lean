import Scholasticism.Aquinas.PersonalNames

namespace Aquinas.Prima

/-- ST I.39.1. One essence and distinct persons. -/
theorem one_essence_with_real_relational_distinction
    (E F : Type)
    (a b : E)
    (divineEssence : F)
    (realityOf : E → F)
    (opposed : E → E → Prop)
    (identityA : realityOf a = divineEssence)
    (identityB : realityOf b = divineEssence)
    (opposition : opposed a b)
    (contrary : ∀ p, ¬ opposed p p)
    : realityOf a = realityOf b ∧ a ≠ b := ⟨identityA.trans identityB.symm, fun eq => contrary b (eq ▸ opposition)⟩

/-- ST I.39.2. The genitive of essence. -/
theorem three_persons_of_one_essence
    (E F : Type)
    (father son spirit : E)
    (divineEssence : F)
    (nature : E → F)
    (person : E → Prop)
    (persons : person father ∧ person son ∧ person spirit)
    (common : ∀ p, person p → nature p = divineEssence)
    : nature father = nature son ∧ nature son = nature spirit := ⟨(common father persons.1).trans (common son persons.2.1).symm, (common son persons.2.1).trans (common spirit persons.2.2).symm⟩

/-- ST I.39.3. The number of predicates. -/
theorem substantive_and_adjectival_number
    (E F : Type)
    (a b : E)
    (formOf : E → F)
    (eternal : F → Prop)
    (unity : formOf a = formOf b)
    (distinct : a ≠ b)
    (perfection : eternal (formOf a))
    : formOf a = formOf b ∧ a ≠ b ∧ eternal (formOf a) ∧ eternal (formOf b) := ⟨unity, distinct, perfection, unity ▸ perfection⟩

/-- ST I.39.4. What the term God stands for in a sentence. -/
theorem the_concrete_name_supposes_for_a_person
    (E : Type)
    (father : E)
    (divine begets : E → Prop)
    (deity : divine father)
    (paternal : begets father)
    (soleSource : ∀ p, begets p → p = father)
    : ∀ p, (divine p ∧ begets p) ↔ p = father := by
  intro p
  constructor
  · intro h
    exact soleSource p h.2
  · intro id
    exact id ▸ ⟨deity, paternal⟩

/-- ST I.39.5. Why essence does not beget essence. -/
theorem begetting_is_not_a_relation_of_the_essence_to_itself
    (E F : Type)
    (father son : E)
    (nature : E → F)
    (purportedGeneration : F → F → Prop)
    (unity : nature father = nature son)
    (opposition : ∀ n, ¬ purportedGeneration n n)
    : ¬ purportedGeneration (nature father) (nature son) := fun h => opposition (nature son) (unity ▸ h)

/-- ST I.39.6. Substantive personal names and the common reality. -/
theorem substantive_names_of_the_persons_reach_one_essence
    (E F : Type)
    (divineEssence : F)
    (father son spirit : E)
    (realityOf : E → F)
    (nameApplies : E → F → Prop)
    (identity : ∀ p, realityOf p = divineEssence)
    (substantive : ∀ p, nameApplies p (realityOf p))
    : nameApplies father divineEssence ∧ nameApplies son divineEssence ∧ nameApplies spirit divineEssence := by
  have each : ∀ p, nameApplies p divineEssence := fun p => identity p ▸ substantive p
  exact ⟨each father, each son, each spirit⟩

/-- ST I.39.7. Appropriation as an aid to understanding. -/
theorem appropriation_without_an_exclusive_attribute
    (E F : Type)
    (son father : E)
    (wisdom : F)
    (resembles : F → E → Prop)
    (appropriated : F → E → Prop)
    (possesses : E → F → Prop)
    (intellect : resembles wisdom son)
    (convention : ∀ f p, resembles f p → appropriated f p)
    (common : possesses father wisdom ∧ possesses son wisdom)
    : appropriated wisdom son ∧ possesses father wisdom ∧ possesses son wisdom := ⟨convention wisdom son intellect, common⟩

/-- ST I.39.8. An example of fitting appropriation. -/
theorem eternity_fits_the_father_under_a_specific_aspect
    (E F G : Type)
    (father : E)
    (eternity : F)
    (noBeginning : G)
    (signifies : F → G → Prop)
    (characterizes : E → G → Prop)
    (appropriate : F → E → Prop)
    (eternal : signifies eternity noBeginning)
    (personal : characterizes father noBeginning)
    (analogy : ∀ f p a, signifies f a → characterizes p a → appropriate f p)
    : appropriate eternity father := analogy eternity father noBeginning eternal personal

/-- ST I.40.1. The property in the person. -/
theorem a_personal_property_can_be_the_person_and_be_in_the_person
    (E F : Type)
    (p : E)
    (properForm essence personReality : F)
    (formOf : F → E → Prop)
    (inPerson : F → E → Prop)
    (relation : properForm = essence)
    (hypostasis : personReality = essence)
    (property : formOf properForm p)
    (inherence : ∀ f x, formOf f x → inPerson f x)
    : properForm = personReality ∧ inPerson properForm p := ⟨relation.trans hypostasis.symm, inherence properForm p property⟩

/-- ST I.40.2. How relations distinguish persons. -/
theorem intrinsic_relations_distinguish_the_hypostases
    (E F : Type)
    (father son : E)
    (paternal filial : F)
    (constitutedBy : E → F → Prop)
    (opposed : F → F → Prop)
    (paternity : constitutedBy father paternal)
    (filiation : constitutedBy son filial)
    (opposition : opposed paternal filial)
    (excludes : ∀ p a b, constitutedBy p a → constitutedBy p b → ¬ opposed a b)
    : father ≠ son := fun id => excludes son paternal filial (id ▸ paternity) filiation opposition

/-- ST I.40.3. Abstracting from the distinctive property. -/
theorem removing_the_constitutive_property_removes_the_personal_account
    (E : Type)
    (graspsFather graspsPaternity knowsNature : E → Prop)
    (constitution : ∀ k, graspsFather k → graspsPaternity k)
    (abstraction : ∃ k, knowsNature k ∧ ¬ graspsPaternity k)
    : ∃ k, knowsNature k ∧ ¬ graspsFather k := by
  obtain ⟨k, essence, abstracted⟩ := abstraction
  exact ⟨k, essence, fun h => abstracted (constitution k h)⟩

/-- ST I.40.4. In what sense an act precedes a relation. -/
theorem two_explanatory_orders_of_a_notional_act
    (E : Type)
    (person relationAsConstitutive relationAsRelative act : E)
    (conceptuallyPrior : E → E → Prop)
    (constitution : conceptuallyPrior relationAsConstitutive person)
    (agent : conceptuallyPrior person act)
    (transitive : ∀ x y z, conceptuallyPrior x y → conceptuallyPrior y z → conceptuallyPrior x z)
    (foundation : conceptuallyPrior act relationAsRelative)
    : conceptuallyPrior relationAsConstitutive act ∧ conceptuallyPrior act relationAsRelative := ⟨transitive relationAsConstitutive person act constitution agent, foundation⟩

/-- ST I.41.1. Notional activity as the expression of origin. -/
theorem acts_designate_the_order_of_origin
    (E F : Type)
    (relationOfOrigin : E → Prop)
    (designates : F → E → Prop)
    (notional : F → Prop)
    (origin : ∃ r, relationOfOrigin r)
    (expression : ∀ r, relationOfOrigin r → ∃ a, designates a r)
    (activity : ∀ a r, designates a r → relationOfOrigin r → notional a)
    : ∃ a r, notional a ∧ designates a r := by
  obtain ⟨r, h⟩ := origin
  obtain ⟨a, expresses⟩ := expression r h
  exact ⟨a, r, activity a r expresses h, expresses⟩

/-- ST I.41.2. Two readings of by will. -/
theorem concomitant_willing_and_generation_by_nature
    (E : Type)
    (filial : E)
    (willed determinedByChoice necessarilyLike : E → Prop)
    (consent : willed filial)
    (generation : necessarilyLike filial)
    (elective : ∀ x, determinedByChoice x → ¬ necessarilyLike x)
    : willed filial ∧ ¬ determinedByChoice filial := ⟨consent, fun h => elective filial h generation⟩

/-- ST I.41.3. Generation from the Father's substance. -/
theorem the_entire_undivided_nature_is_communicated
    (E F : Type)
    (father son : E)
    (nature : E → F)
    (communicatesPart communicatesWhole : E → E → Prop)
    (divisible : F → Prop)
    (generation : communicatesPart father son ∨ communicatesWhole father son)
    (partition : ∀ x y, communicatesPart x y → divisible (nature x))
    (simplicity : ¬ divisible (nature father))
    : communicatesWhole father son := by
  rcases generation with part | whole
  · exact (simplicity (partition father son part)).elim
  · exact whole

/-- ST I.41.4. Active power with respect to the notional acts. -/
theorem powers_correspond_to_generation_and_spiration
    (E F : Type)
    (father son : E)
    (generation spiration : F)
    (sourceOf powerFor : E → F → Prop)
    (begetting : sourceOf father generation)
    (spirating : sourceOf father spiration ∧ sourceOf son spiration)
    (potency : ∀ a f, sourceOf a f → powerFor a f)
    : powerFor father generation ∧ powerFor father spiration ∧ powerFor son spiration := ⟨potency father generation begetting, potency father spiration spirating.1, potency son spiration spirating.2⟩

/-- ST I.41.5. The generator and that by which he generates. -/
theorem nature_as_the_principle_by_which_generation_occurs
    (E F : Type)
    (father son : E)
    (nature paternity : F)
    (resemblesIn actsThrough : E → F → Prop)
    (options : actsThrough father nature ∨ actsThrough father paternity)
    (agentLikeness : ∀ f, actsThrough father f → resemblesIn son f)
    (filial : ¬ resemblesIn son paternity)
    : actsThrough father nature := by
  rcases options with substantial | paternal
  · exact substantial
  · exact (filial (agentLikeness paternity paternal)).elim

/-- ST I.41.6. No further personal terminus. -/
theorem one_word_and_one_love_exclude_further_personal_termini
    (E : Type)
    (son spirit : E)
    (personalTerm intellectual loving : E → Prop)
    (division : ∀ x, personalTerm x → intellectual x ∨ loving x)
    (word : ∀ x, intellectual x → x = son)
    (love : ∀ x, loving x → x = spirit)
    : ∀ x, x ≠ son → x ≠ spirit → ¬ personalTerm x := by
  intro x ns nh h
  rcases division x h with w | l
  · exact ns (word x w)
  · exact nh (love x l)

end Aquinas.Prima
