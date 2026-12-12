import Scholasticism.Aquinas.NamingAnOrderOfOriginByAnAct

namespace Aquinas.Prima

/-- ST I. 41.2, arg. 1 The force of the omitted qualification. -/
theorem excluding_unwilling_generation_implies_willing_concurrence_but_leaves_its_causality_open
    (Kind : Type)
    (generation : Kind)
    (unwilling willing constrained : Kind → Prop)
    (alternatives : unwilling generation ∨ willing generation)
    (objector : ∀ x, unwilling x → constrained x)
    (canon : ¬ constrained generation)
    : willing generation ∧ ¬ unwilling generation := by
  have no := fun x => canon (objector _ x)
  exact ⟨alternatives.elim (fun h => False.elim (no h)) id,no⟩

/-- ST I. 41.2, arg. 2 How the genitive is read. -/
theorem reading_the_genitive_in_colossians_as_a_productive_source_would_make_love_a_principle_of_birth
    (Kind : Type)
    (love birth : Kind)
    (genitive efficient : Kind → Kind → Prop)
    (voluntary : Kind → Prop)
    (words : genitive birth love)
    (causalReading : ∀ a b, genitive a b → efficient b a)
    (willConnection : ∀ x, efficient love x → voluntary x)
    : efficient love birth ∧ voluntary birth := by
  have h := causalReading _ _ words
  exact ⟨h,willConnection _ h⟩

/-- ST I. 41.2, arg. 3 The procession of Love. -/
theorem procession_as_love_would_be_voluntary_in_the_objectors_sense_if_that_sense_extends_to_every_love
    (Kind : Type)
    (procession : Kind)
    (asLove ofWill canBeOtherwise : Kind → Prop)
    (origin : asLove procession)
    (faculty : ∀ x, asLove x → ofWill x)
    (further : ∀ x, ofWill x → canBeOtherwise x)
    : ofWill procession ∧ canBeOtherwise procession := by
  have h := faculty _ origin
  exact ⟨h,further _ h⟩

/-- ST I. 41.2, arg. 4 Speech and conception. -/
theorem a_universal_rule_for_voluntarily_uttered_words_would_extend_to_the_divine_word_only_under_the_same_reading_of_word
    (Kind : Type)
    (divineWord : Kind)
    (intellectualWord chosenSpeech natural : Kind → Prop)
    (word : intellectualWord divineWord)
    (extension : ∀ x, intellectualWord x → chosenSpeech x)
    (opposition : ∀ x, chosenSpeech x → ¬ natural x)
    : chosenSpeech divineWord ∧ ¬ natural divineWord := by
  have h := extension _ word
  exact ⟨h,opposition _ h⟩

/-- ST I. 41.2, arg. 5 The proposed dilemma. -/
theorem the_objection_forces_voluntary_generation_only_by_making_its_two_alternatives_exhaustive
    (Kind : Type)
    (birth : Kind)
    (voluntary necessary : Kind → Prop)
    (exhaustive : ∀ x, ¬ voluntary x → necessary x)
    (denial : ¬ necessary birth)
    : voluntary birth ∧ ¬ (¬ voluntary birth ∧ ¬ necessary birth) := by
  classical
  have h : voluntary birth := Classical.byContradiction (fun no => denial (exhaustive _ no))
  exact ⟨h,fun both => both.1 h⟩

/-- ST I. 41.2, s. c. The reply transmitted under Augustine’s name. -/
theorem the_questions_of_orosius_exclude_both_compulsion_and_a_choice_temporally_prior_to_wisdom
    (Kind : Type)
    (birth : Kind)
    (chosen constrained : Kind → Prop)
    (existsWisdom wills : Kind → Prop)
    (always : ∀ t, existsWisdom t)
    (priorChoice : chosen birth → (∃ t, wills t ∧ ¬ existsWisdom t))
    (noForce : ¬ constrained birth)
    : ¬ chosen birth ∧ ¬ constrained birth := by
  refine ⟨?_,noForce⟩
  intro h
  obtain ⟨t,_,missing⟩ := priorChoice h
  exact missing (always t)

/-- ST I. 41.2, co. Two readings of by will. -/
theorem the_counterexample_of_willing_ones_underived_deity_separates_concurrence_from_productive_choice
    (Kind : Type)
    (deity generation : Kind)
    (willinglyHeld producedByChoice : Kind → Prop)
    (approval : willinglyHeld deity ∧ willinglyHeld generation)
    (underived : ¬ producedByChoice deity)
    : (willinglyHeld generation ∧ willinglyHeld deity) ∧ ¬ (∀ x, willinglyHeld x → producedByChoice x) := ⟨⟨approval.2,approval.1⟩,Lombard.the_counterquestion_rejects_voluntary_constitution_of_deity deity willinglyHeld producedByChoice approval.1 underived⟩

/-- ST I. 41.2, co. Why natural production differs from choice. -/
theorem one_natural_form_and_several_conceived_designs_give_different_scopes_to_likeness_of_effect_and_agent
    (Kind : Type)
    (workA workB naturalForm : Kind)
    (design realized : Kind → Kind)
    (forms : design workA ≠ design workB)
    (execution : ∀ w, realized w = design w)
    : realized workA ≠ realized workB ∧ ¬ (∀ w, realized w = naturalForm) := by
  have diff : realized workA ≠ realized workB := fun h => forms ((execution _).symm.trans (h.trans (execution _)))
  exact ⟨diff,fun law => diff ((law _).trans (law _).symm)⟩

/-- ST I. 41.2, co. The two clauses of the council and Hilary. -/
theorem a_creature_formed_as_willed_and_a_son_born_with_the_fathers_nature_block_the_arian_classification_of_the_two_in_one_way
    (Person Kind : Type)
    (father son creature : Person)
    (nature : Person → Kind)
    (birthFrom : Person → Person → Prop)
    (created accordingToWill : Person → Prop)
    (nativity : birthFrom son father)
    (birth : ∀ x y, birthFrom x y → nature x = nature y)
    (work : created creature)
    (choice : ∀ x, created x → accordingToWill x)
    (other : nature creature ≠ nature father)
    : (nature son = nature father ∧ accordingToWill creature) ∧ son ≠ creature ∧ ¬ (∀ x, accordingToWill x → nature x = nature father) := Lombard.genesis_by_natural_birth_and_creation_by_will_do_not_give_all_willed_things_the_nature_of_the_father father son creature nature birthFrom created accordingToWill nativity birth work choice other

/-- ST I. 41.2, ad 1 Reading the preceding and following words. -/
theorem the_context_of_hilarys_unwilling_father_excludes_constraint_and_an_antecedent_choice_without_removing_concurrence
    (Kind : Type)
    (generation : Kind)
    (wills existsSon generates : Kind → Prop)
    (priorChoice : Prop)
    (act : generates generation)
    (always : ∀ t, existsSon t)
    (willing : ∀ t, generates t → wills t)
    (antecedent : priorChoice → (∃ t, wills t ∧ ¬ existsSon t))
    : (wills generation ∧ existsSon generation) ∧ ¬ priorChoice ∧ ¬ (∀ t, generates t → ¬ wills t) := Lombard.hilarys_willing_generation_does_not_make_the_son_the_product_of_an_antecedent_creative_choice generation wills existsSon generates priorChoice act always willing antecedent

/-- ST I. 41.2, ad 2 A genitive of love need not give a begetter. -/
theorem the_beloved_son_reading_of_colossians_requires_no_parenthood_of_the_holy_spirit
    (Person : Type)
    (father son spirit : Person)
    (loves begets : Person → Person → Prop)
    (beloved : loves father son)
    (paternal : begets father son)
    (exclusive : ∀ p, begets p son → p = father)
    (different : spirit ≠ father)
    : (loves father son ∧ begets father son) ∧ ¬ begets spirit son ∧ ¬ (loves father son → begets spirit son) := by
  have no := fun h => different (exclusive _ h)
  exact ⟨⟨beloved,paternal⟩,no,fun infer => no (infer beloved)⟩

/-- ST I. 41.2, ad 2 The additional reading in the Pauline commentary. -/
theorem an_essential_reading_of_colossians_can_identify_love_with_substance_without_turning_substance_into_an_efficient_begetter
    (Person Kind : Type)
    (father son : Person)
    (love nature : Person → Kind)
    (fromReality : Person → Kind → Prop)
    (produces : Kind → Person → Prop)
    (same : love father = nature father)
    (reading : fromReality son (love father))
    (noAgent : ¬ produces (nature father) son)
    : fromReality son (nature father) ∧ ¬ (∀ k, fromReality son k → produces k son) := by
  have h := Lombard.simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians father son love nature fromReality same reading
  exact ⟨h.1,fun general => noAgent (general _ h.1)⟩

/-- ST I. 41.2, ad 3 Love of oneself and choice of other goods. -/
theorem love_proceeding_through_the_will_can_be_natural_when_its_object_is_divine_self_love
    (Kind : Type)
    (selfLove creatureChoice spiritProcession : Kind)
    (ofWill natural differentPossible : Kind → Prop)
    (followsLove : Kind → Kind → Prop)
    (cases : ofWill selfLove ∧ natural selfLove ∧ ofWill creatureChoice ∧ differentPossible creatureChoice)
    (follows : followsLove spiritProcession selfLove)
    (transfer : ∀ x y, followsLove x y → natural y → natural x)
    (determination : ∀ x, natural x → ¬ differentPossible x)
    : natural spiritProcession ∧ ¬ (∀ x, ofWill x → differentPossible x) ∧ creatureChoice ≠ selfLove := by
  have stable := determination _ cases.2.1
  exact ⟨transfer _ _ follows cases.2.1,fun law => stable (law _ cases.1),fun e => stable (e ▸ cases.2.2.2)⟩

/-- ST I. 41.2, ad 4 The natural intellectual starting point. -/
theorem a_word_conceived_in_natural_self_understanding_is_not_a_counterexample_to_the_naturality_of_first_principles
    (Kind : Type)
    (selfUnderstanding divineWord : Kind)
    (naturalKnowledge naturalWord : Kind → Prop)
    (conceivedIn : Kind → Kind → Prop)
    (understanding : naturalKnowledge selfUnderstanding)
    (conception : conceivedIn divineWord selfUnderstanding)
    (transfer : ∀ w k, conceivedIn w k → naturalKnowledge k → naturalWord w)
    : naturalWord divineWord ∧ ¬ (∀ w k, conceivedIn w k → ¬ naturalWord w) := by
  have h := transfer _ _ conception understanding
  exact ⟨h,fun general => general _ _ conception h⟩

/-- ST I. 41.2, ad 5 Three senses of necessary. -/
theorem absolute_necessity_of_begetting_can_hold_without_compulsion_or_dependence_on_an_ulterior_end
    (Kind : Type)
    (birth : Kind)
    (occurs : Kind → Kind → Prop)
    (forced forAnEnd : Kind → Prop)
    (invariant : ∀ state, occurs birth state)
    (noCoercion : ¬ forced birth)
    (noFurtherEnd : ¬ forAnEnd birth)
    : (¬ (∃ state, ¬ occurs birth state) ∧ ¬ (forced birth ∨ forAnEnd birth)) ∧ ¬ (∀ x, (∀ state, occurs x state) → forced x ∨ forAnEnd x) := by
  have no : ¬ (forced birth ∨ forAnEnd birth) := fun h => h.elim noCoercion noFurtherEnd
  exact ⟨⟨fun ⟨s,h⟩ => h (invariant s),no⟩,fun universal => no (universal _ invariant)⟩

end Aquinas.Prima
