import Scholasticism.Aquinas.AbstractingTheDeterminingRelationFromAHypostasis

namespace Aquinas.Prima

/-- ST I. 40.4, arg. 1 The Master explains two descriptions of one property. -/
theorem the_eternal_begetting_confessed_by_lombard_entails_uninterrupted_relational_fatherhood_without_by_itself_fixing_constitutive_priority
    (Kind : Type)
    (generates paternal : Kind → Prop)
    (always : ∀ t, generates t)
    (meaning : ∀ t, generates t → paternal t)
    : (∀ t, paternal t) ∧ ¬ (∃ a b, paternal a ∧ ¬ paternal b) := by
  have ever := fun t => meaning t (always t)
  exact ⟨ever,Lombard.everlasting_paternity_excludes_a_loss_of_the_personal_property paternal ever⟩

/-- ST I. 40.4, arg. 2 Equality and its ground. -/
theorem the_rule_for_a_relation_founded_on_an_act_places_generation_before_paternity_under_its_relational_description
    (Kind : Type)
    (equality quantity paternity generation : Kind)
    (founded before : Kind → Kind → Prop)
    (quantityCase : founded equality quantity)
    (birthCase : founded paternity generation)
    (rule : ∀ r g, founded r g → before g r)
    : before quantity equality ∧ before generation paternity := ⟨rule _ _ quantityCase,rule _ _ birthCase⟩

/-- ST I. 40.4, arg. 3 The comparison of generation with birth. -/
theorem transferring_the_order_of_passive_birth_to_active_begetting_requires_an_additional_symmetry
    (Kind : Type)
    (birth filiation begetting paternity : Kind)
    (before : Kind → Kind → Prop)
    (paired : Kind → Kind → Prop)
    (passiveOrder : before birth filiation)
    (counterparts : paired birth begetting ∧ paired filiation paternity)
    (transfer : ∀ a b c d, paired a c → paired b d → before a b → before c d)
    : before begetting paternity ∧ before birth filiation := ⟨transfer _ _ _ _ counterparts.1 counterparts.2 passiveOrder,passiveOrder⟩

/-- ST I. 40.4, s. c. An act presupposes its agent. -/
theorem paternity_precedes_the_action_in_thought_if_it_constitutes_the_agent_from_whom_the_action_proceeds
    (Kind : Type)
    (paternity father generation : Kind)
    (constitutes actOf before : Kind → Kind → Prop)
    (subject : constitutes paternity father)
    (action : actOf generation father)
    (agentOrder : ∀ f p, constitutes f p → before f p)
    (actionOrder : ∀ a p, actOf a p → before p a)
    (chain : ∀ a b c, before a b → before b c → before a c)
    : before paternity generation ∧ before father generation := by
  have first := agentOrder _ _ subject
  have second := actionOrder _ _ action
  exact ⟨chain _ _ _ first second,second⟩

/-- ST I. 40.4, co. The alternative account. -/
theorem when_relations_merely_manifest_prior_subjects_the_account_has_no_constitutive_reversal_to_balance_priority_of_the_act
    (Kind : Type)
    (manifesting constituting : Kind)
    (formOfSubject : Kind → Prop)
    (actionFirst agentFirst : Kind → Prop)
    (positions : ¬ formOfSubject manifesting ∧ formOfSubject constituting)
    (onlyDiscloses : ∀ v, ¬ formOfSubject v → actionFirst v)
    (buildsAgent : ∀ v, formOfSubject v → agentFirst v)
    : (actionFirst manifesting ∧ agentFirst constituting) ∧ manifesting ≠ constituting := ⟨⟨onlyDiscloses _ positions.1,buildsAgent _ positions.2⟩,fun e => positions.1 (e.symm ▸ positions.2)⟩

/-- ST I. 40.4, co. The passive order. -/
theorem birth_and_passive_procession_precede_the_constitutive_properties_of_the_persons_reached_by_those_origins
    (Kind : Type)
    (birth procession filiation spiritProperty son spirit : Kind)
    (wayTo constitutedBy before : Kind → Kind → Prop)
    (paths : wayTo birth son ∧ wayTo procession spirit)
    (grounds : constitutedBy son filiation ∧ constitutedBy spirit spiritProperty)
    (orderRule : ∀ originPath p r, wayTo originPath p → constitutedBy p r → before originPath r)
    : before birth filiation ∧ before procession spiritProperty := ⟨orderRule _ _ _ paths.1 grounds.1,orderRule _ _ _ paths.2 grounds.2⟩

/-- ST I. 40.4, co. An active origin and a common property. -/
theorem active_spiration_precedes_its_common_unnamed_relation_without_constituting_either_actor_by_that_relation
    (Person Kind : Type)
    (father son : Person)
    (act commonProperty : Kind)
    (bears : Kind → Person → Prop)
    (founded before : Kind → Kind → Prop)
    (both : bears commonProperty father ∧ bears commonProperty son)
    (persons : father ≠ son)
    (foundation : founded commonProperty act)
    (orderRule : ∀ r a, founded r a → before a r)
    : before act commonProperty ∧ ¬ (∀ p q, bears commonProperty p → bears commonProperty q → p = q) := ⟨orderRule _ _ foundation,fun only => persons (only _ _ both.1 both.2)⟩

/-- ST I. 40.4, co. One paternity under two accounts. -/
theorem generation_precedes_paternity_as_relative_while_paternity_as_constituting_the_father_precedes_generation
    (Kind : Type)
    (paternalForm generation paternalRelation : Kind)
    (before : Kind → Kind → Prop)
    (agent : before paternalForm generation)
    (ground : before generation paternalRelation)
    (transitive : ∀ a b c, before a b → before b c → before a c)
    (strict : ∀ a, ¬ before a a)
    : before paternalForm paternalRelation ∧ paternalForm ≠ paternalRelation ∧ ¬ before paternalRelation paternalForm := by
  have line := transitive _ _ _ agent ground
  exact ⟨line,fun e => strict _ (e ▸ line),fun reverse => strict _ (transitive _ _ _ line reverse)⟩

/-- ST I. 40.4, ad 1 In which sense because he begets is true. -/
theorem lombards_same_bearer_allows_two_explanatory_orders_because_father_signifies_more_than_the_relation_alone
    (Kind : Type)
    (fatherName begetting relativeUse subsistingUse : Kind)
    (denotesBearer propertyOnly : Kind → Prop)
    (before : Kind → Kind → Prop)
    (personal : denotesBearer fatherName)
    (limitation : ∀ n, propertyOnly n → ¬ denotesBearer n)
    (relation : before begetting relativeUse)
    (constitution : before subsistingUse begetting)
    (asymmetry : ∀ x y, before x y → ¬ before y x)
    : ¬ propertyOnly fatherName ∧ (before begetting relativeUse ∧ before subsistingUse begetting) ∧ relativeUse ≠ subsistingUse := by
  have richer := Lombard.a_name_designating_a_bearer_cannot_be_a_property_only_sign fatherName propertyOnly denotesBearer personal limitation
  exact ⟨richer,⟨relation,constitution⟩,fun e => asymmetry _ _ relation (e.symm ▸ constitution)⟩

/-- ST I. 40.4, ad 2 What the argument from equality establishes. -/
theorem the_rule_about_a_relations_foundation_addresses_only_the_relational_account
    (Kind : Type)
    (act relation form : Kind)
    (founded before : Kind → Kind → Prop)
    (relative : founded relation act)
    (principle : ∀ r a, founded r a → before a r)
    (agent : before form act)
    (strict : ∀ a b, before a b → ¬ before b a)
    : before act relation ∧ ¬ before act form ∧ ¬ (∀ x, before act x) := by
  have no := strict _ _ agent
  exact ⟨principle _ _ relative,no,fun universal => no (universal form)⟩

/-- ST I. 40.4, ad 3 Why birth and begetting differ here. -/
theorem the_path_to_the_son_and_the_action_from_the_father_have_opposite_relations_to_their_personal_grounds
    (Kind : Type)
    (birth filiation generation paternity : Kind)
    (before : Kind → Kind → Prop)
    (terminus : before birth filiation)
    (source : before paternity generation)
    (orderRule : ∀ x y, before x y → ¬ before y x)
    : (before birth filiation ∧ before paternity generation) ∧ ¬ (before birth filiation → before generation paternity) := ⟨⟨terminus,source⟩,fun symmetry => orderRule _ _ source (symmetry terminus)⟩

end Aquinas.Prima
