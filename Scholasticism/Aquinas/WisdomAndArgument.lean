import Scholasticism.Aquinas.SacredDoctrine

namespace Aquinas.WisdomAndArgument

/-- I.1.6 arg. 1, s.c., co., ad 1. A wisdom received from the highest
    wisdom can order inferior disciplines. The relation of receiving a
    principle from God does not place a human science above it. -/
theorem divine_instruction_can_underlie_a_wisdom_that_orders_human_knowledge {D : Type}
    (divine doctrine : D) (human : D → Prop) (orders : D → D → Prop)
    (received : orders divine doctrine) (highest : ∀ d, orders d doctrine → d = divine)
    (uncreated : ¬ human divine) (wisdom : ∀ d, human d → orders doctrine d) :
    orders divine doctrine ∧ (∀ d, human d → orders doctrine d) ∧ ¬ ∃ d, human d ∧ orders d doctrine :=
  ⟨received,wisdom,fun ⟨d,h,source⟩ => uncreated (highest d source ▸ h)⟩

/-- I.1.6 arg. 2 and ad 2. Incompatibility with a true revealed judgment
    excludes a conflicting claim. Judging that incompatibility need not
    supply a demonstration of an independent discipline's first principle. -/
theorem judging_a_conflict_does_not_require_demonstrating_another_sciences_principles {C : Type}
    (p q : C) (revealed trueOf provedHere : C → Prop) (conflict : C → C → Prop)
    (given : revealed p) (sound : ∀ c, revealed c → trueOf c)
    (opposed : conflict p q) (inconsistent : ∀ a b, conflict a b → trueOf a → ¬ trueOf b)
    (other : ∃ c, trueOf c ∧ ¬ provedHere c) : ¬ trueOf q ∧ ¬ (∀ c, trueOf c → provedHere c) := by
  obtain ⟨c,hc,hp⟩ := other
  exact ⟨inconsistent _ _ opposed (sound _ given),fun all => hp (all c hc)⟩

/-- I.1.6 arg. 3 and ad 3. Someone trained in moral reasoning can judge
    an act correctly without possessing the habit by inclination. The
    two ways of judging leave room for acquired and infused wisdom. -/
theorem a_reasoned_judgment_does_not_entail_possession_of_the_virtue :
    ∃ (understands inclined judges : Bool → Prop),
      (∀ p, understands p ∨ inclined p → judges p) ∧ understands false ∧
      ¬ inclined false ∧ inclined true ∧ judges false ∧ judges true :=
  ⟨fun p => p = false,fun p => p = true,fun _ => True,fun _ _ => True.intro,
    rfl,Bool.noConfusion,rfl,True.intro,True.intro⟩

/-- I.1.7 arg. 1 and ad 1. An effect may identify its cause under a
    description sufficient to infer a property, while leaving its essence
    undefined. The effect supplies the middle term of this inference. -/
theorem an_effect_can_supply_a_demonstrative_middle_without_an_essential_definition {C E : Type}
    (cause : C) (effect : E) (produces : C → E → Prop) (hasPower defined : C → Prop)
    (observed : produces cause effect) (required : ∀ c, produces c effect → hasPower c)
    (hidden : ¬ defined cause) : hasPower cause ∧ ¬ defined cause :=
  ⟨required _ observed,hidden⟩

/-- I.1.7 arg. 2 and ad 2. Entering the scope by order to a principle
    is distinct from being a part, species or accident of that principle. -/
theorem reference_to_god_can_include_a_creature_without_making_it_a_part {T : Type}
    (god creature : T) (related enters partOf : T → T → Prop) (order : related creature god)
    (field : ∀ t, related t god → enters t god) (other : ¬ partOf creature god) :
    enters creature god ∧ ¬ (∀ t, enters t god → partOf t god) :=
  ⟨field _ order,fun all => other (all _ (field _ order))⟩

/-- I.1.7 s.c. and co., second argument. A science takes its subject
    from the principles in which, on Aquinas's account, its conclusions
    are virtually contained. The articles of faith concern God. -/
theorem the_subject_of_the_articles_identifies_the_subject_of_the_science {S : Type}
    (god : S) (articlesSubject scienceSubject : S)
    (faith : articlesSubject = god) (sameSubject : scienceSubject = articlesSubject) :
    scienceSubject = god := sameSubject.trans faith

/-- I.1.8 arg. 1 and ad 1. The use of a received article in argument
    has a direction. A conclusion can follow from an undemonstrated
    principle without providing a demonstration of that principle. -/
theorem argument_from_an_article_need_not_demonstrate_the_article :
    ∃ (article conclusion : Bool) (premise derived : Bool → Prop) (follows : Bool → Bool → Prop),
      premise article ∧ follows article conclusion ∧ derived conclusion ∧ ¬ derived article :=
  ⟨false,true,fun p => p = false,fun p => p = true,fun a b => a = false ∧ b = true,
    rfl,⟨rfl,rfl⟩,rfl,Bool.noConfusion⟩

/-- I.1.8 co. Paul reasons from Christ's resurrection to the common
    resurrection (1 Cor. 15). With a conceded article the conclusion is
    available. Sound demonstration cannot establish its contrary, on the
    separate premise of revelation's truth. -/
theorem a_conceded_resurrection_article_can_support_a_further_conclusion {C : Type}
    (christ general : C) (article accepted trueOf demonstrated : C → Prop)
    (contrary : C → C) (follows : C → C → Prop)
    (faith : ∀ p, article p → trueOf p) (sound : ∀ p, demonstrated p → trueOf p)
    (incompatible : ∀ p, trueOf p → ¬ trueOf (contrary p))
    (infer : ∀ p q, accepted p → follows p q → accepted q)
    (given : article christ) (conceded : accepted christ) (paul : follows christ general) :
    accepted general ∧ ¬ demonstrated (contrary christ) := by
  obtain ⟨fromArticle,noContrary⟩ := Aquinas.SacredDoctrine.argument_from_articles
    article accepted trueOf demonstrated contrary follows faith sound incompatible infer
  exact ⟨fromArticle _ _ given conceded paul,noContrary _ given⟩

/-- I.1.8 co. Without any admitted article, no initial premise of this
    specific kind of disputation can be selected. A putative
    counterdemonstration may still be assessed for truth preservation. -/
theorem withholding_all_articles_leaves_no_shared_article_as_starting_point {C : Type}
    (article admits : C → Prop) (refusal : ∀ p, article p → ¬ admits p) :
    ¬ ∃ p, article p ∧ admits p := fun ⟨p,a,h⟩ => refusal p a h

inductive Witness where | canonical | doctor | philosopher
  deriving DecidableEq

def properSource : Witness → Bool
  | .philosopher => false
  | _ => true

def necessaryWarrant : Witness → Bool
  | .canonical => true
  | _ => false

/-- I.1.8 arg. 2 and ad 2. Canonical revelation, other ecclesiastical
    authorities and philosophical testimony have three distinct profiles.
    Being an authority proper to theology does not by itself entail
    supplying a necessary argument. -/
theorem canonical_fathers_and_philosophers_have_distinct_evidential_roles :
    (∀ w, necessaryWarrant w = true → properSource w = true) ∧
    (properSource .doctor = true ∧ necessaryWarrant .doctor = false) ∧
    (properSource .philosopher = false ∧ necessaryWarrant .philosopher = false) ∧
    necessaryWarrant .canonical = true := by
  refine ⟨?_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  intro w
  cases w <;> decide

/-- I.1.8 s.c. Titus states what a bishop adhering to faithful teaching must
    be able to do. The duty of answering contradiction supplies an actual
    role for argument in the teaching office. -/
theorem correction_of_contradiction_has_a_place_in_the_teaching_office {P : Type}
    (bishop : P) (holdsTeaching exhorts rebuts usesArgument : P → Prop) (faithful : holdsTeaching bishop)
    (charge : ∀ p, holdsTeaching p → exhorts p ∧ rebuts p)
    (means : ∀ p, rebuts p → usesArgument p) :
    exhorts bishop ∧ usesArgument bishop := ⟨(charge _ faithful).1,means _ (charge _ faithful).2⟩

/-- I.1.6 s.c. Deuteronomy identifies the law as wisdom before the
    peoples. An attribution to this instruction suffices to exhibit some
    instruction in the scope of theology to which wisdom is attributed. -/
theorem the_law_witnesses_wisdom_among_the_things_taught {T : Type} (law : T)
    (calledWisdom belongs : T → Prop) (testimony : calledWisdom law) (scope : belongs law) :
    ¬ (∀ x, belongs x → ¬ calledWisdom x) := fun denial => denial law scope testimony

/-- I.1.7 s.c. The name theology identifies discourse about God. The
    inference from a name to a scientific subject requires that its named
    topic be the topic the discipline principally treats. -/
theorem the_name_theology_points_to_its_subject_given_the_principal_topic {T : Type} (god : T)
    (named principal subject : T → Prop) (etymology : named god)
    (reference : ∀ t, named t → principal t) (criterion : ∀ t, principal t → subject t) :
    subject god := criterion god (reference god etymology)

end Aquinas.WisdomAndArgument
