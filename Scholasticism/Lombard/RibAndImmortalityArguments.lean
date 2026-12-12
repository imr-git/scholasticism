import Scholasticism.Lombard.ImageSoulAndParadiseArguments
namespace Lombard

/-- II.18.1. SCTA pl-l2d18c1-d1e116, pl-l2d18c1-d1e119. The moral conclusion requires the normative premise in addition to common human descent. -/
theorem a_common_ancestor_supplies_the_ground_of_the_duty_of_mutual_love {Person : Type}
    (ancestor : Person)
    (human : Person → Prop)
    (descends owesLove : Person → Person → Prop)
    (origin : ∀ p, human p → descends p ancestor)
    (kinship : ∀ x y p, descends x p → descends y p → owesLove x y) :
    ∀ x y, human x → human y → owesLove x y := by
  intro x y hx hy
  exact kinship x y ancestor (origin x hx) (origin y hy)

/-- II.18.4. SCTA pl-l2d18c4-d1e108, pl-l2d18c4-d1e111. The exterior-addition hypothesis conflicts with the criterion for naming a principal material source. -/
theorem an_external_majority_of_material_would_displace_the_rib_as_principal_source {Material : Type}
    (rib exterior : Material)
    (added : Prop)
    (more : Material → Material → Prop)
    (principal : Material → Prop)
    (scripture : principal rib)
    (greatness : added → more exterior rib)
    (criterion : ∀ x y, more x y → ¬ principal y) :
    ¬ added := by
  intro additional
  exact criterion exterior rib (greatness additional) scripture

/-- II.18.4. SCTA pl-l2d18c4-d1e114. The existing rib mediates the angelic action, as the existing seed mediates the act discussed in II.7. -/
theorem angelic_ministry_with_the_rib_does_not_make_the_angel_creator {Act Material : Type}
    (service : Act)
    (rib : Material)
    (uses : Act → Material → Prop)
    (fromNothing minister : Act → Prop)
    (ribSupplied : uses service rib)
    (creation : ∀ a, fromNothing a → ∀ material, ¬ uses a material)
    (agency : minister service) :
    minister service ∧ ¬ fromNothing service := by
  exact ⟨agency, seed_mediation_is_not_creation_from_nothing service uses fromNothing ⟨rib, ribSupplied⟩ creation⟩

/-- II.18.5–6. SCTA pl-l2d18c5-d1e108, pl-l2d18c5-d1e113, pl-l2d18c6-d1e108, pl-l2d18c6-d1e111. A divinely ordered effect can fall outside the seminal course. -/
theorem a_divinely_ordered_effect_can_exceed_the_course_fixed_in_created_causes {Effect : Type}
    (formation : Effect)
    (ordered receptive seminal ordinary : Effect → Prop)
    (decree : ordered formation)
    (capacity : receptive formation)
    (hidden : ¬ seminal formation)
    (course : ∀ e, ordinary e → seminal e) :
    (ordered formation ∧ receptive formation) ∧ ¬ ordinary formation := by
  exact ⟨⟨decree, capacity⟩, fun natural => hidden (course formation natural)⟩

/-- II.18.7. SCTA pl-l2d18c7-d1e108, pl-l2d18c7-d1e111, pl-l2d18c7-d1e114, pl-l2d18c7-d1e118. Distinguish formation of the body from creation of the soul. -/
theorem derivation_of_the_body_does_not_entail_derivation_of_the_soul {Human : Type}
    (eve : Human)
    (derivedBody derivedSoul immediate : Human → Prop)
    (rib : derivedBody eve)
    (created : immediate eve)
    (fresh : ∀ p, immediate p → ¬ derivedSoul p) :
    ¬ (∀ p, derivedBody p → derivedSoul p) := by
  intro transfer
  exact fresh eve created (transfer eve rib)

/-- II.19.1–3. SCTA pl-l2d19c1-d1e114, pl-l2d19c2-d1e108, pl-l2d19c2-d1e113, pl-l2d19c2-d1e116, pl-l2d19c3-d1e108, pl-l2d19c3-d1e113. Food dependence is compatible with an open course of survival. -/
theorem bodily_need_for_food_does_not_entail_the_postlapsarian_necessity_of_death {Course : Type}
    (innocent risen needsFood dies : Course → Prop)
    (survival : ∃ c, innocent c ∧ ¬ dies c)
    (animal : ∀ c, innocent c → needsFood c)
    (spiritual : ∀ c, risen c → ¬ needsFood c) :
    (∃ c, needsFood c ∧ ¬ dies c) ∧ ¬ (∃ c, risen c ∧ needsFood c) := by
  obtain ⟨c, first, survives⟩ := survival
  exact ⟨⟨c, animal c first, survives⟩, fun ⟨r, state, hunger⟩ => spiritual r state hunger⟩

/-- II.19.4–5. SCTA pl-l2d19c4-d1e124, pl-l2d19c5-d1e108, pl-l2d19c5-d1e111, pl-l2d19c5-d1e114, pl-l2d19c5-d1e118. After bracketing the command, an abstinent surviving course decides against strict necessity. -/
theorem survival_without_the_tree_is_the_test_of_its_necessity {Course : Type}
    (uncommanded eats survives dies : Course → Prop)
    (life : ∀ c, (¬ dies c) ↔ survives c) :
    (∀ c, uncommanded c → survives c → eats c) ↔ ¬ (∃ c, uncommanded c ∧ ¬ dies c ∧ ¬ eats c) := by
  constructor
  · intro necessary witness
    obtain ⟨c, free, lives, abstains⟩ := witness
    exact abstains (necessary c free ((life c).1 lives))
  · intro excluded c free lives
    by_contra abstains
    exact excluded ⟨c, free, (life c).2 lives, abstains⟩

/-- II.19.6. SCTA pl-l2d19c6-d1e110, pl-l2d19c6-d1e115, pl-l2d19c6-d1e119, pl-l2d19c6-d1e122. The proposed reconciliation separates temporary preservation from confirmation. -/
theorem preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably {State : Type}
    (first : State)
    (nourished maintained canDie confirmed : State → Prop)
    (ordinary : nourished first)
    (nutrition : ∀ s, nourished s → maintained s)
    (mutable : canDie first)
    (confirmation : ∀ s, confirmed s → ¬ canDie s) :
    maintained first ∧ ¬ confirmed first := by
  exact ⟨nutrition first ordinary, fun h => confirmation first h mutable⟩

/-- The choice of the side (II.18 c.2). SCTA pl-l2d18c2-d1e108. In the threefold symbolic comparison only the side remains when neither domination nor servitude is the intended relation. -/
theorem the_side_is_the_fitting_sign_when_rule_and_servitude_are_both_excluded {Part : Type}
    (head foot side selected : Part)
    (rule servitude : Part → Prop)
    (alternatives : selected = head ∨ selected = foot ∨ selected = side)
    (headSign : rule head)
    (footSign : servitude foot)
    (companion : ¬ rule selected ∧ ¬ servitude selected) :
    selected = side := by
  rcases alternatives with h | h | h
  · exact False.elim (companion.1 (h ▸ headSign))
  · exact False.elim (companion.2 (h ▸ footSign))
  · exact h

/-- II.18. Augustine’s plural primordial causes is referred to effects, with a distinct restricted application to created causal seeds. SCTA pl-l2d18c5-d1e113. -/
theorem many_created_effects_can_have_one_principal_source_while_their_created_principles_remain_dependent {Effect Cause : Type}
    (grain fruit : Effect)
    (divine seed : Cause)
    (principal : Effect → Cause)
    (priorTo : Cause → Cause → Prop)
    (different : grain ≠ fruit)
    (single : ∀ e, principal e = divine)
    (dependent : priorTo divine seed)
    (first : ∀ c, ¬ priorTo c divine) :
    (grain ≠ fruit ∧ principal grain = principal fruit) ∧ seed ≠ divine ∧ ¬ (∀ c, ¬ priorTo c seed) := by
  have shared := (single grain).trans (single fruit).symm
  exact ⟨⟨different, shared⟩, fun same => first divine (same ▸ dependent), fun primordial => primordial divine dependent⟩

/-- II.18. The sacramental exegesis distinguishes blood and water by their respective effects. The same distinction is used again in IV.8 c.2. SCTA pl-l2d18c3-d1e108. -/
theorem redemption_and_cleansing_distinguish_the_two_signs_from_christs_side {Sign Effect : Type}
    (blood water : Sign)
    (redemption cleansing : Effect)
    (signifies : Sign → Effect)
    (effects : signifies blood = redemption ∧ signifies water = cleansing)
    (different : redemption ≠ cleansing) :
    signifies blood ≠ signifies water ∧ blood ≠ water := by
  have gifts : signifies blood ≠ signifies water := fun same => different (effects.1.symm.trans (same.trans effects.2))
  exact ⟨gifts, fun same => gifts (congrArg signifies same)⟩

/-- II.18. The literal narrative describes an opened side without an awakening. The interpretation joins the formation of Eve to the formation of the Church from what flows from Christ’s side, with redemption and washing identified. SCTA pl-l2d18c3-d1e108. -/
theorem the_opened_side_signifies_the_church_through_two_distinct_sacramental_effects {Source Sign Effect : Type}
    (christsSide : Source)
    (blood water : Sign)
    (redemption cleansing : Effect)
    (flowsFrom : Sign → Source)
    (signifies : Sign → Effect)
    (formsChurchThrough : Source → Sign → Prop)
    (oneSide : flowsFrom blood = christsSide ∧ flowsFrom water = christsSide)
    (effects : signifies blood = redemption ∧ signifies water = cleansing)
    (different : redemption ≠ cleansing)
    (sacraments : formsChurchThrough christsSide blood ∧ formsChurchThrough christsSide water) :
    flowsFrom blood = flowsFrom water ∧ blood ≠ water ∧ (∃ first second, first ≠ second ∧ formsChurchThrough christsSide first ∧ formsChurchThrough christsSide second ∧ signifies first ≠ signifies second) := by
  have distinction := redemption_and_cleansing_distinguish_the_two_signs_from_christs_side blood water redemption cleansing signifies effects different
  exact ⟨oneSide.1.trans oneSide.2.symm, distinction.2, ⟨blood, water, distinction.2, sacraments.1, sacraments.2, distinction.1⟩⟩

/-- II.18. The Genesis narrative supplies the derivation of the woman from the first man. With the later generation of the rest from the first pair, the human lineage has a unique common root. The account of posterity and the first man’s lack of a human progenitor are stated separately. SCTA pl-l2d18c1-d1e108. -/
theorem the_first_couple_and_their_posterity_have_one_human_root_on_the_masters_reading_of_genesis {Person : Type}
    (adam eve : Person)
    (human : Person → Prop)
    (lineage : Person → Person → Prop)
    (first : human adam)
    (self : lineage adam adam)
    (rib : lineage eve adam)
    (posterity : ∀ p, human p → p = adam ∨ p = eve ∨ lineage p adam ∨ lineage p eve)
    (through : ∀ p q r, lineage p q → lineage q r → lineage p r)
    (noPrior : ∀ q, lineage adam q → q = adam) :
    (∀ p, human p → lineage p adam) ∧ (∀ q, (∀ p, human p → lineage p q) → q = adam) := by
  constructor
  · intro p hp
    rcases posterity p hp with rfl | rfl | already | maternal
    · exact self
    · exact rib
    · exact already
    · exact through p eve adam maternal rib
  · intro candidate common
    exact noPrior candidate (common adam first)

/-- II.18. Hugh and the Master compare one principle of human generation with the one principle of creation of all things. The human receives this dignity as a gift. An independent creative principle does not follow from it, and the rival principle desired by the devil is not obtained. SCTA pl-l2d18c1-d1e119. -/
theorem the_granted_principle_of_human_generation_does_not_make_either_adam_or_the_tempter_a_second_creator {Being : Type}
    (god adam tempter : Being)
    (human creature desiresRival : Being → Prop)
    (lineage creates : Being → Being → Prop)
    (humanRoot : ∀ b, human b → lineage b adam)
    (created : creature adam ∧ creature tempter)
    (firstCause : ∀ b, creature b → creates god b)
    (noSelf : ∀ b, ¬ creates b b)
    (aspiration : desiresRival tempter) :
    (∀ b, human b → lineage b adam) ∧ (creates god adam ∧ creates god tempter) ∧ (¬ (∀ b, creature b → creates adam b)) ∧ (desiresRival tempter ∧ ¬ (∀ b, creature b → creates tempter b)) ∧ (adam ≠ god ∧ tempter ≠ god) := by
  have adamMade := firstCause adam created.1
  have tempterMade := firstCause tempter created.2
  refine ⟨humanRoot,⟨adamMade,tempterMade⟩,fun rival => noSelf adam (rival adam created.1),
    ⟨aspiration,fun rival => noSelf tempter (rival tempter created.2)⟩,?_,?_⟩
  · intro same
    exact noSelf adam (same ▸ adamMade)
  · intro same
    exact noSelf tempter (same ▸ tempterMade)

/-- II.18. Lombard joins recognition of common kinship to the duty to love one another as one. Augustine treats remembrance of the first parent as a remedy or safeguard against discord; it does not ensure that every pair is already in concord. SCTA pl-l2d18c1-d1e119. -/
theorem the_shared_lineage_of_the_first_couple_and_their_children_extends_the_duty_of_love_across_both_lines {Person : Type}
    (adam eve : Person)
    (human : Person → Prop)
    (lineage : Person → Person → Prop)
    (owesLove : Person → Person → Prop)
    (first : human adam)
    (self : lineage adam adam)
    (rib : lineage eve adam)
    (posterity : ∀ p, human p → p = adam ∨ p = eve ∨ lineage p adam ∨ lineage p eve)
    (through : ∀ p q r, lineage p q → lineage q r → lineage p r)
    (noPrior : ∀ q, lineage adam q → q = adam)
    (kinship : ∀ p q root, lineage p root → lineage q root → owesLove p q) :
    (∀ q, (∀ p, human p → lineage p q) → q = adam) ∧ (∀ p q, human p → human q → owesLove p q) := by
  have family := the_first_couple_and_their_posterity_have_one_human_root_on_the_masters_reading_of_genesis adam eve human lineage first self rib posterity through noPrior
  exact ⟨family.2,a_common_ancestor_supplies_the_ground_of_the_duty_of_mutual_love adam human lineage owesLove family.1 kinship⟩

/-- II.19. The quoted argument belongs to Bede on Genesis 1:29–30. A printed Bede text has posset non mori. Rusch’s marginal gloss and Lombard’s main text put non before posset, and Brady’s apparatus records the transposition. On the same nonempty range of obedient courses, no death entails an available survival, but not conversely. SCTA pl-l2d19c6-d1e110. -/
theorem being_able_to_avoid_death_and_being_unable_to_die_under_an_obedience_condition_have_different_modal_force {Course : Type}
    (obedient dies : Course → Prop)
    (openCase : ∃ x, obedient x) :
    ((∀ x, obedient x → ¬ dies x) → (∃ x, obedient x ∧ ¬ dies x)) ∧ ((∃ x, obedient x ∧ ¬ dies x) → (∃ x, obedient x ∧ dies x) → ((∃ x y, obedient x ∧ ¬ dies x ∧ obedient y ∧ dies y ∧ x ≠ y) ∧ ¬ (∀ x, obedient x → ¬ dies x))) ∧ ((∀ x, obedient x → ¬ dies x) → ¬ (∃ x, obedient x ∧ dies x)) := by
  constructor
  · intro cannot
    obtain ⟨x,h⟩ := openCase
    exact ⟨x,h,cannot x h⟩
  constructor
  · intro survives death
    obtain ⟨x,h,safe⟩ := survives
    obtain ⟨y,k,ends⟩ := death
    have different : x ≠ y := fun eq => safe (eq.symm ▸ ends)
    exact ⟨⟨x,y,h,safe,k,ends,different⟩, fun all => (all y k) ends⟩
  · intro cannot death
    obtain ⟨x,h,ends⟩ := death
    exact cannot x h ends

/-- II.19. Bede’s continuation, retained in Rusch but not in Lombard’s excerpt, answers an apparent objection from the angels eating with patriarchs and Christ eating after the resurrection. The former act accommodates their hosts; the latter attests the reality of Christ’s flesh. The occurrence of eating is not itself the bodily need for food. SCTA pl-l2d19c6-d1e110. -/
theorem the_risen_christ_eating_to_show_his_flesh_does_not_restore_the_original_need_for_bodily_replenishment {State : Type}
    (first risenChrist : State)
    (innocent risen needsFood dies eats showsFlesh : State → Prop)
    (original : innocent first ∧ ¬ dies first)
    (animal : ∀ x, innocent x → needsFood x)
    (finality : ∀ x, risen x → ¬ needsFood x)
    (resurrection : risen risenChrist)
    (meal : eats risenChrist)
    (manifest : showsFlesh risenChrist) :
    (needsFood first ∧ ¬ dies first) ∧ (eats risenChrist ∧ showsFlesh risenChrist ∧ ¬ needsFood risenChrist) ∧ ¬ (∀ x, eats x → needsFood x) := by
  have classes := bodily_need_for_food_does_not_entail_the_postlapsarian_necessity_of_death innocent risen needsFood dies ⟨first,original⟩ animal finality
  have noNeed : ¬ needsFood risenChrist := fun h => classes.2 ⟨risenChrist,resurrection,h⟩
  exact ⟨⟨animal first original.1,original.2⟩,⟨meal,manifest,noNeed⟩,fun every => noNeed (every risenChrist meal)⟩

/-- II.19. The cited passage juxtaposes ordinary nourishment, growth and descendants with a later eating at God’s command. In the reported interpretation the latter marks complete immortality without subsequent dietary need. The Master expressly asks how the account coheres with Augustine’s earlier attribution of immortality to the tree. SCTA pl-l2d19c6-d1e115. -/
theorem the_commanded_final_eating_in_bedes_account_marks_a_transition_which_ordinary_food_does_not_produce {Stage : Type}
    (initial completed : Stage)
    (nourished maintained canDie confirmed needsFood commandedEating : Stage → Prop)
    (ordinary : nourished initial)
    (support : ∀ t, nourished t → maintained t)
    (exposure : canDie initial)
    (irrevocable : ∀ t, confirmed t → ¬ canDie t)
    (prior : needsFood initial)
    (command : commandedEating completed)
    (completion : ∀ t, commandedEating t → confirmed t)
    (full : ∀ t, confirmed t → ¬ needsFood t) :
    (maintained initial ∧ needsFood initial ∧ ¬ confirmed initial) ∧ (confirmed completed ∧ ¬ needsFood completed ∧ ¬ canDie completed) ∧ initial ≠ completed := by
  have first := preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably initial nourished maintained canDie confirmed ordinary support exposure irrevocable
  have last := completion completed command
  exact ⟨⟨first.1,prior,first.2⟩,⟨last,full completed last,irrevocable completed last⟩,fun same => first.2 (same.symm ▸ last)⟩

/-- II.19. Augustine actually makes the ordinariness of Elijah’s bread compatible with an extraordinary effect lasting forty days. The example answers an impossibility claim about a corporeal vehicle; its fixed duration does not establish the duration of the tree’s effect. Lombard cites the hidden health-giving efficacy and omits the biblical examples. SCTA pl-l2d19c6-d1e119. -/
theorem augustines_appeal_to_elijah_discerns_an_extraordinary_power_of_nourishing_food_without_deducing_the_duration_of_the_trees_effect {Food : Type}
    (bread tree : Food)
    (bodily speciallyStrengthens : Food → Prop)
    (ordinaryDuration actualDuration : Food → Nat)
    (foods : bodily bread ∧ bodily tree)
    (testimony : actualDuration bread = 40)
    (usual : ordinaryDuration bread < 40)
    (special : ∀ f, ordinaryDuration f < actualDuration f → speciallyStrengthens f)
    (treeCase : speciallyStrengthens tree) :
    (bodily bread ∧ speciallyStrengthens bread ∧ actualDuration bread = 40) ∧ ¬ (∀ f, bodily f → actualDuration f ≤ ordinaryDuration f) ∧ (bodily tree ∧ speciallyStrengthens tree) := by
  have longer : ordinaryDuration bread < actualDuration bread := testimony.symm ▸ usual
  have beyond := special bread longer
  exact ⟨⟨foods.1,beyond,testimony⟩,fun impossible => (Nat.not_le_of_gt longer) (impossible bread foods.1),foods.2,treeCase⟩

/-- II.18. Augustine IX.17.31 and 18.34 reserve what will actually happen to the divine determination. The creature allows the formation from the side but does not determine this course. Distinct domains of admissible courses exhibit the force of that claim. SCTA pl-l2d18c6-d1e111. -/
theorem the_possibility_given_to_the_first_creation_and_the_determination_in_the_divine_counsel_quantify_over_different_courses {Course : Type}
    (actual alternative : Course)
    (admissible fixedByCounsel fromSide : Course → Prop)
    (first : admissible actual ∧ fromSide actual)
    (other : admissible alternative ∧ ¬ fromSide alternative)
    (chosen : fixedByCounsel actual)
    (determinate : ∀ h, fixedByCounsel h → fromSide h)
    (consistent : ∀ h, fixedByCounsel h → admissible h) :
    (∃ h, admissible h ∧ fromSide h) ∧ ¬ (∀ h, admissible h → fromSide h) ∧ (∃ h, fixedByCounsel h ∧ fromSide h) ∧ (∀ h, fixedByCounsel h → admissible h ∧ fromSide h) ∧ ¬ fixedByCounsel alternative := by
  exact ⟨⟨actual,first⟩,fun all => other.2 (all alternative other.1),⟨actual,chosen,determinate actual chosen⟩,fun h counsel => ⟨consistent h counsel,determinate h counsel⟩,fun alt => other.2 (determinate alternative alt)⟩

/-- II.18. The Master distinguishes the operation on which natures depend for existence from their governance in a particular sign. Aaron’s dry staff, an aged woman giving birth after prior barrenness, and the speaking animal exemplify effects outside the ordinary created course. SCTA pl-l2d18c6-d1e111. -/
theorem sustaining_the_nature_and_governing_it_to_an_extraordinary_sign_answer_different_questions_about_the_same_subject {Effect Subject : Type}
    (blossoming growth : Effect)
    (staff tree : Subject)
    (dependsOn : Effect → Subject → Prop)
    (subsists : Subject → Prop)
    (ordered receptive seminal ordinary sign : Effect → Prop)
    (objects : dependsOn blossoming staff ∧ dependsOn growth tree)
    (sustaining : ∀ e b, dependsOn e b → subsists b)
    (decree : ordered blossoming)
    (capacity : receptive blossoming)
    (exceptional : ¬ seminal blossoming)
    (course : ∀ e, ordinary e → seminal e)
    (natural : ordinary growth)
    (meaning : sign blossoming) :
    (subsists staff ∧ subsists tree) ∧ (sign blossoming ∧ ordered blossoming ∧ ¬ ordinary blossoming ∧ ordinary growth) ∧ ¬ (∀ e b, dependsOn e b → subsists b → ordinary e) ∧ blossoming ≠ growth := by
  have difference := a_divinely_ordered_effect_can_exceed_the_course_fixed_in_created_causes blossoming ordered receptive seminal ordinary decree capacity exceptional course
  have staffExists := sustaining blossoming staff objects.1
  have treeExists := sustaining growth tree objects.2
  exact ⟨⟨staffExists,treeExists⟩,⟨meaning,difference.1.1,difference.2,natural⟩,fun general => difference.2 (general blossoming staff objects.1 staffExists),fun same => difference.2 (same ▸ natural)⟩

/-- II.18. In the Pauline commentary on Ephesians 3:9 the Master makes Augustine’s contrast explicit: Levi was hidden in Abraham by ordinary descent, while the extraordinary formation that signifies grace is hidden in the divine disposition. Identical language of hiddenness cannot yield an identical causal location. SCTA pl-l2d18c6-d1e111. -/
theorem the_causes_hidden_in_worldly_descent_and_the_hidden_cause_of_the_sign_of_grace_need_different_premises {Effect : Type}
    (levi formation : Effect)
    (ordained naturallyRooted ordinary heraldsGrace hidden : Effect → Prop)
    (ancestry : ordinary levi ∧ hidden levi)
    (createdCause : ∀ e, ordinary e → naturallyRooted e)
    (sign : heraldsGrace formation ∧ hidden formation)
    (unusual : ¬ naturallyRooted formation)
    (governed : ordained formation) :
    (hidden levi ∧ naturallyRooted levi) ∧ (hidden formation ∧ heraldsGrace formation ∧ ordained formation ∧ ¬ ordinary formation) ∧ levi ≠ formation ∧ ¬ (∀ e, hidden e → naturallyRooted e) := by
  have root := createdCause levi ancestry.1
  have outside : ¬ ordinary formation := fun known => unusual (createdCause formation known)
  exact ⟨⟨ancestry.2,root⟩,⟨sign.2,sign.1,governed,outside⟩,(fun same => unusual (same ▸ root)),fun all => unusual (all formation sign.2)⟩

/-- II.18. Augustine compares the farmer and divine giver of growth in IX.15.26–28, and reserves the manner of angelic service. The Master affirms angelic ministry in his introduction, yet his concluding authority states its assistance with the rib conditionally. SCTA pl-l2d18c4-d1e114. -/
theorem a_farmer_can_serve_the_growth_of_a_tree_he_did_not_create_and_the_conditional_angelic_ministry_has_the_same_limit {Activity Material : Type}
    (farming attendance : Activity)
    (seed rib : Material)
    (uses : Activity → Material → Prop)
    (fromNothing ministry : Activity → Prop)
    (fulfilled : Activity → Prop)
    (crop : uses farming seed)
    (service : ministry farming)
    (creator : ∀ a, fromNothing a → ∀ m, ¬ uses a m)
    (possibleHelp : fulfilled attendance → uses attendance rib ∧ ministry attendance)
    :
    (ministry farming ∧ ¬ fromNothing farming) ∧ (fulfilled attendance → ministry attendance ∧ ¬ fromNothing attendance) ∧ ¬ (∀ a, ministry a → fromNothing a) := by
  have farmer := angelic_ministry_with_the_rib_does_not_make_the_angel_creator farming seed uses fromNothing ministry crop creator service
  have angels (h : fulfilled attendance) : ministry attendance ∧ ¬ fromNothing attendance := by
    obtain ⟨r,m⟩ := possibleHelp h
    exact angelic_ministry_with_the_rib_does_not_make_the_angel_creator attendance rib uses fromNothing ministry r creator m
  exact ⟨farmer,angels,fun grant => farmer.2 (grant farming farmer.1)⟩

/-- II.18. Gennadius XIV separately rejects propagating the soul by bodily generation and the presence of all souls from the beginning. Under the account of creation at infusion, a later instance excludes an initial creation of every individual soul. SCTA pl-l2d18c7-d1e114. -/
theorem creation_at_infusion_excludes_both_precreation_at_a_common_beginning_and_propagation_alongside_the_body {Person : Type}
    (child : Person)
    (beginning : Nat)
    (formed infused created : Person → Nat)
    (derivedBody derivedSoul immediate : Person → Prop)
    (later : beginning < formed child)
    (ordered : ∀ p, formed p ≤ infused p)
    (simultaneous : ∀ p, created p = infused p)
    (body : derivedBody child)
    (source : immediate child)
    (fresh : ∀ p, immediate p → ¬ derivedSoul p) :
    (created child = infused child ∧ formed child ≤ created child ∧ beginning < created child) ∧ ¬ (∀ p, created p = beginning) ∧ ¬ derivedSoul child ∧ ¬ (∀ p, derivedBody p → derivedSoul p) := by
  have inf := simultaneous child
  have ready : formed child ≤ created child := inf ▸ ordered child
  have afterwards := Nat.lt_of_lt_of_le later ready
  have distinct := derivation_of_the_body_does_not_entail_derivation_of_the_soul child derivedBody derivedSoul immediate body source fresh
  exact ⟨⟨inf,ready,afterwards⟩,(fun all => (Nat.ne_of_lt afterwards) (all child).symm),fresh child source,distinct⟩

/-- II.18. The Master selects the reading of individually formed hearts as individual souls created from nothing. Augustine’s exposition applies individual fashioning to diverse gifts in the members of one body. The biblical adverb alone does not fix the object of the fashioning. SCTA pl-l2d18c7-d1e118. -/
theorem the_distributive_word_in_the_psalm_applies_both_to_individual_creation_and_in_another_reading_to_different_gifts_in_one_body {Person Gift Soul : Type}
    (first second : Person)
    (soul : Person → Soul)
    (gift : Person → Gift)
    (createdIndividually : Soul → Prop)
    (inOneBody : Person → Prop)
    (persons : first ≠ second)
    (individual : ∀ p, createdIndividually (soul p))
    (ownSoul : ∀ p r, soul p = soul r → p = r)
    (membership : inOneBody first ∧ inOneBody second)
    (distribution : gift first ≠ gift second) :
    (createdIndividually (soul first) ∧ createdIndividually (soul second) ∧ soul first ≠ soul second) ∧ (inOneBody first ∧ inOneBody second ∧ gift first ≠ gift second) ∧ ¬ (∀ p r, inOneBody p → inOneBody r → gift p = gift r) := by
  have separate : soul first ≠ soul second := fun same => persons (ownSoul first second same)
  exact ⟨⟨individual first,individual second,separate⟩,⟨membership.1,membership.2,distribution⟩,fun all => distribution (all first second membership.1 membership.2)⟩

/-- II.18. In the Master’s own Psalm gloss, the second clause concerns all the souls and their acts being understood together. Simultaneous divine cognition and being created on the same date are different predicates; they can have different extensions. SCTA pl-l2d18c7-d1e118. -/
theorem knowing_all_the_persons_together_does_not_require_that_their_souls_were_created_at_one_time {Person : Type}
    (older younger : Person)
    (formed : Person → Nat)
    (knownTogether : Person → Person → Prop)
    (knowsActs : Person → Prop)
    (order : formed older < formed younger)
    (allKnown : ∀ p r, knownTogether p r)
    (works : ∀ p, knowsActs p) :
    (knownTogether older younger ∧ knowsActs older ∧ knowsActs younger) ∧ older ≠ younger ∧ ¬ (∀ p r, knownTogether p r → formed p = formed r) ∧ ¬ (∃ moment, ∀ p, formed p = moment) := by
  have different := Nat.ne_of_lt order
  have both := allKnown older younger
  exact ⟨⟨both,works older,works younger⟩,(fun same => different (congrArg formed same)),(fun all => different (all older younger both)),fun ⟨time,same⟩ => different ((same older).trans (same younger).symm)⟩

/-- II.18. Jerome’s ensuing example answers the objection from an adulterous conception. The personal wrongdoing is attributed to the parent, while God creates the living subject. Aquinas later separately distinguishes the good of the nature and the disorder of the voluntary act. SCTA pl-l2d18c7-d1e118. -/
theorem divine_formation_of_the_child_and_the_fault_attributed_to_the_parents_action_have_distinct_objects {Person Deed : Type}
    (parent child : Person)
    (adultery formation : Deed)
    (responsible : Person → Deed → Prop)
    (authorOfNature endorsesFault : Deed → Prop)
    (blame : Person → Prop)
    (parental : responsible parent adultery)
    (childsOrigin : ¬ responsible child adultery)
    (culpability : ∀ p, blame p ↔ responsible p adultery)
    (forming : authorOfNature formation)
    (distinction : ¬ endorsesFault formation) :
    (blame parent ∧ ¬ blame child ∧ parent ≠ child) ∧ (authorOfNature formation ∧ ¬ endorsesFault formation) ∧ ¬ (∀ a, authorOfNature a → endorsesFault a) := by
  have father := (culpability parent).2 parental
  have innocent : ¬ blame child := fun b => childsOrigin ((culpability child).1 b)
  exact ⟨⟨father,innocent,fun same => innocent (same ▸ father)⟩,⟨forming,distinction⟩,fun all => distinction (all formation forming)⟩

/-- II.18. Hugh I.6.37 and the Master name the source on a rule of greater material contribution. Under Aquinas’s contrary hypothesis the larger addition is assimilated through the rib, and the starting source still names the result. The two positions share the stated source name yet differ on what would displace it. SCTA pl-l2d18c4-d1e111. -/
theorem the_amount_of_material_supplied_and_the_role_of_the_material_through_which_the_rest_is_assimilated_give_different_tests_of_principality {Material : Type}
    (rib outside : Material)
    (added : Prop)
    (more via : Material → Material → Prop)
    (principal : Material → Prop)
    (scripture : principal rib)
    (proportion : added → more outside rib)
    (through : added → via outside rib) :
    ((∀ x y, more x y → ¬ principal y) → ¬ added) ∧ (added → (more outside rib ∧ via outside rib ∧ principal rib) ∧ ¬ (∀ x y, more x y → ¬ principal y)) := by
  have onQuantity : (∀ x y, more x y → ¬ principal y) → ¬ added :=
    fun criterion => an_external_majority_of_material_would_displace_the_rib_as_principal_source rib outside added more principal scripture proportion criterion
  refine ⟨onQuantity,?_⟩
  intro addition
  exact ⟨⟨proportion addition,through addition,scripture⟩,fun criterion => onQuantity criterion addition⟩

/-- II.18. The loaves and their multiplication give the Master and Hugh an analogy for growth from an already designated material. John 6 names the five loaves and the feeding. The commentaries can agree on the feeding while explaining the supply of matter differently. SCTA pl-l2d18c4-d1e111. -/
theorem the_feeding_from_five_loaves_supplies_the_masters_analogy_while_the_identification_of_a_material_mechanism_needs_its_own_premise {Event Reading : Type}
    (formation feeding : Event)
    (master commentator : Reading)
    (increase : Event → Prop)
    (accepts : Reading → Event → Prop)
    (addsMatter : Reading → Event → Prop)
    (increases : increase formation ∧ increase feeding)
    (agreements : accepts master feeding ∧ accepts commentator feeding)
    (masterComparison : ∀ e, increase e → (e = formation ∨ e = feeding) → ¬ addsMatter master e)
    (possibleExplanation : addsMatter commentator feeding) :
    (¬ addsMatter master formation ∧ ¬ addsMatter master feeding) ∧ master ≠ commentator ∧ ¬ (∀ r s, accepts r feeding → accepts s feeding → (addsMatter r feeding ↔ addsMatter s feeding)) := by
  have first := masterComparison formation increases.1 (Or.inl rfl)
  have second := masterComparison feeding increases.2 (Or.inr rfl)
  exact ⟨⟨first,second⟩,(fun same => second (same ▸ possibleExplanation)),fun uniform => second ((uniform master commentator agreements.1 agreements.2).2 possibleExplanation)⟩

/-- II.18. Hugh and the Master take the unbroken sleep to show that the opening caused no felt pain. Aquinas’s fourth reply distinguishes a proposed natural comparison about separation ordered to generation and the Master’s miraculous explanation of the same absence. SCTA pl-l2d18c3-d1e108. -/
theorem an_uninterrupted_sleep_can_support_the_absence_of_pain_without_settling_which_account_of_the_removal_explains_it {Account : Type}
    (miracle natural : Account)
    (wakes feelsPain : Prop)
    (attributesMiraculousRelief explainsPainlessRemoval : Account → Prop)
    (rest : ¬ wakes)
    (sign : feelsPain → wakes)
    (mastersReply : attributesMiraculousRelief miracle ∧ explainsPainlessRemoval miracle)
    (other : ¬ attributesMiraculousRelief natural ∧ explainsPainlessRemoval natural) :
    ¬ feelsPain ∧ miracle ≠ natural ∧ ¬ (∀ r, explainsPainlessRemoval r → attributesMiraculousRelief r) ∧ ¬ (∀ r, explainsPainlessRemoval r → ¬ attributesMiraculousRelief r) := by
  have painless : ¬ feelsPain := fun felt => rest (sign felt)
  exact ⟨painless,(fun same => other.1 (same ▸ mastersReply.1)),(fun all => other.1 (all natural other.2)),fun none => none miracle mastersReply.2 mastersReply.1⟩

end Lombard
