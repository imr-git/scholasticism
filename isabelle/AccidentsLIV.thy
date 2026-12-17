theory AccidentsLIV
  imports DM_II_4
begin

text \<open>DM LIV.1, paragraphs 4–10. One can think about a possible tree and about blindness as though
    it were a positive feature. Only the latter, under that description, is a being of reason in
    Suárez’s strict sense. The possible tree could have real being. The common use of “being” across
    these cases depends on analogy.\<close>
lemma dm_54_1_objective_being_only:
  fixes merelyIntentionalUnderDescription representedAsAnEntity realizableUnderDescription :: "'content \<Rightarrow>
        bool"
    and fallUnderOneIntrinsicConcept :: "'content \<Rightarrow> 'content \<Rightarrow> bool"
    and y x :: "'content"
  assumes merely_intentional_criterion: "\<forall>z. merelyIntentionalUnderDescription z \<longleftrightarrow> representedAsAnEntity z \<and>
        \<not> realizableUnderDescription z"
    and possible_object: "representedAsAnEntity y \<and> realizableUnderDescription y"
    and common_concept_test: "fallUnderOneIntrinsicConcept x y \<longrightarrow> (realizableUnderDescription y \<longrightarrow>
        realizableUnderDescription x)"
  shows "\<not> merelyIntentionalUnderDescription y \<and> (merelyIntentionalUnderDescription x \<longrightarrow> \<not>
        fallUnderOneIntrinsicConcept x y)"
  using assms by blast

text \<open>DM LIV.2, paragraphs 3–4, 14–18, 22–25. The intellect forms a strict being of reason when it
    represents something as an entity under a description it could not really satisfy. Merely being
    thought about also applies to possible and actual things. Knowing what someone has imagined need not
    involve making the same fiction, as Suárez argues in the case of divine knowledge.\<close>
lemma dm_54_2_intentional_production:
  fixes realizableUnderDescription :: "'content \<Rightarrow> bool"
    and constructsMerelyIntentionalContent representsAsAnEntity :: "'mind \<Rightarrow> 'content \<Rightarrow> bool"
    and isKnownBy :: "'content \<Rightarrow> 'mind \<Rightarrow> bool"
    and knowsCreatureImagines combinesIncompatibleImages picturedAsOne imaginaryFiction :: "'mind \<Rightarrow> 'content
        \<Rightarrow> bool"
    and y :: "'content"
    and i g :: "'mind"
    and x imagined :: "'content"
  assumes formation_criterion: "\<forall>m z. constructsMerelyIntentionalContent m z \<longleftrightarrow> representsAsAnEntity m z \<and> \<not>
        realizableUnderDescription z"
    and cognition_of_real_content: "isKnownBy y i \<and> realizableUnderDescription y"
    and knowledge_without_fabrication: "knowsCreatureImagines g x \<and> \<not> representsAsAnEntity g x"
    and incompatible_images: "combinesIncompatibleImages i imagined \<longrightarrow> picturedAsOne i imagined \<and> \<not>
        realizableUnderDescription imagined"
    and imagined_unity: "picturedAsOne i imagined \<and> \<not> realizableUnderDescription imagined \<longrightarrow> imaginaryFiction
        i imagined"
  shows "((isKnownBy y i \<and> \<not> constructsMerelyIntentionalContent i y) \<and> (knowsCreatureImagines g x \<and> \<not>
        constructsMerelyIntentionalContent g x)) \<and> (combinesIncompatibleImages i imagined \<longrightarrow> imaginaryFiction
        i imagined)"
  using assms by blast

text \<open>DM LIV.3, paragraphs 3–9. A mind can project a relation onto things or represent a lack as
    if it were a positive feature. Among lacks, a privation requires a bearer naturally capable of the
    missing feature. Negation in the wider sense requires only that the feature be absent.\<close>
lemma dm_54_3_three_kinds_of_thought_object:
  fixes conceivedAbsence bearerNaturallyCapable privation bareNegation projectedRelation
        merelyIntentionalRelation :: "'content \<Rightarrow> bool"
    and x :: "'content"
  assumes privation_condition: "conceivedAbsence x \<and> bearerNaturallyCapable x \<longrightarrow> privation x"
    and bare_absence: "conceivedAbsence x \<and> \<not> bearerNaturallyCapable x \<longrightarrow> bareNegation x"
    and projected_relation: "projectedRelation x \<longrightarrow> merelyIntentionalRelation x"
    and division: "conceivedAbsence x \<or> projectedRelation x"
  shows "privation x \<or> bareNegation x \<or> merelyIntentionalRelation x"
  using assms by blast

text \<open>DM LIV.4, paragraphs 2–10. Suárez distinguishes a narrow and a broad reading of his
    classification. On the broad reading even an impossible fiction falls under negation. Imagining
    empty space as though it had dimensions represents an absence in positive terms and supplies no
    fourth kind.\<close>
lemma dm_54_4_scope_of_the_division:
  fixes merelyIntentionalObject projectedRelation conceivedLack impossibleFiction merelyIntentionalRelation
        privation negation :: "'content \<Rightarrow> bool"
    and x :: "'content"
  assumes division_by_content: "merelyIntentionalObject x \<longrightarrow> projectedRelation x \<or> conceivedLack x \<or>
        impossibleFiction x"
    and projected_relation: "projectedRelation x \<longrightarrow> merelyIntentionalRelation x"
    and representation_of_absence: "conceivedLack x \<longrightarrow> privation x \<or> negation x"
    and impossible_fiction_case: "impossibleFiction x \<longrightarrow> negation x"
  shows "merelyIntentionalObject x \<longrightarrow> merelyIntentionalRelation x \<or> privation x \<or> negation x"
  using assms by blast

text \<open>DM LIV.5, paragraphs 3–11, 15–19, 24–27. A stone and a sight-capable animal can both lack
    sight. Only the latter can be blind in the strict sense. A privation requires an actual subject
    naturally capable of the missing feature. Both privation and simple negation can therefore have a
    basis in how things are.\<close>
lemma dm_54_5_privation_requires_aptitude:
  fixes isPrivativelyDeprivedOf lacks naturallyCapableOf :: "'bearer \<Rightarrow> 'capacity \<Rightarrow> bool"
    and stone :: "'bearer"
    and sight :: "'capacity"
    and animal :: "'bearer"
  assumes privation_criterion: "\<forall>z w. isPrivativelyDeprivedOf z w \<longleftrightarrow> lacks z w \<and> naturallyCapableOf z w"
    and stone_lacks_capacity: "lacks stone sight \<and> \<not> naturallyCapableOf stone sight"
    and animal_has_capacity: "lacks animal sight \<and> naturallyCapableOf animal sight"
  shows "isPrivativelyDeprivedOf animal sight \<and> \<not> isPrivativelyDeprivedOf stone sight"
  using assms by blast

text \<open>DM LIV.6, paragraphs 1–11. A mind can represent one thing as related to another even when
    the corresponding real relation is absent. The comparison may be invented or partly grounded. A
    missing counterpart, insufficient real distinction or an inadequate ground can each explain the
    failure. A merely conceived converse of a one-way real relation is one case.\<close>
lemma dm_54_6_defects_of_real_reference:
  fixes counterpartExists :: "'a \<Rightarrow> bool"
    and objectiveRelation distinctInReality hasSufficientGround merelyIntentionalRelation representedRelation
        :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f t :: "'a"
  assumes real_relation_conditions: "objectiveRelation f t \<longrightarrow> counterpartExists t \<and> distinctInReality f t \<and>
        hasSufficientGround f t"
    and intentional_relation_criterion: "merelyIntentionalRelation f t \<longleftrightarrow> representedRelation f t \<and> \<not>
        objectiveRelation f t"
    and failure_of_real_ground: "representedRelation f t \<and> (\<not> counterpartExists t \<or> \<not> distinctInReality f t \<or>
        \<not> hasSufficientGround f t)"
  shows "merelyIntentionalRelation f t"
  using assms by blast

context senses_of_being
begin

text \<open>LIV.1, paragraphs 5--6. A thought can be real even when nothing could be the way its
  content represents it as being.\<close>
definition strict_being_of_reason :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "strict_being_of_reason conceived_as_being x \<longleftrightarrow>
     conceived_as_being x \<and> \<not> has_real_essence x"

text \<open>Read with I.1, paragraph 26, and II.4, paragraphs 11--12.\<close>
theorem possible_and_intentional_objects:
  assumes "adequate direct has_real_essence"
    and "potential_only possible"
    and "strict_being_of_reason conceived_as_being fiction"
  shows "direct possible \<and> \<not> direct fiction \<and> \<not> strict_being_of_reason conceived_as_being
        possible"
  using assms unfolding adequate_def potential_only_def strict_being_of_reason_def by blast
text \<open>LIV.1, paragraphs 5–6, with II.4, paragraphs 11–12. Under an explicit modal
  interpretation of real essence, one act can present two nonactual contents. Only the
  realizable content falls within the direct scope of metaphysics.\<close>
theorem thinking_about_a_content_does_not_entail_possibility:
  fixes realizes :: "'situation \<Rightarrow> 'a \<Rightarrow> bool"
    and presents_as_entity :: "'act \<Rightarrow> 'a \<Rightarrow> bool"
  assumes scope: "adequate direct has_real_essence"
    and essence: "\<And>c. has_real_essence c \<longleftrightarrow> (\<exists>situation. realizes situation c)"
    and actuality: "\<And>c. actually_exists c \<longleftrightarrow> realizes actual c"
    and presentation: "presents_as_entity act possible" "presents_as_entity act fiction"
    and absent: "\<not> realizes actual possible"
    and possibility: "\<exists>situation. realizes situation possible"
    and unrealizable: "\<not> (\<exists>situation. realizes situation fiction)"
  shows "(presents_as_entity act possible \<and> presents_as_entity act fiction) \<and>
    (direct possible \<and> \<not> direct fiction) \<and>
    (\<not> strict_being_of_reason (presents_as_entity act) possible \<and>
      strict_being_of_reason (presents_as_entity act) fiction)"
proof -
  have potential: "potential_only possible"
    using essence[of possible] actuality[of possible] absent possibility unfolding potential_only_def by blast
  have merely_thought: "strict_being_of_reason (presents_as_entity act) fiction"
    using presentation(2) unrealizable essence[of fiction] unfolding strict_being_of_reason_def by blast
  show ?thesis using possible_and_intentional_objects[OF scope potential merely_thought] presentation merely_thought by blast
qed


end

text \<open>XLVII.4, paragraphs 12--15; XLVII.7--9; and LIV.6, paragraphs 1--8.
  A relation needs a ground appropriate to this specific counterpart. Each argument
  represents an object under the aspect at issue (XLVII.9, paragraph 3).\<close>
locale comparison =
  fixes present :: "'a \<Rightarrow> bool"
    and sufficient_foundation conceived_reference :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
begin

definition real_comparison :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "real_comparison s t \<longleftrightarrow> present s \<and> present t \<and> s \<noteq> t \<and> sufficient_foundation s t"

definition of_reason :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "of_reason s t \<longleftrightarrow> conceived_reference s t \<and> \<not> real_comparison s t"

theorem comparison_between_existing_extremes:
  assumes "present s" "present t" "s \<noteq> t" "conceived_reference s t"
  shows "of_reason s t \<longleftrightarrow> \<not> sufficient_foundation s t"
  using assms unfolding of_reason_def real_comparison_def by simp

end

text \<open>LIV.2, paragraphs 15--17. Representing an absence as a positive feature draws on
  prior knowledge of something real. The priority is explanatory. Reflecting on
  a judgment as a judgment counts as comparison in a narrower sense.\<close>
locale intentional_acts =
  fixes real_under_account :: "'object \<Rightarrow> bool"
    and presents_as_being grasps :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and prior_to :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and likens_to :: "'act \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
    and sense_alone appetite_as_such :: "'act \<Rightarrow> bool"
  assumes borrowing: "presents_as_being a x \<Longrightarrow> \<not> real_under_account x \<Longrightarrow>
    \<exists>earlier model. prior_to earlier a \<and> grasps earlier model \<and>
       real_under_account model \<and> likens_to a x model"
    and sense_limit: "sense_alone a \<Longrightarrow> \<not> real_under_account x \<Longrightarrow> \<not> likens_to a x model"
    and appetite_limit: "appetite_as_such a \<Longrightarrow> \<not> real_under_account x \<Longrightarrow> \<not> presents_as_being a x"
begin

definition forms :: "'act \<Rightarrow> 'object \<Rightarrow> bool" where
  "forms a x \<longleftrightarrow> presents_as_being a x \<and> \<not> real_under_account x"

definition comparative :: "'act \<Rightarrow> 'object \<Rightarrow> bool" where
  "comparative a x \<longleftrightarrow> (\<exists>earlier model. prior_to earlier a \<and> grasps earlier model
     \<and> real_under_account model \<and> likens_to a x model)"

theorem formation_requires_comparison:
  assumes "forms a x"
  shows "comparative a x \<and> \<not> sense_alone a \<and> \<not> appetite_as_such a"
  using assms borrowing sense_limit appetite_limit unfolding forms_def comparative_def by blast

text \<open>LIV.2, paragraphs 18 and 23--24. An act of imagination can combine incompatible images.
  God can know the resulting fiction by knowing the creature’s imaginative act.\<close>
theorem imagined_fiction_known_through_its_act:
  fixes combines_incompatible_images participates_in_reason :: "'act \<Rightarrow> bool"
    and knows_act :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and image_product :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "combines_incompatible_images recombination"
    and "combines_incompatible_images recombination \<Longrightarrow> image_product recombination x \<and> participates_in_reason recombination"
    and "image_product recombination x \<Longrightarrow> \<not> real_under_account x"
    and "knows_act divine recombination"
    and "knows_act divine recombination \<Longrightarrow> image_product recombination x \<Longrightarrow> grasps divine x"
    and "\<not> real_under_account x \<Longrightarrow> \<not> presents_as_being divine x"
  shows "image_product recombination x \<and> participates_in_reason recombination \<and> grasps divine x \<and> \<not> forms divine x"
  using assms unfolding forms_def by blast

end

end
