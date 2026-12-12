theory Integrated_Accidents
  imports Integrated_World AccidentsXLIX AccidentsLIV
begin

text \<open>XIV.1 §§1–5, XXXVII.2 §§2–10 and LIV.1 §§4–6. A particular feature can be suited to a bearer.
  Being represented as an entity is a separate condition that can also hold of things capable of
  existence.\<close>
locale accident_laws =
  fixes W :: "'a suarez_world" and apt :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and presented :: "'a \<Rightarrow> bool"
  assumes actual_real: "exists_here W x \<Longrightarrow> can_exist W x"
    and scope: "adequate (in_scope W) (can_exist W)"
    and intentional: "is_thought_construct W x \<longleftrightarrow> presented x \<and> \<not> can_exist W x"
    and reception: "is_borne_by W f s \<Longrightarrow> exists_here W f \<and> exists_here W s \<and> \<not> w_substance W f \<and> apt f s"
    and support: "is_borne_by W f s \<Longrightarrow> materially_supports W s f"
    and material_dependence: "materially_supports W s f \<Longrightarrow> depends_on W f s"
begin

sublocale senses: senses_of_being "can_exist W" "exists_here W"
  by unfold_locales (rule actual_real)

theorem inhering_accident_and_subject:
  assumes "is_borne_by W f s"
  shows "in_scope W f \<and> \<not> w_substance W f \<and> apt f s \<and> exists_here W s \<and>
    materially_supports W s f \<and> proper_cause W s f \<and> depends_on W f s \<and> \<not> is_thought_construct W f"
  using reception[OF assms] actual_real[of f] scope intentional[of f]
    support[OF assms] material_dependence[OF support[OF assms]]
  unfolding adequate_def proper_cause_def by blast

text \<open>II.4 §§9–12 and LIV.1 §§4–10. A possible tree and a lack can both be objects of thought. The
  tree belongs in scope. The lack, considered as if it were itself an entity, cannot be a
  particular feature borne by a subject.\<close>
theorem possible_and_privative_in_world:
  assumes possible: "merely_possible W p" and privation: "is_thought_construct W r"
  shows "in_scope W p \<and> \<not> is_thought_construct W p \<and> \<not> in_scope W r \<and> (\<forall>s. \<not> is_borne_by W r s)"
proof -
  have p: "senses.potential_only p"
    using possible unfolding senses.potential_only_def world_potential_def .
  have r: "senses.strict_being_of_reason presented r"
    using intentional privation unfolding senses.strict_being_of_reason_def by blast
  note objects = senses.possible_and_intentional_objects[OF scope p r]
  show ?thesis using objects intentional[of p] inhering_accident_and_subject
    unfolding senses.strict_being_of_reason_def by blast
qed

text \<open>XXXVII.2 §§9–10 and XLIX.3 §§4–7. A feature can remain suited to an absent bearer. Actually
  undergoing a change requires a bearer that exists.\<close>
theorem aptitude_without_subject:
  fixes passion received_production :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes fit: "apt f s" and absent: "\<not> exists_here W s"
    and production: "\<And>x y. passion x y \<Longrightarrow> received_production x y"
    and receipt: "\<And>x y. received_production x y \<Longrightarrow> is_borne_by W x y"
  shows "apt f s \<and> \<not> is_borne_by W f s \<and> \<not> passion f s"
proof -
  have no_inherence: "\<not> is_borne_by W f s" using absent reception by blast
  have no_passion: "apt f s \<and> \<not> is_borne_by W f s \<longrightarrow> \<not> passion f s"
    by (rule dm_49_3_passion_requires_actual_inherence
        [where passion="\<lambda>x. passion x s" and receivedProduction="\<lambda>x. received_production x s"
          and actuallyInheres="\<lambda>x. is_borne_by W x s" and mereAptitude="\<lambda>x. apt x s \<and> \<not> is_borne_by W x s"])
       (auto intro: production receipt)
  show ?thesis using fit no_inherence no_passion by blast
qed

end

definition size_aptitude :: "world_topic \<Rightarrow> world_topic \<Rightarrow> bool" where
  "size_aptitude f s \<longleftrightarrow> f = Size \<and> s = Tree"

definition presented_as_being :: "world_topic \<Rightarrow> bool" where
  "presented_as_being x \<longleftrightarrow> x \<noteq> Heap_Topic"

lemma sample_accident_laws: "accident_laws sample_world size_aptitude presented_as_being"
  by (unfold_locales; auto simp: sample_world_def adequate_def size_aptitude_def presented_as_being_def)

interpretation sample_accidents: accident_laws sample_world size_aptitude presented_as_being
  by (rule sample_accident_laws)

theorem quantity_possible_tree_and_blindness:
  "materially_supports sample_world Tree Size \<and> proper_cause sample_world Tree Size \<and>
   depends_on sample_world Size Tree \<and> in_scope sample_world Size \<and>
   in_scope sample_world Possible_Tree \<and> \<not> is_thought_construct sample_world Possible_Tree \<and>
   \<not> in_scope sample_world Blind \<and> (\<forall>s. \<not> is_borne_by sample_world Blind s)"
proof -
  have received: "is_borne_by sample_world Size Tree" by (simp add: sample_world_def)
  have possible: "merely_possible sample_world Possible_Tree"
    by (simp add: world_potential_def sample_world_def)
  have privation: "is_thought_construct sample_world Blind" by (simp add: sample_world_def)
  show ?thesis using sample_accidents.inhering_accident_and_subject[OF received]
    sample_accidents.possible_and_privative_in_world[OF possible privation] by blast
qed

text \<open>In this interpretation God sustains a particular size after its tree ceases to exist. The tree
  illustrates the separation argument of XXXI.11, XXXVII.2 and XL.2.\<close>
definition separated_quantity :: "world_topic suarez_world" where
  "separated_quantity = sample_world\<lparr>
     w_actual := (\<lambda>x. exists_here sample_world x \<and> x \<noteq> Tree),
     w_material := (\<lambda>_ _. False), w_inheres := (\<lambda>_ _. False),
     w_efficient := (\<lambda>x y. produces sample_world x y \<and> x \<noteq> Tree \<and> y \<noteq> Tree),
     w_depends := (\<lambda>x y. depends_on sample_world x y \<and> x \<noteq> Tree \<and> y \<noteq> Tree) \<rparr>"

lemma separated_accident_laws: "accident_laws separated_quantity size_aptitude presented_as_being"
  by (unfold_locales; auto simp: separated_quantity_def sample_world_def adequate_def presented_as_being_def)

interpretation separated_accidents: accident_laws separated_quantity size_aptitude presented_as_being
  by (rule separated_accident_laws)

theorem separated_quantity_keeps_its_aptitude:
  fixes passion received_production :: "world_topic \<Rightarrow> world_topic \<Rightarrow> bool"
  assumes production: "\<And>x y. passion x y \<Longrightarrow> received_production x y"
    and receipt: "\<And>x y. received_production x y \<Longrightarrow> is_borne_by separated_quantity x y"
  shows "is_borne_by sample_world Size Tree \<and> exists_here separated_quantity Size \<and>
    produces separated_quantity First Size \<and> \<not> exists_here separated_quantity Tree \<and>
    size_aptitude Size Tree \<and> \<not> is_borne_by separated_quantity Size Tree \<and> \<not> passion Size Tree"
proof -
  have fit: "size_aptitude Size Tree" by (simp add: size_aptitude_def)
  have absent: "\<not> exists_here separated_quantity Tree" by (simp add: separated_quantity_def)
  have remaining: "size_aptitude Size Tree \<and> \<not> is_borne_by separated_quantity Size Tree \<and> \<not> passion Size Tree"
    by (rule separated_accidents.aptitude_without_subject[where received_production=received_production])
       (rule fit, rule absent, rule production, assumption, rule receipt, assumption)
  show ?thesis using remaining by (simp add: separated_quantity_def sample_world_def)
qed

end
