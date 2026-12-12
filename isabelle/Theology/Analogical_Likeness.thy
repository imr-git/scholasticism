theory Analogical_Likeness
  imports Perfection_And_Participation Genus_And_Accident
begin

lemma denying_peer_likeness_to_the_highest_creatures_leaves_causal_imitation_open:
  assumes "\<not> peer high g" "\<And>x. creature x \<Longrightarrow> peer x g \<Longrightarrow> peer high g" "\<And>x. creature x \<Longrightarrow> imitates x g"
  shows "\<forall>x. creature x \<longrightarrow> \<not> peer x g \<and> imitates x g" using assms by blast

context composition
begin

lemma the_source_outside_every_genus_is_not_a_member_of_a_different_genus:
  assumes generic: "\<And>t. species t \<Longrightarrow> potential" and pure: "\<not> potential"
    and restricted: "\<And>t. reduced t \<Longrightarrow> \<not> extends_beyond t" and universal: "\<And>t. extends_beyond t"
    and origin: "causes x"
  shows "causes x \<and> \<not> (\<exists>a b. belongs x a \<and> species b \<and> a \<noteq> b)"
proof -
  have outside: "\<forall>g. \<not> species g \<and> \<not> reduced g" by (rule outside_every_genus[OF generic pure restricted universal])
  with origin show ?thesis by blast
qed

end

lemma participating_and_subsisting_can_ground_a_common_predication_without_univocity:
  assumes "essential g" "received effect" "\<And>x. essential x \<Longrightarrow> \<not> received x"
    "\<And>x. essential x \<Longrightarrow> is_being x" "\<And>x. received x \<Longrightarrow> is_being x"
  shows "is_being g \<and> is_being effect \<and> \<not> essential effect \<and> \<not> received g" using assms by blast

lemma the_image_models_its_original_without_reversing_the_exemplary_order:
  fixes quality :: "'e \<Rightarrow> 'q" and copied_from :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "copied_from portrait original" "\<And>a b. copied_from a b \<Longrightarrow> \<not> copied_from b a"
  shows "(\<forall>a b. quality a = quality b \<longrightarrow> quality b = quality a) \<and> copied_from portrait original \<and> \<not> copied_from original portrait"
  using assms by auto

lemma created_image_and_promised_likeness_have_distinct_conditions:
  assumes "bears_image human g" "appears \<Longrightarrow> future_like human g"
  shows "(\<exists>x. bears_image x g) \<and> (appears \<longrightarrow> (\<exists>x. future_like x g))" using assms by blast

lemma unequal_intensity_is_compatible_with_one_univocal_quality:
  fixes degree :: "'e \<Rightarrow> nat"
  assumes "quality a = quality b" "quality a = quality c" "degree a = degree b" "degree c < degree a"
  shows "(quality a = quality b \<and> degree a = degree b) \<and> (quality a = quality c \<and> degree a \<noteq> degree c)"
  using assms by auto

lemma an_effect_of_a_transcendent_cause_resembles_it_beyond_specific_and_generic_likeness:
  fixes causes resembles species genus :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes first: "\<forall>x. creature x \<longrightarrow> causes g x" and causal: "\<forall>a x. causes a x \<longrightarrow> resembles x a"
    and outside: "\<forall>x. creature x \<longrightarrow> \<not> genus x g" and specific: "\<And>x y. species x y \<Longrightarrow> genus x y"
  shows "\<forall>x. creature x \<longrightarrow> resembles x g \<and> \<not> species x g \<and> \<not> genus x g"
proof -
  have analogy: "\<forall>x. creature x \<longrightarrow> resembles x g \<and> \<not> genus x g"
    by (rule creature_resembles_by_analogy[where god=g and creature=creature and causes=causes and resembles=resembles and sameGenus=genus, OF first causal outside])
  from analogy specific show ?thesis by blast
qed

end
