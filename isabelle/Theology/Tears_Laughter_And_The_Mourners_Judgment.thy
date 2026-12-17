theory Tears_Laughter_And_The_Mourners_Judgment
  imports Relief_And_The_Memory_Of_A_Lost_Friend The_Unwelcome_Task_And_The_Work_Of_Relief
begin

lemma giving_grief_outward_expression_can_divide_the_attention_previously_fixed_on_it:
  fixes loss :: "'t \<Rightarrow> bool" and outward inward pain :: "'t \<Rightarrow> nat"
  assumes remains: "loss enclosed \<and> loss expressed" and manifest: "outward enclosed < outward expressed"
    and redistributes: "\<And>x y. outward x < outward y \<Longrightarrow> inward y < inward x"
    and concentration: "\<And>x y. inward x < inward y \<Longrightarrow> pain x < pain y"
  shows "(loss expressed \<and> inward expressed < inward enclosed) \<and> pain expressed < pain enclosed \<and> \<not> (\<forall>x y. loss x \<longrightarrow> loss y \<longrightarrow> pain x = pain y)"
proof -
  have attention: "inward expressed < inward enclosed" using manifest redistributes by blast
  have decrease: "pain expressed < pain enclosed" using attention concentration by blast
  have different: "pain expressed \<noteq> pain enclosed" using decrease by simp
  from remains attention decrease different show ?thesis by blast
qed

lemma an_outward_lament_can_relieve_the_mourner_while_its_object_remains_unwelcome:
  fixes grieved performed fits pleasant rests :: "'a \<Rightarrow> bool" and expresses relieves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes unwelcome: "grieved loss \<and> \<not> fits loss" and utterance: "performed lament \<and> expresses lament loss"
    and expression: "\<And>a b. expresses a b \<Longrightarrow> grieved b \<Longrightarrow> fits a" and congruity: "\<And>a. fits a \<Longrightarrow> pleasant a"
    and repose: "\<And>a. pleasant a \<Longrightarrow> rests a" and bridge: "\<And>a b. rests a \<Longrightarrow> grieved b \<Longrightarrow> relieves a b"
  shows "(grieved loss \<and> \<not> fits loss) \<and> (fits lament \<and> relieves lament loss)"
proof -
  have h: "(grieved loss \<and> performed lament \<and> fits lament) \<and> \<not> (\<forall>a b. expresses a b \<longrightarrow> fits a \<longrightarrow> fits b)"
    apply (rule a_lament_can_be_fitting_without_making_the_loss_it_expresses_welcome[where loss=loss and lament=lament and grievedOver=grieved and performed=performed and fits=fits and expresses=expresses])
      apply (rule unwelcome)
     apply (rule utterance)
    using expression by blast
  have general: "\<forall>a b. pleasant a \<longrightarrow> grieved b \<longrightarrow> relieves a b"
    apply (rule any_actual_repose_in_good_can_mitigate_a_sorrow_from_another_source[where pleasant=pleasant and rests=rests and afflicts=grieved and relieves=relieves])
    using repose bridge by blast+
  from h general unwelcome congruity show ?thesis by blast
qed

lemma a_later_effect_can_reduce_the_intensity_of_the_grief_that_produced_it:
  fixes initial relief :: nat
  assumes actual: "0 < relief" and limited: "relief < initial"
  shows "(0 < initial - relief \<and> initial - relief < initial) \<and> \<not> (\<forall>amount. 0 < amount \<longrightarrow> amount < initial \<longrightarrow> initial \<le> initial - amount)"
proof -
  from a_pleasure_can_lessen_a_grief_it_is_not_yet_strong_enough_to_expel[where pain=initial and pleasure=relief, OF actual limited]
  have smaller: "0 < initial - relief \<and> initial - relief < initial" by blast
  have incompatible: "\<not> initial \<le> initial - relief" using smaller by simp
  from smaller incompatible actual limited show ?thesis by blast
qed

context Moral_Sorrow_Remedies.account
begin

lemma augustines_little_repose_in_tears_is_consistent_with_continuing_to_grieve:
  assumes weeps: "expresses tears" and still: "grieving tears"
    and appropriate: "\<forall>e. expresses e \<longrightarrow> fits e" and pleases: "\<forall>e. fits e \<longrightarrow> pleasant e"
  shows "(relieves_sorrow tears \<and> grieving tears) \<and> \<not> (\<forall>e. relieves_sorrow e \<longrightarrow> \<not> grieving e)"
  using weeping_fits_the_disposition[where expressesGrief=expresses and fitting=fits and x=tears, OF weeps appropriate pleases] still by blast

end

lemma two_congruent_expressions_can_have_opposite_effects_on_the_affects_that_evoke_them:
  fixes joyful mournful fits excess increases lessens :: "'e \<Rightarrow> bool"
  assumes "joyful laugh \<and> fits laugh \<and> \<not> excess laugh" "mournful lament \<and> fits lament"
    "\<And>e. joyful e \<Longrightarrow> fits e \<Longrightarrow> \<not> excess e \<Longrightarrow> increases e"
    "\<And>e. mournful e \<Longrightarrow> fits e \<Longrightarrow> lessens e" "\<And>e. increases e \<Longrightarrow> \<not> lessens e"
    "joyful excessive \<and> excess excessive \<and> \<not> increases excessive"
  shows "(increases laugh \<and> lessens lament) \<and> \<not> (\<forall>e. fits e \<longrightarrow> lessens e) \<and> \<not> (\<forall>e. joyful e \<longrightarrow> increases e)"
  using assms by blast

lemma an_involuntary_laugh_can_grieve_a_mourner_who_judges_it_unfitting:
  fixes occurs picturesLoss seemsDue objectGrief gladAtAct grievesAtAct :: "'a \<Rightarrow> bool"
  assumes "occurs cry \<and> picturesLoss cry \<and> seemsDue cry" "occurs laugh \<and> \<not> seemsDue laugh"
    "\<And>a. picturesLoss a \<Longrightarrow> objectGrief a" "\<And>a. occurs a \<Longrightarrow> seemsDue a \<Longrightarrow> gladAtAct a"
    "\<And>a. occurs a \<Longrightarrow> \<not> seemsDue a \<Longrightarrow> grievesAtAct a"
  shows "(objectGrief cry \<and> gladAtAct cry) \<and> (grievesAtAct laugh \<and> \<not> seemsDue laugh)"
  using assms by blast

end
