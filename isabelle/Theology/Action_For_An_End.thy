theory Action_For_An_End
  imports Moral_Last_End Divine_Goodness
begin

lemma first_in_intention_can_be_last_in_execution:
  "\<exists>(intended :: bool \<Rightarrow> nat) (executed :: bool \<Rightarrow> nat). intended True < intended False \<and> executed False < executed True"
  by (rule exI[of _ "\<lambda>e. if e then 0 else 1"], rule exI[of _ "\<lambda>e. if e then 1 else 0"]) simp

lemma willing_a_commanded_activity_as_end_requires_no_further_end_of_that_activity:
  fixes voluntary commanded elicited first :: "'a \<Rightarrow> bool" and intends prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes human_end: "voluntary a \<and> first a" and division: "\<And>x. voluntary x \<Longrightarrow> commanded x \<or> elicited x"
    and object: "\<And>w. elicited w \<Longrightarrow> \<exists>x. intends w x \<and> prior x w"
    and primary: "\<And>x y. first x \<Longrightarrow> \<not> prior y x"
    and command: "\<And>x. commanded x \<Longrightarrow> \<exists>w. elicited w \<and> intends w x"
  shows "commanded a \<and> \<not> elicited a \<and> (\<exists>w. elicited w \<and> intends w a)"
proof -
  have "\<not> elicited a" using human_end object primary by blast
  with human_end division command show ?thesis by blast
qed

lemma an_imagined_end_can_belong_to_a_movement_outside_deliberated_human_action:
  assumes "persons_act movement" "\<exists>g. imagined movement g" "\<And>a. proper a \<Longrightarrow> rationally_set a" "\<not> rationally_set movement"
  shows "persons_act movement \<and> (\<exists>g. imagined movement g) \<and> \<not> proper movement" using assms by blast

lemma a_practical_act_derives_from_an_end_as_principle_of_its_order:
  assumes "\<And>a. proper a \<Longrightarrow> practical a" "\<And>a. practical a \<Longrightarrow> \<exists>g. principle g \<and> derives a g"
    "\<And>a g. principle g \<Longrightarrow> derives a g \<Longrightarrow> aims a g"
  shows "\<forall>a. proper a \<longrightarrow> (\<exists>g. principle g \<and> aims a g)" using assms by blast

lemma acting_under_rational_mastery_gives_an_intended_good:
  fixes proper master deliberate :: "'a \<Rightarrow> bool" and elicited intended :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes act: "proper a" and domain: "\<And>v. proper v \<Longrightarrow> master v" and freedom: "\<And>v. master v \<Longrightarrow> deliberate v"
    and will: "\<And>v. deliberate v \<Longrightarrow> \<exists>g. elicited v g" and object: "\<And>v g. elicited v g \<Longrightarrow> intended v g"
  shows "master a \<and> (\<exists>g. intended a g)"
proof -
  have deliberated: "\<And>x. proper x \<Longrightarrow> deliberate x" using domain freedom by blast
  have "\<exists>g. intended a g" by (rule human_act_for_an_end[where human=proper and a=a and deliberate=deliberate and elicited=elicited and intended=intended, OF act deliberated will object])
  with domain act show ?thesis by blast
qed

lemma receiving_direction_to_an_end_can_leave_the_directors_end_unknown:
  assumes "orders director subject g" "\<And>a b x. orders a b x \<Longrightarrow> aims b x" "\<not> knows subject g"
  shows "aims subject g \<and> \<not> (\<forall>a x. aims a x \<longrightarrow> knows a x)" using assms by blast

lemma an_irrational_agents_inclination_can_be_ordered_by_another:
  fixes acts rational :: "'e \<Rightarrow> bool" and determined choice inclination :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and directs :: "'e \<Rightarrow> 'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes effect: "\<And>x. acts x \<Longrightarrow> \<exists>g. determined x g"
    and division: "\<And>x g. determined x g \<Longrightarrow> choice x g \<or> inclination x g"
    and reason: "\<And>x g. choice x g \<Longrightarrow> rational x" and acting: "acts a" and irrational: "\<not> rational a"
    and direction: "\<And>x g. inclination x g \<Longrightarrow> \<exists>y. rational y \<and> directs y x g"
  shows "\<exists>g y. determined a g \<and> inclination a g \<and> directs y a g \<and> y \<noteq> a"
proof -
  have "\<exists>g. determined a g \<and> inclination a g"
    by (rule nonrational_directed[where acts=acts and a=a and rational=rational and determined=determined and by_choice=choice and by_inclination=inclination, OF acting irrational effect division reason])
  with irrational direction show ?thesis by blast
qed

lemma removing_every_final_determination_excludes_the_induction_of_a_form:
  assumes "\<And>s q. acquires s q \<Longrightarrow> \<exists>a. moves a s q" "\<And>a s q. moves a s q \<Longrightarrow> directed a q"
  shows "(acquires m f \<longrightarrow> (\<exists>a. moves a m f \<and> directed a f)) \<and> ((\<forall>a. \<not> directed a f) \<longrightarrow> \<not> acquires m f)"
  using assms by blast

lemma apprehending_a_particular_good_suffices_for_sense_without_giving_rational_will:
  assumes "apprehends animal g" "seeks animal g" "\<not> grasps_universal animal" "\<And>a. has_will a \<Longrightarrow> grasps_universal a"
  shows "(\<exists>x. apprehends animal x \<and> seeks animal x) \<and> \<not> has_will animal" using assms by blast

lemma a_common_end_can_order_offices_with_different_particular_ends:
  assumes "office a" "office b" "duty a \<noteq> duty b" "\<And>x. office x \<Longrightarrow> ordered_to (duty x) common"
  shows "\<exists>x y. x \<noteq> y \<and> ordered_to x common \<and> ordered_to y common" using assms by blast

lemma producing_one_of_two_incompatible_effects_excludes_complete_indifference:
  assumes "produced this_effect" "produced this_effect \<Longrightarrow> \<not> produced other" "\<not> determinate \<Longrightarrow> (produced this_effect \<longleftrightarrow> produced other)"
  shows determinate using assms by blast

lemma the_higher_knower_can_order_natural_appetite_without_knowledge_by_its_subject:
  fixes creature :: "'e \<Rightarrow> bool" and acts directs knows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and completion :: "'e \<Rightarrow> 'f" and likeness :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and knows_end desires :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes first: "\<forall>y. creature y \<longrightarrow> acts g y" and lik: "\<forall>a y. acts a y \<longrightarrow> likeness (completion y) a"
    and app: "\<forall>y. creature y \<longrightarrow> desires y (completion y)" and cx: "creature x"
    and guide: "directs director x \<and> knows_end director (completion x)" and ignorant: "\<not> knows x g"
  shows "(\<exists>a f. directs a x \<and> desires x f \<and> likeness f g) \<and> \<not> knows x g"
proof -
  have "(\<exists>f. desires x f \<and> likeness f g) \<and> (\<exists>a. directs a x \<and> knows_end a (completion x)) \<and> \<not> knows x g"
    by (rule natural_appetite_for_a_likeness_can_have_an_extrinsic_knower[where creature=creature and acts=acts and g=g and completion=completion and likeness=likeness and desires=desires and x=x and directs=directs and director=director and knows_end=knows_end and knows=knows, OF first lik app cx guide ignorant])
  then show ?thesis by blast
qed

end
