theory The_Person_Who_Looks_For_Help
  imports Moral_Hope Lombard_Faith_And_Charity
begin

lemma a_person_can_have_the_relevant_apprehension_without_the_movement_of_hope:
  fixes hopes considers reaches appetitive :: "'t \<Rightarrow> bool"
  assumes seeker: "hopes seeker" and spectator: "considers spectator \<and> \<not> reaches spectator"
    and object: "\<forall>t. hopes t \<longrightarrow> considers t \<and> reaches t" and motion: "\<forall>t. reaches t \<longrightarrow> appetitive t"
  shows "(considers seeker \<and> appetitive seeker) \<and> (considers spectator \<and> \<not> hopes spectator) \<and> \<not> (\<forall>t. considers t \<longrightarrow> hopes t)"
  using hope_is_appetite_following_knowledge[where hope=hopes and considers=considers and movement=reaches and appetitive=appetitive and a=seeker, OF object motion seeker] spectator object by blast

lemma the_proper_sense_of_waiting_for_help_distinguishes_own_power_alone_from_assisted_hope:
  fixes hopes reliesOnSelf reliesOnHelp waits :: "'t \<Rightarrow> bool"
  assumes "hopes own \<and> reliesOnSelf own \<and> \<not> reliesOnHelp own" "hopes assisted \<and> reliesOnSelf assisted \<and> reliesOnHelp assisted"
    "\<And>t. waits t = (hopes t \<and> reliesOnHelp t)"
  shows "(hopes own \<and> \<not> waits own) \<and> (reliesOnSelf assisted \<and> waits assisted) \<and> \<not> (\<forall>t. hopes t \<longrightarrow> waits t)"
  using assms by blast

lemma sirachs_search_for_human_help_does_not_entail_that_a_human_helper_was_found:
  fixes lookedTo helped rememberedMercy :: "'s \<Rightarrow> bool"
  assumes "lookedTo human" "\<not> helped human" "rememberedMercy divine" "\<And>s. rememberedMercy s \<Longrightarrow> lookedTo s"
  shows "(lookedTo human \<and> \<not> helped human) \<and> lookedTo divine \<and> \<not> (\<forall>s. lookedTo s \<longrightarrow> helped s)"
  using assms by blast

lemma the_priority_of_belief_leaves_some_objects_of_faith_outside_the_range_of_hope:
  fixes believed future possessed hoped :: "'g \<Rightarrow> bool"
  assumes faith: "believed passion" and past: "\<not> future passion" and vision: "possessed beatitude"
    and anticipation: "\<forall>g. hoped g \<longrightarrow> future g \<and> \<not> possessed g"
  shows "(believed passion \<and> \<not> hoped passion) \<and> \<not> hoped beatitude \<and> \<not> (\<forall>g. believed g \<longrightarrow> hoped g)"
  using past_passion_is_believed_without_being_hoped_as_future[where passion=passion and beatitude=beatitude and believed=believed and future=future and possessed=possessed and hoped=hoped, OF faith past vision anticipation] by blast

lemma confidence_can_take_its_name_from_a_belief_that_belongs_to_a_distinct_act:
  fixes knows tends :: "'a \<Rightarrow> bool" and fromBelief namedFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "knows judgment \<and> \<not> tends judgment" "tends expectation" "fromBelief expectation judgment"
    "\<And>e c. fromBelief e c \<Longrightarrow> knows c \<Longrightarrow> namedFrom e c"
  shows "namedFrom expectation judgment \<and> expectation \<noteq> judgment \<and> (knows judgment \<and> tends expectation)"
  using assms by blast

lemma the_certainty_of_a_directed_motion_does_not_assign_knowledge_to_the_stone:
  fixes knows movesCertainly :: "'t \<Rightarrow> bool" and directs :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "directs director stone \<and> knows director" "\<not> knows stone" "\<And>a b. directs a b \<Longrightarrow> knows a \<Longrightarrow> movesCertainly b"
  shows "(movesCertainly stone \<and> \<not> knows stone) \<and> \<not> (\<forall>t. movesCertainly t \<longrightarrow> knows t)"
  using assms by blast

end
