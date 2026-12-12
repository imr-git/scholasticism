theory The_Image_And_The_Scope_Of_Human_Action
  imports Aquinas_Prologues Aquinas_ReasonGraceAndTheImageOfTheBlessed Action_For_An_End
begin

lemma the_natural_image_leaves_even_a_sinner_among_the_principles_of_deliberate_acts:
  fixes person :: "'p" and elects governs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and sinful likeness capacity image intellect free :: "'p \<Rightarrow> bool"
  assumes state: "sinful person \<and> capacity person"
    and loss: "\<forall>p. sinful p \<longrightarrow> \<not> likeness p" and nature: "\<forall>p. capacity p \<longrightarrow> image p"
    and reading: "\<And>p. image p \<Longrightarrow> intellect p \<and> free p" and election: "\<exists>a. elects person a"
    and exercise: "\<And>p a. intellect p \<Longrightarrow> free p \<Longrightarrow> elects p a \<Longrightarrow> governs p a"
  shows "\<not> likeness person \<and> free person \<and> (\<exists>a. elects person a \<and> governs person a)"
proof -
  have retained: "\<not> likeness person \<and> image person"
    using a_loss_of_moral_likeness_does_not_show_that_a_sinner_has_lost_the_capacity_to_know_and_love_god[OF state loss nature] by blast
  have im: "image person" using retained by blast
  have active: "free person \<and> (\<exists>a. elects person a \<and> governs person a)"
    by (rule the_divine_image_introduces_the_human_agent_as_a_principle[where divine_image=image and human=person and understands=intellect and free=free and elects=elects and governs=governs, OF im reading election exercise])
  from active retained show ?thesis by blast
qed

lemma one_persons_mastery_of_a_choice_is_consistent_with_an_unconsidered_gesture_having_only_an_imagined_end:
  fixes choice gesture :: "'a" and elicits intends imagines :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and proper belongs master deliberated setsEnd :: "'a \<Rightarrow> bool"
  assumes chosen: "proper choice" and fromAgent: "\<And>a. proper a \<Longrightarrow> belongs a" and occurs: "belongs gesture"
    and domain: "\<And>a. proper a \<Longrightarrow> master a" and freedom: "\<And>a. master a \<Longrightarrow> deliberated a"
    and will: "\<And>a. deliberated a \<Longrightarrow> \<exists>g. elicits a g" and object: "\<And>a g. elicits a g \<Longrightarrow> intends a g"
    and aim: "\<And>a. proper a \<Longrightarrow> setsEnd a" and unconsidered: "\<not> setsEnd gesture" and imagined: "\<exists>g. imagines gesture g"
  shows "(belongs choice \<and> master choice \<and> (\<exists>g. intends choice g)) \<and> (belongs gesture \<and> (\<exists>g. imagines gesture g)) \<and>
    \<not> proper gesture \<and> choice \<noteq> gesture"
proof -
  have c: "master choice \<and> (\<exists>g. intends choice g)"
    by (rule acting_under_rational_mastery_gives_an_intended_good[where a=choice and proper=proper and master=master and deliberate=deliberated and elicited=elicits and intended=intends, OF chosen domain freedom will object])
  have h: "belongs gesture \<and> (\<exists>g. imagines gesture g) \<and> \<not> proper gesture"
    by (rule an_imagined_end_can_belong_to_a_movement_outside_deliberated_human_action[where movement=gesture and persons_act=belongs and proper=proper and rationally_set=setsEnd and imagined=imagines, OF occurs imagined aim unconsidered])
  from c h chosen fromAgent show ?thesis by blast
qed

end
