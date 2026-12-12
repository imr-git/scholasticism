theory Making_The_Work_And_Choosing_How_To_Act
  imports Moral_Intellectual_Virtues Moral_Virtue_Division
begin

datatype exercise_mode = Building | Cutting | Seeing | Willing
datatype terminus_kind = ExternalMatter | InAgent
fun terminus_of :: "exercise_mode \<Rightarrow> terminus_kind" where
  "terminus_of Building = ExternalMatter" | "terminus_of Cutting = ExternalMatter"
| "terminus_of Seeing = InAgent" | "terminus_of Willing = InAgent"

lemma variation_within_things_made_differs_from_the_difference_between_making_and_acting:
  "Building \<noteq> Cutting \<and> terminus_of Building = terminus_of Cutting \<and>
   (Seeing \<noteq> Willing \<and> terminus_of Seeing = terminus_of Willing) \<and> terminus_of Willing \<noteq> terminus_of Building \<and>
   \<not> (\<forall>a b. a \<noteq> b \<longrightarrow> terminus_of a \<noteq> terminus_of b)"
proof -
  have example: "Building \<noteq> Cutting \<and> terminus_of Building = terminus_of Cutting" by simp
  hence counter: "\<not> (\<forall>a b. a \<noteq> b \<longrightarrow> terminus_of a \<noteq> terminus_of b)" by blast
  then show ?thesis by simp
qed

lemma a_skilled_maker_and_a_prudent_chooser_cannot_be_identified_from_technical_success_alone:
  fixes craft right prudent :: "'p \<Rightarrow> bool"
  assumes skill: "craft builder" and wrong: "\<not> right builder" and wise: "prudent chooser" and ends: "\<forall>p. prudent p \<longrightarrow> right p"
  shows "(craft builder \<and> \<not> prudent builder) \<and> right chooser \<and> builder \<noteq> chooser \<and> \<not> (\<forall>p. craft p \<longrightarrow> prudent p)"
proof -
  have example: "craft builder \<and> \<not> prudent builder"
    by (rule art_and_prudence_require_different_dispositions[where craft=craft and rightAppetite=right and prudent=prudent and artisan=builder, OF skill wrong ends])
  then show ?thesis using wise ends wrong by blast
qed

lemma right_practical_judgment_requires_a_good_end_and_the_moral_disposition_that_fits_it:
  fixes prudent judges wellDisposed morallyFormed :: "'p \<Rightarrow> bool"
  assumes practical: "prudent agent" and concrete: "\<forall>p. prudent p \<longrightarrow> judges p"
    and endRule: "\<forall>p. judges p \<longrightarrow> wellDisposed p" and formation: "\<forall>p. wellDisposed p \<longrightarrow> morallyFormed p"
  shows "(judges agent \<and> wellDisposed agent) \<and> morallyFormed agent"
proof -
  have moral: "morallyFormed agent"
    by (rule practical_reason_requires_well_disposed_ends[where prudent=prudent and habituallyJudgesParticulars=judges and habituallyRightEnd=wellDisposed and moral=morallyFormed and agent=agent, OF practical concrete endRule formation])
  then show ?thesis using practical concrete endRule by blast
qed

datatype habit_kind = Art | Prudence | Speculation
datatype matter_kind = Contingent | Necessary
datatype perfection_kind = Capacity | GoodUse
fun matter_of :: "habit_kind \<Rightarrow> matter_kind" where
  "matter_of Art = Contingent" | "matter_of Prudence = Contingent" | "matter_of Speculation = Necessary"
fun perfection_of :: "habit_kind \<Rightarrow> perfection_kind" where
  "perfection_of Art = Capacity" | "perfection_of Speculation = Capacity" | "perfection_of Prudence = GoodUse"

lemma the_shared_contingent_field_and_the_shared_capacity_for_good_work_pair_different_habits:
  "(matter_of Art = matter_of Prudence \<and> matter_of Art \<noteq> matter_of Speculation) \<and>
   (perfection_of Art = perfection_of Speculation \<and> perfection_of Art \<noteq> perfection_of Prudence) \<and>
   \<not> (\<forall>h k. matter_of h = matter_of k \<longrightarrow> perfection_of h = perfection_of k)"
proof -
  have example: "matter_of Art = matter_of Prudence \<and> perfection_of Art \<noteq> perfection_of Prudence" by simp
  hence counter: "\<not> (\<forall>h k. matter_of h = matter_of k \<longrightarrow> perfection_of h = perfection_of k)" by blast
  then show ?thesis by simp
qed

lemma control_over_a_technical_error_and_rectitude_in_choice_can_point_in_opposite_directions:
  fixes canAvoid choosesFault rightUse :: "'p \<Rightarrow> bool"
  assumes control: "canAvoid deliberate" and lacks: "\<not> canAvoid unskilled"
    and intent: "choosesFault deliberate" and unintended: "\<not> choosesFault unskilled"
    and rectitude: "\<forall>p. rightUse p \<longrightarrow> \<not> choosesFault p"
  shows "(canAvoid deliberate \<and> \<not> rightUse deliberate) \<and>
    (\<not> canAvoid unskilled \<and> \<not> choosesFault unskilled) \<and> \<not> (\<forall>p. canAvoid p \<longrightarrow> rightUse p)"
  using control lacks intent unintended rectitude by blast

lemma sound_counsel_for_a_particular_end_is_insufficient_for_sound_counsel_across_a_life:
  fixes technical life :: "'c \<Rightarrow> bool" and sound :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes restricted: "\<forall>c. technical c \<longrightarrow> sound pilot c" and whole: "\<forall>c. life c \<longrightarrow> sound prudent c"
    and personal: "life debt \<and> \<not> sound pilot debt" and specialist: "technical seamanship \<and> \<not> sound prudent seamanship"
  shows "(\<not> technical debt \<and> \<not> life seamanship) \<and> pilot \<noteq> prudent \<and>
    \<not> (\<forall>p. (\<forall>c. technical c \<longrightarrow> sound p c) \<longrightarrow> (\<forall>c. life c \<longrightarrow> sound p c)) \<and>
    \<not> (\<forall>p. (\<forall>c. life c \<longrightarrow> sound p c) \<longrightarrow> (\<forall>c. technical c \<longrightarrow> sound p c))"
  using restricted whole personal specialist by blast

end
