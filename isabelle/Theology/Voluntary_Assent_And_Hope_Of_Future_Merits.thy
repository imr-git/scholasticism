theory Voluntary_Assent_And_Hope_Of_Future_Merits
  imports Two_Orders_Of_Ends_And_The_Need_For_Charity
begin

lemma the_rank_of_faith_does_not_transfer_the_conditions_of_infused_prudence:
  "\<exists> (holds :: bool \<Rightarrow> bool) (rank :: bool \<Rightarrow> nat) charity.
    rank False < rank True \<and> (holds False \<longrightarrow> charity) \<and> holds True \<and> \<not> charity"
  by (rule exI[where x="\<lambda>v. v = True"], rule exI[where x="\<lambda>v. if v then 1 else 0"],
      rule exI[where x=False], simp)

lemma augustines_voluntary_believer_can_assent_without_the_perfection_of_the_will:
  assumes belief: "assents person" and willing: "\<And>p. assents p \<Longrightarrow> voluntary p"
    and absent: "\<not> charity person" and form: "\<forall>p. formed p \<longrightarrow> rightlyWills p"
    and love: "\<forall>p. rightlyWills p \<longrightarrow> charity p"
  shows "voluntary person \<and> assents person \<and> \<not> formed person"
proof -
  have "assents person \<and> \<not> formed person"
    by (rule unformed_faith_lacks_the_perfection_of_virtue
      [where a=person and assents=assents and formed=formed and rightlyWills=rightlyWills and charity=charity, OF belief absent form love])
  with willing show ?thesis by blast
qed

lemma distinct_stages_in_the_generation_of_faith_hope_and_charity_allow_an_unformed_interval:
  fixes onset :: "'v \<Rightarrow> nat"
  assumes first: "onset faith < onset hope" and second: "onset hope < onset charity"
    and perfection: "better charity faith \<and> better charity hope"
  shows "(onset faith < onset charity \<and> better charity faith \<and> better charity hope) \<and>
    (\<exists>t. onset faith \<le> t \<and> t < onset hope) \<and> (\<exists>t. onset hope \<le> t \<and> t < onset charity)"
proof -
  have transitive: "\<forall>x y z. onset x < onset y \<longrightarrow> onset y < onset z \<longrightarrow> onset x < onset z"
    by auto
  have precedence: "onset faith < onset charity \<and> better charity faith \<and> better charity hope"
    by (rule generation_and_perfection_have_different_orders
      [where generatedEarlier="\<lambda>v w. onset v < onset w" and faith=faith and hope=hope and charity=charity
        and morePerfect=better, OF first second transitive perfection])
  have one: "\<exists>t. onset faith \<le> t \<and> t < onset hope" using first by auto
  have two: "\<exists>t. onset hope \<le> t \<and> t < onset charity" using second by auto
  from precedence one two show ?thesis by blast
qed

lemma hoping_on_the_basis_of_merits_one_proposes_to_acquire_can_lack_charity_now:
  assumes "expects person" "proposes person" "\<not> charity person"
    "\<And>p. merits p \<Longrightarrow> charity p" "\<And>p. perfectHope p \<Longrightarrow> merits p"
  shows "(expects person \<and> proposes person) \<and> \<not> merits person \<and> \<not> perfectHope person"
  using assms by blast

lemma performing_a_just_deed_without_right_choice_does_not_manifest_perfect_justice:
  assumes "justMatter act" "\<not> rightChoice act" "\<And>a. actOfPerfectJustice a \<Longrightarrow> rightChoice a"
  shows "justMatter act \<and> \<not> actOfPerfectJustice act"
  using assms by blast

end
