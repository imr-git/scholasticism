theory The_Just_Gift_And_The_Perfect_Work_Of_Patience
  imports Moral_Virtue_Comparisons Liberality_And_Use
begin

lemma rational_subject_social_object_and_the_stakes_of_life_order_three_virtues:
  fixes inWill another passions mortal :: "'v \<Rightarrow> bool" and higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes will: "inWill justice" and due: "another justice" and risk: "mortal courage"
    and both: "passions courage \<and> passions temperance" and lesser: "\<not> mortal temperance"
    and social: "\<And>v w. inWill v \<Longrightarrow> another v \<Longrightarrow> passions w \<Longrightarrow> higher v w"
    and life: "\<And>v w. mortal v \<Longrightarrow> passions w \<Longrightarrow> \<not> mortal w \<Longrightarrow> higher v w"
  shows "(higher justice courage \<and> higher courage temperance) \<and> higher justice temperance"
proof -
  have bridge: "\<forall>v w. inWill v \<longrightarrow> another v \<longrightarrow> passions w \<longrightarrow> higher v w" using social by blast
  have brave: "passions courage" using both by blast
  have first: "higher justice courage"
    by (rule justice_precedes_temperance_in_the_comparison_of_moral_virtues[
      where perfectsWill=inWill and rendersDue=another and governsPassions=passions and outranks=higher
      and justice=justice and temperance=courage, OF will due brave bridge])
  from first both will due life lesser risk social show ?thesis by blast
qed

lemma giving_freely_depends_on_title_and_justice_can_be_done_without_a_gift:
  fixes freeGift holdsTitle respectsTitle discharges just :: "'a \<Rightarrow> bool"
  assumes "discharges payment" "\<not> freeGift payment" "\<And>a. freeGift a \<Longrightarrow> holdsTitle a"
    "\<And>a. holdsTitle a \<Longrightarrow> respectsTitle a" "\<And>a. discharges a \<Longrightarrow> just a"
  shows "(\<forall>a. freeGift a \<longrightarrow> respectsTitle a) \<and> (\<exists>a. just a \<and> \<not> freeGift a)"
  using assms by blast

lemma removing_disordered_sorrow_excludes_the_three_reactions_that_depend_on_it:
  assumes "\<And>a. patient a \<Longrightarrow> \<not> sorrow a" "\<And>a. unjustRevenge a \<Longrightarrow> sorrow a"
    "\<And>a. hatred a \<Longrightarrow> sorrow a" "\<And>a. anger a \<Longrightarrow> sorrow a" "patient a"
  shows "\<not> sorrow a \<and> \<not> unjustRevenge a \<and> \<not> hatred a \<and> \<not> anger a"
  using assms by blast

lemma peaceful_endurance_is_necessary_for_courage_but_does_not_suffice:
  "\<exists>(endures :: bool \<Rightarrow> bool) (facesDueDanger :: bool \<Rightarrow> bool).
    (\<forall>p. (endures p \<and> facesDueDanger p) \<longrightarrow> endures p) \<and>
    (\<exists>p. endures p \<and> \<not> facesDueDanger p) \<and> (\<exists>p. endures p \<and> facesDueDanger p)"
  by (rule exI[where x="\<lambda>p. True"], rule exI[where x="\<lambda>p. p = True"], auto)

lemma magnanimity_can_heighten_justice_while_presupposing_its_presence:
  fixes just great :: "'p \<Rightarrow> bool" and ordinary enhanced :: "'p \<Rightarrow> nat"
  assumes "\<And>p. great p \<Longrightarrow> just p" "\<And>p. great p \<Longrightarrow> ordinary p < enhanced p"
    "great bearer" "just other" "\<not> great other"
  shows "(just bearer \<and> ordinary bearer < enhanced bearer) \<and> \<not> (\<forall>p. just p \<longrightarrow> great p)"
  using assms by blast

lemma public_benefit_in_peace_adds_a_context_to_the_comparison_in_war:
  assumes "braveService war" "justService war" "justService peace" "\<not> braveService peace"
  shows "(\<exists>c. justService c \<and> braveService c) \<and> (\<exists>c. justService c \<and> \<not> braveService c)"
  using assms by blast

lemma a_gift_can_add_to_the_just_payment_that_can_already_stand_on_its_own:
  fixes owned owed repayment extraGift :: "'a \<Rightarrow> bool"
  assumes own: "owned gift" and gratuitous: "\<not> owed gift" and paid: "repayment payment"
    and debt: "\<forall>a. repayment a \<longrightarrow> owed a" and free: "\<forall>a. extraGift a \<longrightarrow> \<not> owed a"
  shows "(\<exists>a. owned a \<and> \<not> repayment a) \<and> (\<exists>a. repayment a \<and> \<not> extraGift a)"
proof -
  have beyond: "\<exists>a. owned a \<and> \<not> repayment a"
    by (rule a_free_gift_of_ones_own_differs_from_returning_the_recipients_due[
      where fromOwnProperty=owned and alreadyOwed=owed and strictRepayment=repayment and gift=gift,
      OF own gratuitous debt])
  from beyond paid debt free show ?thesis by blast
qed

end
