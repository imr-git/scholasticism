theory Two_Grounds_Of_Opposition
  imports Moral_Passions
begin

datatype contrast_ground = OpposedObjects | DirectionAboutOneObject

inductive attested_contrast :: "contrast_ground \<Rightarrow> passion \<Rightarrow> passion \<Rightarrow> bool" where
  hope_and_fear: "attested_contrast OpposedObjects Hope Fear"
| hope_and_despair: "attested_contrast DirectionAboutOneObject Hope Despair"
| daring_and_fear: "attested_contrast DirectionAboutOneObject Daring Fear"
| reverse_contrast: "attested_contrast g a b \<Longrightarrow> attested_contrast g b a"

lemma fear_has_contraries_on_two_grounds_and_the_objects_agree_only_on_one_of_them:
  "attested_contrast OpposedObjects Fear Hope \<and> passion_object Fear \<noteq> passion_object Hope \<and>
   attested_contrast DirectionAboutOneObject Fear Daring \<and> passion_object Fear = passion_object Daring"
proof -
  have pair: "paired Fear = Some Daring" by simp
  from paired_objects[OF pair] have same: "passion_object Fear = passion_object Daring"
    using faculty_of.simps(9) by blast
  show ?thesis using same reverse_contrast[OF hope_and_fear] reverse_contrast[OF daring_and_fear] by simp
qed

lemma no_single_partner_can_record_all_the_contraries_aquinas_gives_for_fear:
  "attested_contrast DirectionAboutOneObject Hope Despair \<and> \<not> (\<exists>partner :: passion \<Rightarrow> passion. \<forall>g a b. attested_contrast g a b \<longrightarrow> partner a = b)"
proof -
  from fear_has_contraries_on_two_grounds_and_the_objects_agree_only_on_one_of_them
  have first: "attested_contrast OpposedObjects Fear Hope" and second: "attested_contrast DirectionAboutOneObject Fear Daring" by blast+
  have distinct: "Hope \<noteq> Daring" by simp
  show ?thesis using hope_and_despair first second distinct by metis
qed

lemma approach_and_withdrawal_can_concern_one_terminus_while_other_changes_reverse_two_positive_termini:
  fixes generation corruption whitening blackening :: "'change"
    and being white black :: "'terminus"
    and startsAt endsAt :: "'change \<Rightarrow> 'terminus \<Rightarrow> bool"
  assumes coming: "endsAt generation being"
    and going: "startsAt corruption being"
    and lightening: "startsAt whitening black \<and> endsAt whitening white"
    and darkening: "startsAt blackening white \<and> endsAt blackening black"
    and different: "white \<noteq> black"
  shows "((\<exists> t. endsAt generation t \<and> startsAt corruption t)) \<and> ((\<exists> a. (\<exists> b. a \<noteq> b \<and> startsAt whitening a \<and> endsAt whitening b \<and> startsAt blackening b \<and> endsAt blackening a)))"
proof (intro conjI)
  show "\<exists>t. endsAt generation t \<and> startsAt corruption t" using coming going by blast
  show "\<exists>a b. a \<noteq> b \<and> startsAt whitening a \<and> endsAt whitening b \<and> startsAt blackening b \<and> endsAt blackening a"
    by (intro exI[of _ black] exI[of _ white]; use different lightening darkening in auto)
qed

lemma retreat_from_a_good_can_be_explained_by_its_difficulty_and_need_not_be_retreat_from_good_as_good:
  fixes prize :: "'thing"
    and goodness difficulty :: "'aspect"
    and attractive daunting :: "'thing \<Rightarrow> 'aspect \<Rightarrow> bool"
    and approaches withdraws :: "'thing \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes worth: "attractive prize goodness"
    and obstacle: "daunting prize difficulty"
    and attraction: "(\<forall> g a. attractive g a \<longrightarrow> approaches g a)"
    and despair: "(\<forall> g a. daunting g a \<longrightarrow> withdraws g a)"
    and quaGood: "\<not> withdraws prize goodness"
  shows "(approaches prize goodness \<and> withdraws prize difficulty) \<and> goodness \<noteq> difficulty \<and> \<not> ((\<forall> g a b. approaches g a \<longrightarrow> \<not> withdraws g b))"
using assms by blast

lemma ordering_one_passion_to_another_does_not_require_it_to_inherit_every_ground_of_opposition:
  fixes fear daring :: "'episode"
    and endOf :: "'episode \<Rightarrow> 'endstate"
    and danger :: "'thing"
    and about :: "'episode \<Rightarrow> 'thing \<Rightarrow> bool"
    and approaches withdraws :: "'episode \<Rightarrow> bool"
    and concupiscibleEnd :: "'endstate \<Rightarrow> bool"
  assumes shared: "about fear danger \<and> about daring danger"
    and orientation: "withdraws fear \<and> approaches daring"
    and distinct: "(\<forall> e. withdraws e \<longrightarrow> \<not> approaches e)"
    and service: "concupiscibleEnd (endOf fear) \<and> concupiscibleEnd (endOf daring)"
  shows "(concupiscibleEnd (endOf fear) \<and> concupiscibleEnd (endOf daring)) \<and> fear \<noteq> daring \<and> ((\<exists> g. about fear g \<and> about daring g))"
using assms by blast

end
