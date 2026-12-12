theory Foundations10
  imports Main
begin

text \<open>DM 10.1, paragraphs 12–21. A feature is good for a subject insofar as it is fitting for it. That
  suitability can make it desirable even if no one desires it. What suits a subject can also suit
  another, and in some cases the subject itself supplies what makes it good in the relevant respect.\<close>
lemma suitability_and_appetibility:
  fixes perfection bearer :: "'a"
    and suitable goodFor desirableFor isDesiredBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_fitting: "suitable perfection bearer"
      and premise_goodness: "(\<forall>x y. goodFor x y \<longleftrightarrow> suitable x y)"
      and premise_appetibility: "(\<forall>x y. suitable x y \<longrightarrow> desirableFor x y)"
      and premise_withoutDesire: "\<not> isDesiredBy perfection bearer"
  shows "goodFor perfection bearer \<and> desirableFor perfection bearer \<and> \<not> isDesiredBy perfection bearer"
  using assms by blast

text \<open>DM 10.2, paragraphs 3–7, 19, 24–31. An object can be sought as a means to something else, because it
  gives pleasure, or because it is fitting in itself. The last category includes both natural
  suitability and moral rightness. The same object can be sought under more than one description.\<close>
lemma the_three_goods:
  fixes good soughtAsMeans soughtForPleasure instrumentallyGood pleasant fitting :: "'a \<Rightarrow> bool"
  assumes premise_orientation: "(\<forall>x. good x \<longrightarrow> soughtAsMeans x \<or> soughtForPleasure x \<or> fitting x)"
      and premise_means: "(\<forall>x. soughtAsMeans x \<longrightarrow> instrumentallyGood x)"
      and premise_delight: "(\<forall>x. soughtForPleasure x \<longrightarrow> pleasant x)"
  shows "(\<forall>x. good x \<longrightarrow> instrumentallyGood x \<or> pleasant x \<or> fitting x)"
  using assms by blast

text \<open>DM 10.3, paragraphs 3–9, 18–27. The argument assumes that everything that is has something fitting
  to its own nature and is suitable for something. It follows that everything in that domain is good
  in some respect. The standard varies with the kind of thing, down to the limited capacities of
  matter or a relation.\<close>
lemma convertible_goodness:
  fixes being good :: "'a \<Rightarrow> bool"
    and hasFittingPerfection suitedTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_intrinsic: "(\<forall>x. being x \<longrightarrow> (\<exists>p. hasFittingPerfection x p))"
      and premise_denomination: "(\<forall>x p. hasFittingPerfection x p \<longrightarrow> good x)"
      and premise_foundation: "(\<forall>x. good x \<longrightarrow> being x)"
      and premise_communication: "(\<forall>x. being x \<longrightarrow> (\<exists>y. suitedTo x y))"
  shows "((\<forall>x. good x \<longleftrightarrow> being x)) \<and> ((\<forall>x. good x \<longrightarrow> (\<exists>y. suitedTo x y)))"
  using assms by blast

end
