(* Check a fresh proof after removing the specified positions in Isabelle.
   Positions count meta-premises first and then object-level antecedents. *)
local
  val root = Path.explode "output/audit-work";
  val loaded = Thy_Info.get_names ();
  val theology = exists (fn s => Long_Name.base_name s = "Sacramental_Causality") loaded;
  val label = if theology then "theology" else "suarez";
  val targets = File.read_lines (root + Path.basic "paired.tsv")
    |> map (fn s => case space_explode "\t" s of
          [name,k,dels] => (name,(k,map Value.parse_int (space_explode "," dels)))
        | _ => error "Malformed input")
    |> Symtab.make;
  val out = TextIO.openOut ("output/audit-work/" ^ label ^ "-paired.tsv");
  fun object_drop indices (c $ Abs (x,T,t)) =
        if is_Const c andalso fst (dest_Const c) = "HOL.All" then
          c $ Abs (x,T,object_drop indices t)
        else error "Unexpected binder"
    | object_drop [0] ((Const ("HOL.implies",_) $ _) $ b) = b
    | object_drop _ _ = error "Unsupported implication";
  fun trial thy th (k,positions) =
    let
      val prems = Thm.prems_of th;
      val keep = map_filter (fn (i,t) => if member (op =) positions i then NONE else SOME t) (map_index I prems);
      val inner = map_filter (fn i => if i >= length prems then SOME (i - length prems) else NONE) positions;
      val concl = if null inner then Thm.concl_of th
        else HOLogic.mk_Trueprop (object_drop inner (HOLogic.dest_Trueprop (Thm.concl_of th)));
      val (props,ctxt) = Variable.import_terms true [Logic.list_implies (keep,concl)] (Proof_Context.init_global thy);
      val prop = the_single props;
      fun method context = auto_tac context THEN
        ALLGOALS (Metis_Tactic.metis_tac [] ATP_Problem_Generate.combsN context []);
      fun attempt tactic = Exn.capture (Timeout.apply (seconds 2.0)
        (fn () => Goal.prove ctxt [] [] prop (fn {context,...} => tactic context))) ();
      val result = (case attempt method of
          Exn.Res proof => Exn.Res proof
        | Exn.Exn e => if Exn.is_interrupt e then Exn.reraise e
                       else attempt (fn context => HEADGOAL (blast_tac context)));
      val state = (case result of Exn.Res thm =>
          if null (Thm_Deps.all_oracles [thm]) andalso Thm.nprems_of thm = length keep
          then "proved" else error ("Untrusted proof: " ^ k)
        | Exn.Exn e => if Exn.is_interrupt e then Exn.reraise e else "open");
      val render = Syntax.string_of_term ctxt #> YXML.content_of
        #> String.translate (fn c => if Char.isSpace c then " " else str c);
    in TextIO.output(out, space_implode "\t" [k,commas (map string_of_int positions),state,render prop] ^ "\n") end;
  fun process group =
    let
      val thy = Thy_Info.get_theory group;
      fun scan (id: Proofterm.thm_id,n) =
        let val full = Long_Name.base_name (#theory_name id) ^ "/" ^ Thm_Name.print n
        in case Symtab.lookup targets full of
            NONE => ()
          | SOME request => trial thy (Global_Theory.get_thm_name thy (n,Position.none)) request end;
    in List.app scan (Global_Theory.dest_thm_names thy) end;
  val relevant = Symtab.keys targets |> map (hd o space_explode "/") |> Symtab.make_set;
  val _ = List.app process (filter (Symtab.defined relevant o Long_Name.base_name) loaded);
in
  val _ = TextIO.closeOut out;
end;
