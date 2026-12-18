(* bst-replay: the `test` capability. Reads a file holding the inputs as
   one s-expression list, (s1 s2 ...), where each element is one case in
   bst-sampler's format, and runs the property over every case in order,
   stopping at the first failure. Prints one JSON line on stdout, like
   the solve runner does, and always exits 0. *)

open BST.Spec_qcheck

type sexp = Atom of string | List of sexp list

exception Parse_error of string

(* A small hand-written reader: the case format is only parentheses,
   atoms, and integers, so a tokenizer suffices. It accepts both leaf
   spellings the workload uses: bst-sampler's "(E)" and the bare "E" of
   etna.toml's witnesses. *)
let parse_sexps (s : string) : sexp list =
  let n = String.length s in
  let pos = ref 0 in
  let is_space c = c = ' ' || c = '\t' || c = '\n' || c = '\r' in
  let skip_spaces () =
    while !pos < n && is_space s.[!pos] do
      incr pos
    done
  in
  let rec one () =
    if !pos >= n then raise (Parse_error "unexpected end of input");
    skip_spaces ();
    if !pos >= n then raise (Parse_error "unexpected end of input");
    let c = s.[!pos] in
    if c = '(' then begin
      incr pos;
      list []
    end
    else if c = ')' then raise (Parse_error "unexpected )")
    else begin
      let start = !pos in
      while
        !pos < n
        && not (is_space s.[!pos])
        && s.[!pos] <> '('
        && s.[!pos] <> ')'
      do
        incr pos
      done;
      Atom (String.sub s start (!pos - start))
    end
  and list acc =
    skip_spaces ();
    if !pos >= n then raise (Parse_error "unclosed (");
    if s.[!pos] = ')' then begin
      incr pos;
      List (List.rev acc)
    end
    else begin
      let x = one () in
      list (x :: acc)
    end
  in
  let rec all acc =
    skip_spaces ();
    if !pos >= n then List.rev acc
    else begin
      let x = one () in
      all (x :: acc)
    end
  in
  all []

let as_int (x : sexp) : int =
  match x with
  | Atom s -> (
      match int_of_string_opt s with
      | Some i -> i
      | None -> failwith ("not an integer: " ^ s))
  | List _ -> failwith "not an integer"

let rec as_tree (x : sexp) : BST.Impl.t =
  match x with
  | Atom "E" -> BST.Impl.E
  | List [ Atom "E" ] -> BST.Impl.E
  | List [ Atom "T"; l; k; v; r ] ->
      BST.Impl.T (as_tree l, as_int k, as_int v, as_tree r)
  | _ -> failwith "not a tree"

(* Print a case back the way it came in, so a counterexample is exactly
   one case in the format bst-sampler prints. *)
let rec print_sexp (x : sexp) : string =
  match x with
  | Atom s -> s
  | List xs -> "(" ^ String.concat " " (List.map print_sexp xs) ^ ")"

(* One case's verdict: Pass, Discard (its precondition, the is_bst
   guards, failed), or Fail. The pred_* cores are shared with the QCheck
   solve runner, so a replay exercises the very property the trial
   ran. *)
let eval_case property (case : sexp) : [ `Pass | `Discard | `Fail ] =
  let args =
    match case with
    | List xs -> xs
    | Atom a -> failwith (Printf.sprintf "%s: a case must be a list, got %s" property a)
  in
  let bad what = failwith (Printf.sprintf "%s: %s" property what) in
  let t x = as_tree x and i x = as_int x in
  let r =
    match (property, args) with
    | "InsertValid", [ t1; k; v ] -> pred_InsertValid (t t1, i k, i v)
    | "DeleteValid", [ t1; k ] -> pred_DeleteValid (t t1, i k)
    | "UnionValid", [ t1; t2 ] -> pred_UnionValid (t t1, t t2)
    | "InsertPost", [ t1; k; k'; v ] -> pred_InsertPost (t t1, i k, i k', i v)
    | "DeletePost", [ t1; k; k' ] -> pred_DeletePost (t t1, i k, i k')
    | "UnionPost", [ t1; t2; k ] -> pred_UnionPost (t t1, t t2, i k)
    | "InsertModel", [ t1; k; v ] -> pred_InsertModel (t t1, i k, i v)
    | "DeleteModel", [ t1; k ] -> pred_DeleteModel (t t1, i k)
    | "UnionModel", [ t1; t2 ] -> pred_UnionModel (t t1, t t2)
    | "InsertInsert", [ t1; k; k'; v; v' ] ->
        pred_InsertInsert (t t1, i k, i k', i v, i v')
    | "InsertDelete", [ t1; k; k'; v ] -> pred_InsertDelete (t t1, i k, i k', i v)
    | "InsertUnion", [ t1; t2; k; v ] -> pred_InsertUnion (t t1, t t2, i k, i v)
    | "DeleteUnion", [ t1; t2; k ] -> pred_DeleteUnion (t t1, t t2, i k)
    | "DeleteInsert", [ t1; k; k'; v ] -> pred_DeleteInsert (t t1, i k, i k', i v)
    | "DeleteDelete", [ t1; k; k' ] -> pred_DeleteDelete (t t1, i k, i k')
    | "UnionDeleteInsert", [ t1; t2; k; v ] ->
        pred_UnionDeleteInsert (t t1, t t2, i k, i v)
    | "UnionUnionIdem", [ t1 ] -> pred_UnionUnionIdem (t t1)
    | "UnionUnionAssoc", [ t1; t2; t3 ] -> pred_UnionUnionAssoc (t t1, t t2, t t3)
    | _ -> bad "unknown property, or wrong number of case elements"
  in
  match r with None -> `Discard | Some true -> `Pass | Some false -> `Fail

let run_cases property (cases : sexp list) =
  let passed = ref 0 in
  let discarded = ref 0 in
  let start = Unix.gettimeofday () in
  let result =
    let rec loop = function
      | [] -> `Done
      | c :: rest -> (
          match eval_case property c with
          | `Pass ->
              incr passed;
              loop rest
          | `Discard ->
              incr discarded;
              loop rest
          | `Fail -> `FoundBug c)
    in
    loop cases
  in
  let elapsed_ns =
    int_of_float ((Unix.gettimeofday () -. start) *. 1_000_000_000.)
  in
  (result, !passed, !discarded, elapsed_ns)

let () =
  if Array.length Sys.argv < 3 then begin
    Printf.eprintf "Usage: %s <tests> <property>\n" Sys.argv.(0);
    Printf.eprintf
      "Tests should be a file holding the inputs as one s-expression list, or the list itself.\n";
    flush stderr;
    exit 2
  end;
  let inputs = Sys.argv.(1) in
  let property = Sys.argv.(2) in
  let read path =
    let ic = open_in path in
    let n = in_channel_length ic in
    let s = really_input_string ic n in
    close_in ic;
    s
  in
  let text = if Sys.file_exists inputs then read inputs else inputs in
  try
    let cases =
      match parse_sexps text with
      | [ List xs ] -> xs
      | _ -> failwith "the inputs must be exactly one s-expression list"
    in
    let result, passed, discarded, elapsed_ns = run_cases property cases in
    let tests = passed + discarded in
    (match result with
    | `Done ->
        Printf.printf
          "{\"status\":\"passed\",\"tests\":%d,\"discarded\":%d,\"time\":\"%dns\"}\n"
          tests discarded elapsed_ns
    | `FoundBug cex ->
        Printf.printf
          "{\"status\":\"found_bug\",\"tests\":%d,\"discarded\":%d,\"time\":\"%dns\",\"counterexample\":\"%s\"}\n"
          (tests + 1)
          discarded elapsed_ns
          (String.escaped (print_sexp cex)));
    flush stdout
  with e ->
    Printf.printf
      "{\"status\":\"aborted\",\"tests\":0,\"discarded\":0,\"time\":\"0ns\",\"error\":\"%s\"}\n"
      (String.escaped (Printexc.to_string e));
    flush stdout
