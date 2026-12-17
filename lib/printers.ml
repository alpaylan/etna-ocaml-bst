(* Case printers: the format `bst-sampler` prints, which the solve
   runners' counterexamples and the `test` runner's inputs share, so a
   counterexample is exactly one replayable case. *)

let tree = Impl.to_string
let pint = string_of_int

let p2 (p1, p2) (x1, x2) =
  Printf.sprintf "(%s %s)" (p1 x1) (p2 x2)

let p3 (p1, p2, p3) (x1, x2, x3) =
  Printf.sprintf "(%s %s %s)" (p1 x1) (p2 x2) (p3 x3)

let p4 (p1, p2, p3, p4) (x1, x2, x3, x4) =
  Printf.sprintf "(%s %s %s %s)" (p1 x1) (p2 x2) (p3 x3) (p4 x4)

let p5 (p1, p2, p3, p4, p5) (x1, x2, x3, x4, x5) =
  Printf.sprintf "(%s %s %s %s %s)" (p1 x1) (p2 x2) (p3 x3) (p4 x4) (p5 x5)
