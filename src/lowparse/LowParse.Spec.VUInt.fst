module LowParse.Spec.VUInt
include LowParse.Spec.Int
include LowParse.Spec.Bytes

let f (x: nat) : Pure (nat * nat)
  (requires (x < 256))
  (ensures (fun (y, z) ->
    y < 4 /\
    z < 64 /\
    x == 64 `Prims.op_Multiply` y + z
  ))
= let y = x / 64 in
  let z = x % 64 in
  (y, z)
  
let g (yz: nat * nat) : Pure nat
  (requires (
    let (y, z) = yz in
    y < 4 /\
    z < 64
  ))
  (ensures (fun x ->
    let (y, z) = yz in
    x == 64 `Prims.op_Multiply` y + z /\
    x < 256
  ))
= let (y, z) = yz in
  64 `Prims.op_Multiply` y + z

let div_eucl_inj (y1 z1 y2 z2: nat) : Lemma
  (requires (z1 < 64 /\ z2 < 64 /\ 64 `Prims.op_Multiply` y1 + z1 == 64 `Prims.op_Multiply` y2 + z2))
  (ensures (z1 == z2 /\ y1 == y2))
= ()

let fog (yz: nat * nat) : Lemma (requires (let (y, z) = yz in y < 4 /\ z < 64)) (ensures (
  f (g yz) == yz
)) = ()

module U8 = FStar.UInt8
module By = FStar.Bytes

type t_payload = (b: By.bytes { By.length b == 0 \/ By.length b == 1 \/ By.length b == 3 \/ By.length b == 7})

type t = (u: U8.t { U8.v u < 64 } ) * t_payload

let parse_t_payload_kind = {
  parser_kind_subkind = Some ParserStrong;
  parser_kind_low = 0;
  parser_kind_high = Some 7;
  parser_kind_metadata = { parser_kind_metadata_total = false; };
}

let parse_t_payload (x: U8.t) : Tot (parser parse_t_payload_kind t) =
    let y = x `U8.div` 64uy in
    let z = x `U8.rem` 64uy in
    match y with
    | 0uy -> weaken parse_t_payload_kind (parse_flbytes 0 `parse_synth` (fun u -> (z, u) <: t))
    | 1uy -> weaken parse_t_payload_kind (parse_flbytes 1 `parse_synth` (fun u -> (z, u) <: t ))
    | 2uy -> weaken parse_t_payload_kind (parse_flbytes 3 `parse_synth` (fun u -> (z, u) <: t))
    | 3uy -> weaken parse_t_payload_kind (parse_flbytes 7 `parse_synth` (fun u -> (z, u) <: t))

#set-options "--z3rlimit 64"

let parse_t_payload_elim
  (x: U8.t)
  (input: bytes)
  (res: t)
  (consumed: consumed_length input)
: Lemma
  (requires (parse (parse_t_payload x) input == Some (res, consumed)))
  (ensures (
    let (z, u) = res in
    z == x `U8.rem` 64uy /\
    By.length u == (match x `U8.div` 64uy with
    | 0uy -> 0
    | 1uy -> 1
    | 2uy -> 3
    | _ -> 7
  )))
= ()

#reset-options

let parse_t_kind = {
  parser_kind_subkind = Some ParserStrong;
  parser_kind_low = 1;
  parser_kind_high = Some 8;
  parser_kind_metadata = { parser_kind_metadata_total = false; };
}

let div_rem_64_inj (x1 x2: U8.t) : Lemma
  (requires (x1 `U8.div` 64uy == x2 `U8.div` 64uy /\ x1 `U8.rem` 64uy == x2 `U8.rem` 64uy))
  (ensures (x1 == x2))
  [SMTPat (x1 `U8.div` 64uy); SMTPat (x2 `U8.div` 64uy); SMTPat (x1 `U8.rem` 64uy); SMTPat (x2 `U8.rem` 64uy)]
= ()

let parse_t_payload_and_then_cases_injective : squash (and_then_cases_injective parse_t_payload) =
  let f (x1 x2: U8.t) (b1 b2: bytes) : Lemma
    (requires (and_then_cases_injective_precond parse_t_payload x1 x2 b1 b2))
    (ensures (x1 == x2))
  = let (Some (u1, cons1)) = parse (parse_t_payload x1) b1 in
    let (Some (u2, cons2)) = parse (parse_t_payload x2) b2 in
    parse_t_payload_elim x1 b1 u1 cons1;
    parse_t_payload_elim x2 b2 u2 cons2
  in
  Classical.forall_intro (fun x -> Classical.forall_intro_3 (fun y z t -> Classical.move_requires (f x y z) t))

let parse_t : parser _ t =
  parse_t_payload_and_then_cases_injective;
  parse_u8 `and_then` parse_t_payload
