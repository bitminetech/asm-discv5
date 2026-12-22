import Reference.Discv5StepValidation

open Discv5

private structure Cursor where
  bytes : ByteArray
  offset : Nat := 0

private def take (cursor : Cursor) (n : Nat) : Except String (Vector UInt8 n × Cursor) :=
  let stop := cursor.offset + n
  if fit : stop ≤ cursor.bytes.size then
    let field := cursor.bytes.extract cursor.offset stop
    have size : field.size = n := by
      rw [ByteArray.size_extract, Nat.min_eq_left fit]
      exact Nat.add_sub_cancel_left _ _
    .ok (⟨field.data, size⟩, {cursor with offset := stop})
  else
    .error s!"truncated vector field at byte {cursor.offset}"

private def number (cursor : Cursor) : Except String (Nat × Cursor) := do
  let (field, next) ← take cursor 8
  let value := field.toList.foldr (fun byte rest => byte.toNat + 256 * rest) 0
  return (value, next)

private def name (cursor : Cursor) : Except String (String × Cursor) := do
  let (length, cursor) ← number cursor
  let (bytes, cursor) ← take cursor length
  let some name := String.fromUTF8? ⟨bytes.toArray⟩ | throw "invalid UTF-8 case name"
  return (name, cursor)

private def blob (c : Cursor) : Except String (ByteArray × Cursor) := do
  let (n,c) ← number c
  let (bytes,c) ← take c n
  return (⟨bytes.toArray⟩,c)


private def le (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun k : Fin 8 => UInt8.ofNat (n >>> (8*k.val))⟩

private def stream (bs : ByteArray) : Step.Stream :=
  fun j => (bs.data[j]?.getD 0).toBitVec

private def validate (b : ByteArray) (expected : Nat) : Except String Unit := do
  let check := Step.preflight 65536 (stream b) b.size
  unless (check (Step.room 1)).status.toNat == expected do throw "unexpected event status"
  unless (check (Step.room 1 - 1)).status.toNat == (if expected == 3 then 3 else 1) do
    throw "incorrect action-room priority"
  unless Step.preflight 65535 (stream b) b.size (Step.room 1) == .short do
    throw "incorrect scratch priority"

private def pad (n : Nat) (xs : ByteArray) : ByteArray :=
  xs ++ ⟨Array.replicate (n - xs.size) 0⟩

private def listBytes (n : Nat) (xs : ByteArray) : ByteArray :=
  le (24+n) ++ le 24 ++ le xs.size ++ pad n xs

private def header (d : OnDatagram.Delivery) : ByteArray :=
  let h := d.header
  let first : ByteArray := ⟨h.maskingIv.toArray⟩ ++ pad 16 ⟨h.nonce.toArray⟩
  let more := match h.authdata with
    | .message id => pad 160 ⟨id.toArray⟩ ++ listBytes 300 .empty
    | .whoareyou token seq =>
      pad 32 .empty ++ (⟨token.toArray⟩ : ByteArray) ++ le seq.toNat ++ pad 104 .empty ++ listBytes 300 .empty
    | .handshake id signature pub enr =>
      pad 56 ⟨id.toArray⟩ ++ signature ++ pad 40 pub ++ listBytes 300 enr
  pad 528 (first ++ le h.authdata.flag.toNat ++ more) ++ listBytes 512 ⟨h.associated.toArray⟩

private def packet (c : Cursor) (emit : Bool) : Except String (Cursor × ByteArray) := do
  let mut out := ByteArray.empty
  let (pkt,c) ← blob c
  let (node,c) ← take c 32
  let (status,c) ← number c
  let (flag,c) ← number c
  let (iv,c) ← take c 16
  let (nonce,c) ← take c 12
  let (src,c) ← take c 32
  let (challenge,c) ← take c 16
  let (sequence,c) ← number c
  let (sig,c) ← take c 64
  let (ephemeral,c) ← take c 40
  let (record,c) ← blob c
  let (associated,c) ← blob c
  let (_,c) ← take c 24
  let (_,c) ← blob c
  let (_,c) ← number c
  let padding := (8 - pkt.size % 8) % 8
  let addr : ByteArray := ⟨Array.ofFn fun k : Fin 16 => UInt8.ofNat (k.val+1)⟩
  -- Exercise the first non-UDP port and a word with all upper bytes set.
  for (family,port) in [(4,30303),(6,30303),(4,65536),(6,0xfedcba987654765f)] do
    let ep := le port ++ le family ++ addr
    let event := le (56+pkt.size+padding) ++ le 1 ++ ep ++ le pkt.size ++ pkt ++
      (⟨Array.replicate padding 0⟩ : ByteArray)
    validate event (if pkt.size ≤ 1280 then 0 else 3)
    let i := Step.datagram (stream event) 0 node
    unless i.packet == pkt do throw "changed packet"
    for k in [:32] do
      if h : k < 32 then
        let expected := if family == 4 && k ≥ 20 then 0 else ep[k]!
        unless i.sender.canonical ⟨k,h⟩ == expected.toBitVec do throw "endpoint mismatch"
    let result := OnDatagram.reference i
    if emit then
      unless pkt.size ≤ 1280 do throw "oversized native vector"
      let canonical : ByteArray := ⟨Array.ofFn fun k => UInt8.ofBitVec (i.sender.canonical k)⟩
      let choice := result.map fun d => match d.destination with
        | .message => 0 | .whoareyou => 1 | .handshake => 2
      let payload := (result.map header).getD (pad 1064 .empty)
      unless payload.size == 1064 do throw "bad header size"
      out := out ++ le (choice.getD 3) ++ (⟨node.toArray⟩ : ByteArray) ++ canonical ++
        pad 1336 event ++ listBytes 1280 pkt ++ payload
    match result with
    | none => unless status == 6 do throw "unexpected drop"
    | some d =>
      unless status == 0 && d.packet == pkt && d.header.maskingIv == iv &&
          d.header.nonce == nonce && d.header.associated == associated.data.toList do
        throw "header mismatch"
      match d.header.authdata with
      | .message id =>
        unless flag == 0 && id == src && d.destination == .message do throw "message mismatch"
      | .whoareyou token seq =>
        unless flag == 1 && token == challenge && seq.toNat == sequence && d.destination == .whoareyou do
          throw "WHOAREYOU mismatch"
      | .handshake id signature pub enr =>
        unless flag == 2 && id == src && signature.data == sig.toArray &&
            pub.data == (ephemeral.take 33).toArray && enr == record && d.destination == .handshake do
          throw "handshake mismatch"
  return (c,out)

private def steps (c : Cursor) : Except String (Nat × Cursor) := do
  let (kind,c) ← number c
  match kind with
  | 1 =>
    let (n,c) ← number (← take c 72).2
    let mut cursor := c
    for _ in [:n] do
      let (event,c) ← blob cursor
      let (status,c) ← number c
      validate event status
      cursor := (← blob c).2
    return (n,cursor)
  | 2 => return (0,(← take c 96).2)
  | 3 => return (0,(← take c 32).2)
  | 4 => return (0,(← take c 64).2)
  | 5 =>
    let (n,c) ← number (← take c 112).2
    let mut cursor := c
    for _ in [:n] do
      let (_,c) ← blob (← take cursor 32).2
      cursor := (← take c 8).2
    let (count,c) ← number cursor
    return (0,(← take c (80 * count)).2)
  | _ => throw s!"unknown step kind {kind}"


private def check (bs : ByteArray) (tag : Nat) : Except String (Nat × ByteArray) := do
  let mut out := ByteArray.empty
  let (magic,c) ← take ⟨bs,0⟩ 8
  unless (⟨magic.toArray⟩ : ByteArray) == "DISCV5V1".toUTF8 do throw "invalid fixture header"
  let (n,c) ← number c
  let mut cursor := c
  let mut total := 0
  for _ in [:n] do
    let (kind,c) ← number cursor
    let (label,c) ← name c
    unless tag == kind do throw s!"{label}: unexpected tag"
    try
      if tag == 3 then
        let emit := label.startsWith "devp2p/" ||
          ["valid/0","valid/1","valid/2","broken/flag-3"].contains label
        let (next,chunk) ← packet c emit
        cursor := next
        out := out ++ chunk
        total := total + 1
      else
        let (count,next) ← steps c
        cursor := next
        total := total + count
    catch e => throw s!"{label}: {e}"
  unless cursor.offset == bs.size && total > 0 do throw "incomplete fixture"
  return (total,out)

def main (args : List String) : IO Unit := do
  let packets :: events :: rest := args | throw (IO.userError "expected packet.bin and step.bin")
  for (path,tag) in [(packets,3),(events,8)] do
    match check (← IO.FS.readBinFile path) tag with
    | .ok (count,output) =>
      if tag == 3 then
        unless output.size == 32 * 3776 do throw (IO.userError s!"unexpected native extent {output.size}")
        if let [file] := rest then IO.FS.writeBinFile file output
      IO.println s!"{path}: {count} cases passed"
    | .error msg => throw (IO.userError msg)
