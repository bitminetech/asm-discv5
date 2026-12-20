import ImportedProofs.Secp256k1Sign.LinuxCurve

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.Linked (Images Scheduled)
open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Secp256k1.PointMul.RISCV64 (ChildOp childDecode decodeChild)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldImage)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

def field_program (k : FieldOp) (p : Addr) : Images Unit where
  bytes _ := fieldImage k
  address _ := p
  decoder _ := decodeChild

theorem field_checked (k : FieldOp) (p : Addr) : Checked (field_program k p) :=
  assemble fun _ => field_body k

/-- Lift the supplier's AES instruction vocabulary to the linked curve vocabulary.
    As in PointMul.RISCVLinked, keep both the indexed and live-memory decodings. -/
private def liftSite (p : Nat × ChildOp) : Nat × Op := (p.1, .core p.2)

private theorem scan_child (bytes : List (Array UInt8)) (limit start : Nat) :
    decodeSequence decodeChild Op.width limit start bytes =
      (decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width limit start bytes).map (List.map liftSite) := by
  induction bytes generalizing start with
  | nil => by_cases h : start = limit <;> simp [decodeSequence, h]
  | cons chunk rest ih =>
    cases h : childDecode chunk with
    | none => simp [decodeSequence, decodeChild, h]
    | some op =>
      by_cases width : 0 < op.width ∧ op.width = chunk.size
      · have nonempty : 0 < chunk.size := width.2 ▸ width.1
        simp [decodeSequence, decodeChild, h, guard, bind, pure, Op.width, width, nonempty,
          ih, Option.map]
        cases decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width limit (start + chunk.size) rest <;> rfl
      · simp [decodeSequence, decodeChild, h, guard, bind, pure, Op.width, width, failure]

private theorem child_site (bytes : List (Array UInt8)) (off : Nat) :
    instructionAt (decodeSequence decodeChild Op.width (byteLength bytes) 0 bytes) off =
      (Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes off).map Op.core := by
  unfold Crypto.P256.ModAdd.RISCV64.Linked.decodeAt
  rw [scan_child]
  unfold instructionAt
  cases decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width (byteLength bytes) 0 bytes with
  | none => rfl
  | some ops =>
    change ((ops.map liftSite).find? (fun p => p.1 == off)).bind (some ∘ Prod.snd) =
      ((ops.find? (fun p => p.1 == off)).bind (some ∘ Prod.snd)).map Op.core
    rw [List.find?_map]
    change ((ops.find? (fun p => p.1 == off)).map liftSite).bind _ =
      ((ops.find? (fun p => p.1 == off)).bind _).map _
    cases ops.find? (fun p => p.1 == off) <;> rfl

private theorem field_fetch {k : FieldOp} {p : Addr} {s : CPU} {op : ChildOp}
    (fetched : Crypto.P256.ModAdd.RISCV64.Linked.fetch (fieldImage k) p s = some op) :
    (field_program k p).fetch () s = some (.core op) := by
  unfold Images.fetch Images.decode
  dsimp only [field_program]
  rw [child_site]
  unfold Crypto.P256.ModAdd.RISCV64.Linked.fetch at fetched
  cases expected : Crypto.P256.ModAdd.RISCV64.Linked.decodeAt (fieldImage k) (s.pc - p).toNat with
  | none =>
    rw [expected] at fetched
    contradiction
  | some opAt =>
    rw [expected] at fetched
    change (childDecode (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc opAt.width)).map Op.core =
      some (.core op)
    exact congrArg (Option.map Op.core) fetched

theorem field_schedule {k : FieldOp} {p : Addr} {s t : CPU}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {events : List (List Access)}
    (exec : Crypto.P256.ModAdd.RISCV64.Linked.Scheduled (fieldImage k) p env tick s events t) :
    Scheduled (field_program k p) env tick s events t := by
  induction exec with
  | nil => exact .nil _ _
  | @step tick s t op events fetched grants _ ih =>
    exact Scheduled.step (r := ()) (op := .core op) (field_fetch fetched) grants ih

end Discv5.IDSign.RISCV64.Linux
