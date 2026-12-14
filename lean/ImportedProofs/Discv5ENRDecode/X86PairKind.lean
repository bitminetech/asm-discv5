import ImportedProofs.Discv5ENRDecode.X86PairHead

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)

def pairKindOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (baseAddress .rcx 0)), 3⟩,
    ⟨.mov .d (.mem (baseAddress .r10 16)) (.reg .rax), 4⟩]

def pairKind (t : Cpu) := storeField (loadWord t .rax .rcx 0 3) .rax 16 4

def rowKind (key : Record) : Val := if key.kind = .bytes then 1#64 else 2#64

def pairValueOps : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (baseAddress .rcx 8)), 4⟩,
    ⟨.mov .q (.reg .r9) (.mem (baseAddress .rcx 16)), 4⟩,
    ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩, ⟨.jcc .e 45, 2⟩]

def pairValue (t : Cpu) :=
  let u := loadWord (loadWord t .r8 .rcx 8 4) .r9 .rcx 16 4
  jumped (compared u (u.regs.get .rax) 1 4) .e 45 2

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {n j : Nat}

theorem ScanState.pair_kind (r : ScanState s t a off wire rows) (h : CountRights base layout a s wire)
    (o : OutputRights s a off wire) (g : TableRights s a) (room : n < 128)
    (dst : t.regs.get .r10 = pairPtr s n) (inside : j < rows.size) (cursor : t.regs.get .rcx = rowPtr s j) :
    Run a t pairKindOps (pairKind t) ∧ ScanState s (pairKind t) a off wire rows ∧
    (pairKind t).regs.get .rax = rowKind (recordAt rows j) ∧
    (pairKind t).mem = putField t.mem (pairPtr s n) 16 (rowKind (recordAt rows j)) ∧
    FieldFrame s off wire t.mem (pairKind t).mem := by
  have read := run_load a t .rax .rcx 0 3 r.regs.live (r.rowRead g j inside cursor 0 (by decide))
  have store := run_store_field a _ .rax 16 4 read.live (o.field room dst (j := 16) (by decide))
  have value : (loadWord t .rax .rcx 0 3).regs.get .rax = rowKind (recordAt rows j) := by
    change t.mem.readSize .q (t.regs.get .rcx + 0#64) = _
    rw [cursor, BitVec.add_zero]; exact (r.table.row j inside).kind
  have mem : (pairKind t).mem = putField t.mem (pairPtr s n) 16 (rowKind (recordAt rows j)) := by
    change putField t.mem (t.regs.get .r10) 16 ((loadWord t .rax .rcx 0 3).regs.get .rax) = _
    rw [value, dst]
  have frame : FieldFrame s off wire t.mem (pairKind t).mem := by
    rw [mem]; exact field_frame h o _ room (j := 16) (by decide) _
  exact ⟨read.append store, frame.scan r ⟨r.regs.live, r.regs.forward, r.regs.stack,
    r.regs.input, r.regs.scratch, r.regs.output⟩ rfl rfl, value, mem, frame⟩

theorem ScanState.pair_value (r : ScanState s t a off wire rows)
    (g : TableRights s a) (pc : t.rip = base + 483#64)
    (target : canonical (base + 542#64) = true) (inside : j < rows.size)
    (cursor : t.regs.get .rcx = rowPtr s j) (value : t.regs.get .rax = rowKind (recordAt rows j)) :
    Run a t pairValueOps (pairValue t) ∧ ScanState s (pairValue t) a off wire rows ∧
    (pairValue t).regs.get .r8 = BitVec.ofNat 64 (recordAt rows j).offset ∧
    (pairValue t).regs.get .r9 = BitVec.ofNat 64 (recordAt rows j).length ∧
    (pairValue t).rip = if (recordAt rows j).kind = .bytes then base + 542#64 else base + 497#64 := by
  have lo := run_load a t .r8 .rcx 8 4 r.regs.live (r.rowRead g j inside cursor 8 (by decide))
  have hi := run_load a _ .r9 .rcx 16 4 lo.live (r.rowRead g j inside cursor 16 (by decide))
  have cmp := run_cmp_imm a _ .rax 1 4 hi.live
  have jmp := run_jcc a _ .e 45 2 cmp.live (by
    simp only [compared, loadWord, pc, BitVec.add_assoc]; exact target)
  refine ⟨((lo.append hi).append cmp).append jmp, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_, ?_, ?_⟩
  · change t.mem.readSize .q (t.regs.get .rcx + 8#64) = _
    rw [cursor, (r.table.row j inside).offset]
  · change t.mem.readSize .q (t.regs.get .rcx + 16#64) = _
    rw [cursor, (r.table.row j inside).length]
  · simp (config := {decide := true}) only [pairValue, jumped, compared, loadWord, Regs.get_set_ne, pc,
      value, rowKind, BitVec.add_assoc]
    cases (recordAt rows j).kind <;> rfl

end Discv5.ENRDecode.X86_64
