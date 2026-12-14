import ImportedProofs.Discv5ENRDecode.X86KeyKind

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

def previousGate (s : Cpu) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get .rdi) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := s.oracle.draw.2
    rip := if s.regs.get .rdi = 0 then s.rip + 61#64 else s.rip + 5#64}

def keyRead (t : Cpu) :=
  let a := loadWord t .rsi .rcx 8 4
  let b := addReg a .rsi .r13 3
  let c := loadWord b .rdx .rcx 16 4
  previousGate (loadWord c .rdi .rsp 8 5)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_previousGate (a : Authority) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 61#64) = true) :
    Run a s [⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩, ⟨.jcc .e 56, 2⟩] (previousGate s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 3#64 + 2#64 + 56) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [previousGate, Cpu.getReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc, Oracle.draw]

theorem ScanState.rowRead (r : ScanState s t a off wire rows) (g : TableRights s a)
    (i : Nat) (inside : i < rows.size) (cursor : t.regs.get .rcx = rowPtr s i)
    (j : Nat) (fit : j ≤ 24) :
    DataPermitted a ⟨false, t.regs.get .rcx + BitVec.ofNat 64 j, 8⟩ := by
  have bound := r.table.bound
  rw [cursor, rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.read _ (by omega)

theorem ScanState.read_key (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 325#64) (g : TableRights s a) (i : Nat) (inside : i < rows.size)
    (cursor : t.regs.get .rcx = rowPtr s i)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    LinkedReplay (family base layout) a t (parentTrace Block.at325.ops t) (keyRead t) ∧
    ScanState s (keyRead t) a off wire rows ∧
    (keyRead t).regs.get .rsi = dataBase s off + BitVec.ofNat 64 (recordAt rows i).offset ∧
    (keyRead t).regs.get .rdx = BitVec.ofNat 64 (recordAt rows i).length ∧
    (keyRead t).regs.get .rdi = localRead s t.mem 8 ∧
    (keyRead t).rip = if localRead s t.mem 8 = 0 then base + 402#64 else base + 346#64 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have lo := run_load a t .rsi .rcx 8 4 r.regs.live (r.rowRead g i inside cursor 8 (by decide))
  have add := run_add a _ .rsi .r13 3 lo.live
  have hi := run_load a _ .rdx .rcx 16 4 add.live (r.rowRead g i inside cursor 16 (by decide))
  have prev := run_load a _ .rdi .rsp 8 5 hi.live (by
    change DataPermitted a ⟨false, t.regs.get .rsp + 8, 8⟩
    rw [sp]; exact g.load 8 (by decide))
  have gate := run_previousGate a _ prev.live (by
    change canonical (t.rip + 4#64 + 3#64 + 4#64 + 5#64 + 61#64) = true
    simp only [pc, BitVec.add_assoc]; exact (code.code 402 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at325.ops (keyRead t) := (((lo.append add).append hi).append prev).append gate
  refine ⟨run.replay (b := .at325) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_, ?_, ?_, ?_⟩
  · change t.mem.readSize .q (t.regs.get .rcx + 8#64) + t.regs.get .r13 = _
    rw [cursor, (r.table.row i inside).offset, r.payload, BitVec.add_comm]
  · change t.mem.readSize .q (t.regs.get .rcx + 16#64) = _
    rw [cursor, (r.table.row i inside).length]
  · change t.mem.readSize .q (t.regs.get .rsp + 8#64) = _
    rw [sp]; rfl
  · simp (config := {decide := true}) only [keyRead, previousGate, loadWord, addReg, Regs.get_set_same,
      Regs.get_set_ne, sp, pc, localRead, BitVec.add_assoc]
    rfl

end Discv5.ENRDecode.X86_64
