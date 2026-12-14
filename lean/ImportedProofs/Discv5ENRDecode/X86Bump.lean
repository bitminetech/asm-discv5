import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86NextOps

import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86TraceFlags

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

theorem ScanState.bump (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire) :
    Run a t [⟨.un .inc .q (.mem (baseAddress .rsp 16#64)), 5⟩] (bumpCount t) ∧
    ScanState s (bumpCount t) a off wire rows ∧
    (bumpCount t).mem = localWrite s t.mem 16 (localRead s t.mem 16 + 1) ∧
    localRead s (bumpCount t).mem 16 = localRead s t.mem 16 + 1 ∧
    Unchanged t.mem (bumpCount t).mem (outputBase s) 3208 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have run := run_bump a t r.regs.live (by rw [sp]; exact g.load 16 (by decide))
    (by rw [sp]; exact g.write 16 (by decide))
  have mem : (bumpCount t).mem = localWrite s t.mem 16 (localRead s t.mem 16 + 1) := by
    simp only [bumpCount, sp]; rfl
  have out : Unchanged t.mem (bumpCount t).mem (outputBase s) 3208 := by
    rw [mem]; exact local_output o h.outputValid (by decide)
  have frame := r.frame.local_write (u := bumpCount t) r.regs.live rfl (by decide : 16 + 8 ≤ 56) mem
  refine ⟨run, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    frame, ?_, r.root, ?_⟩, r.payload, ?_, ?_, ?_⟩, mem, ?_, out⟩
  · rw [mem]; exact r.table.local_write g (by decide) _
  · have count : localRead s (bumpCount t).mem 0 = localRead s t.mem 0 := by
      rw [mem, local_same (by decide) (by decide) (by decide)]
    simp only [localRead, BitVec.add_zero] at count
    exact count.trans r.count
  · rw [mem]; exact w.store r.bytes (by decide) _
  · rw [mem, local_same (by decide) (by decide) (by decide)]; exact r.signature
  · rw [outputRead, out.word (j := 72) (by decide)]; exact r.seq
  · rw [mem, local_self]

def afterCount (t : Cpu) := copyReg (moveAddress (bumpCount t) .rcx .r15 1 4) .rax .rcx
def valueIndex (t : Cpu) := stride (afterCount t) .rax

def bumpEvents (base sp : Val) :=
  blockEvents base .at886 {rsp := sp} ++ [(base + 898#64, Extra.offset.instr, [])]

theorem ScanState.bump_index (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 886#64) (image : loaded (chunks layout) base t)
    (i : Nat) (pos : t.regs.get .r15 = BitVec.ofNat 64 i) :
    ∃ seen, Limited 16 (family base layout) a t seen (valueIndex t) ∧
      seen = bumpEvents base (localBase s) ∧
      ScanState s (valueIndex t) a off wire rows ∧ (valueIndex t).rip = base + 902#64 ∧
      (valueIndex t).regs.get .rcx = BitVec.ofNat 64 (i+1) ∧
      (valueIndex t).regs.get .rax = BitVec.ofNat 64 (32 * (i+1)) ∧
      (valueIndex t).mem = localWrite s t.mem 16 (localRead s t.mem 16 + 1) ∧
      Unchanged t.mem (valueIndex t).mem (outputBase s) 3208 := by
  obtain ⟨inc, state, mem, _, out⟩ := r.bump h g w o
  have lea := run_lea a _ .rcx .r15 1 4 inc.live
  have mov := run_copyReg a _ .rax .rcx lea.live
  have run : Run a t Block.at886.ops (afterCount t) := inc.append (lea.append mov)
  have first := run.replay (b := .at886) pc image h.code
  have next : (afterCount t).rip = base + 898#64 := by
    simp only [afterCount, copyReg, moveAddress, bumpCount, pc, BitVec.add_assoc]; rfl
  have last := Special.keyPointer.replay next run.live
    (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code (by simp [Special.operation, Extra.data])
  rw [show step Special.keyPointer.operation.instr (afterCount t) = valueIndex t from
    stride_step _ .rax run.live] at last
  have index : t.regs.get .r15 + 1 = BitVec.ofNat 64 (i+1) := by rw [pos, BitVec.ofNat_add]; rfl
  have firstEq : parentTrace Block.at886.ops t = blockEvents base .at886 {rsp := localBase s} :=
    trace886 r.regs.live rfl pc r.regs.stack
  refine ⟨_, ⟨first.append last, by count_steps⟩, by rw [firstEq, next]; rfl, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, ?_, index, stride_value _ .rax _ index, mem, out⟩
  change (afterCount t).rip + 4#64 = _
  rw [next, BitVec.add_assoc]; rfl

end Discv5.ENRDecode.X86_64
