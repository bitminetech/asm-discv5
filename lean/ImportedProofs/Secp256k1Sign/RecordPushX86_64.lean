import ImportedProofs.Secp256k1Sign.RecordArgsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView read64_write64)
open Discv5.RLPBytes.X86_64 (continuation)
open Discv5.Baseline (Address)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

structure ReturnSpace (state work sp : Address) : Prop where
  offState : ∀ i < 2096, ∀ j < 8, state + BitVec.ofNat 64 i ≠ sp - 8#64 + BitVec.ofNat 64 j
  offWork : ∀ i < 2112, ∀ j < 8, work + BitVec.ofNat 64 i ≠ sp - 8#64 + BitVec.ofNat 64 j

variable {part : Part} {s t : Cpu} {state work : Address} {x : Input} {i : Nat} {e : EntrySet.Entry}
  {sk : Vector UInt8 32}

theorem push_preserves {m : Mem} {sp value p : Val}
    (away : ∀ j < 8, p ≠ sp - 8#64 + BitVec.ofNat 64 j) :
    (m.writeSize .q (sp - 8#64) value).read p = m.read p := by
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact away

theorem FieldArgs.position (l : LinkLayout) (base : Val) (prep : FieldArgs part s t)
    (table : StateInput (byteView s.mem) state x sk) (it : Iteration x i e)
    (slot : s.regs.r13 = location state i)
    (cursor : s.regs.rax = work + BitVec.ofNat 64 (part.prefix x i e).length)
    (prior : Buffer (byteView s.mem) work (part.prefix x i e))
    (room : ReturnSpace state work s.regs.rsp) :
    let u := enter part.edge l base t
    FieldPosition state work x sk i e part u ∧
      continuation u = base + BitVec.ofNat 64 (site part.edge + 5) ∧
      u.regs.rsp = s.regs.rsp - 8#64 ∧ u.regs.rbx = s.regs.rbx ∧
      u.regs.r12 = s.regs.r12 ∧ u.regs.r13 = s.regs.r13 := by
  let u := enter part.edge l base t
  have memory (p : Val) (apart : ∀ j < 8, p ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      u.mem.read p = s.mem.read p := by
    change (t.mem.writeSize .q (t.regs.rsp - 8#64) _).read p = _
    rw [prep.memory,prep.stack,push_preserves apart]
  have keep : StateKept (byteView s.mem) (byteView u.mem) state := by
    intro j hj
    simp only [byteView,Arm64.Memory.ofFn,memory _ (room.offState j hj)]
  have bound := it.part part
  refine ⟨⟨table.keep keep,it,prep.source.trans (congrArg part.dataAddress slot),?_,
    prep.pointer.trans cursor,prior.keep ?_⟩,?_,?_,prep.state,prep.index,prep.slot⟩
  · change t.regs.rdx.toNat = (u.mem.read _).toNat
    rw [prep.size,slot,BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
    unfold Part.sizeAddress location
    rw [BitVec.add_assoc,← BitVec.ofNat_add,memory _ (room.offState _ (by omega))]
  · intro j hj
    change (byteView u.mem).read8 _ = _
    simp only [byteView,Arm64.Memory.ofFn,Arm64.Memory.read8,memory _ (room.offWork j (by omega))]
  · change (t.mem.writeSize .q (t.regs.rsp - 8#64) _).readSize .q (t.regs.rsp - 8#64) = _
    rw [read64_write64]
  · exact congrArg (fun v : Val => v - 8#64) prep.stack

end Discv5.RecordBuild.X86_64
