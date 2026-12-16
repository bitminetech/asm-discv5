import Proofs.Discv5NodesRecordX86_64LookupCalls

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def countTrace (l : Layout) (base : Address) : List Access :=
  [⟨sitePC base 87,5,some (l.found.base,8),some (l.found.base,8)⟩]

def counted (l : Layout) (base n : Address) (s : Cpu) :=
  { putWord s (sitePC base 88) l.found.base (n+1#64) with flags := Flags.inc .q n s.flags }

set_option linter.unusedSimpArgs false in
theorem count_run {initial s : Cpu} {l : Layout} {n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 87 s) (lookup : s.regs.r12 = l.lookup)
    (data : s.mem.readSize .q l.found.base = n)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (l.found.base + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (countTrace l initial.rip) (counted l initial.rip n s) ∧
    Cursor initial 88 (counted l initial.rip n s) := by
  have ea : (relative .r12 40).addr s (s.rip + 5#64) = l.found.base := by
    simp [Ea.addr,Ea.offset,relative,Regs.get,lookup]
    rfl
  have effect : step (instructionAt 87) s = counted l initial.rip n s := by
    change step ⟨.un .inc .q (.mem (relative .r12 40)),5⟩ s = _
    have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    have next := site_add initial.rip 87 88 5#64 rfl
    have loc : s.regs.r12 + 40#64 = l.found.base := by rw [lookup]; rfl
    simp [step,Cpu.stopped,cursor.live,Op.lockIllegal,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.setFlags,Cpu.setRip,
      Value.trunc,Size.mask,full,Ea.addr,Ea.offset,relative,Regs.get,loc,data,counted,putWord,Flags.addResult]
    rw [cursor.pc,next]
  have obs : observe s (instructionAt 87) =
      ⟨sitePC initial.rip 87,5,some (l.found.base,8),some (l.found.base,8)⟩ := by
    let addr := (relative .r12 40).addr s (s.rip+5#64)
    change (⟨s.rip,5,some (addr,8),some (addr,8)⟩ : Access) = _
    unfold addr
    rw [ea,cursor.pc]
  refine ⟨cursor.instruction entry effect obs,rfl,cursor.live,?_⟩
  change memoryImage initial.rip (s.mem.writeSize .q l.found.base (n+1#64)) = Image.x86_64
  rw [← cursor.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  apply writeN_outside
  intro z hz eq
  exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

end Discv5.NodesRecord.X86_64
