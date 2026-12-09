import Proofs.Discv5CandidateInsertX86_64MutableFinish

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

def committedMemory (initial : Cpu) (index : Nat) (m : Mem) : Mem :=
  let cleared := m.writeSize .q (slot initial index + 104#64) 0
  cleared.writeSize .q (countAddress initial) (clampedWord (cleared.readSize .q (countAddress initial)))

theorem installFinish {a : Authority} {initial s : Cpu} {index : Nat}
    (entry : Entry a initial) (placed : PlaceReturned initial s index) (bound : index < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      ABIFrame initial t ∧ MutableFrame initial t.mem ∧ ambient t = ambient initial ∧
      t.regs.rax = 1#64 ∧ t.mem = committedMemory initial index s.mem ∧ trace.length = 17 := by
  let cleared := writeWord s (slot initial index + 104#64) 0 (sitePC initial.rip 56)
  have clear := clearMetadata entry placed bound
  obtain ⟨counted, countReplay, countReady, countMem⟩ := prepareCount entry clear.2 placed.stackPtr placed.scratchReg placed.lookupReg
  have stored := storeCount entry countReady
  let written := writeWord counted (countAddress initial)
    (clampedWord (cleared.mem.readSize .q (countAddress initial))) (sitePC initial.rip 62)
  have p62 := stored.2.immAt (j := 63) entry .rax 1 5 rfl (by decide)
  have p63 := p62.2.jumpAt (j := 65) entry 2 rfl (by decide)
  have sp : (movePC written .rax (Value.trunc .d 1) (sitePC initial.rip 63)).regs.rsp =
      Discv5.Bucket.X86_64.spillAddress initial 7 := countReady.stackPtr
  obtain ⟨t, finishReplay, abi, frame, stable, result, memory⟩ := mutableFinish entry p63.2 sp
  refine ⟨t, _, (NativeTrace.ofReplay clear.1).append ((NativeTrace.ofReplay countReplay).append
    ((NativeTrace.ofReplay stored.1).append ((NativeTrace.ofReplay p62.1).append
      ((NativeTrace.ofReplay p63.1).append (NativeTrace.ofReplay finishReplay))))), abi, frame, stable, ?_, ?_, ?_⟩
  · rw [result]; rfl
  · rw [memory]
    change counted.mem.writeSize .q (countAddress initial) _ = _
    rw [countMem]
    rfl
  · simp [countTrace, finishTrace, popTrace]

end Discv5.CandidateInsert.X86_64
