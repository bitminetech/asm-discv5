import Proofs.Discv5ENRTextEthLib
import Proofs.Discv5ENRTextDecodeX86_64Ingress
import Proofs.Discv5ENRTextDecodeX86_64Stack
import Proofs.Discv5CopyX86_64

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem readN_frame {a b : Mem} (dest : Address) (n : Nat)
    (same : ∀ i < n, b.read (dest + BitVec.ofNat 64 i) = a.read (dest + BitVec.ofNat 64 i)) :
    b.readN dest n = a.readN dest n := by
  induction n generalizing dest with
  | zero => rfl
  | succ n ih =>
    unfold Mem.readN
    rw [show b.read dest = a.read dest by simpa using same 0 (by omega)]
    congr 1
    apply congrArg (fun x : Address => x <<< 8)
    apply ih
    intro i hi
    rw [BitVec.add_assoc]
    change b.read (dest + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) =
      a.read (dest + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact same (1+i) (by omega)

theorem count_preserved {s t : Cpu} (entry : Entry s) (textEq : text t = text s)
    (frame : ∀ addr, ¬(stackExtent s).Contains addr → t.mem.read addr = s.mem.read addr) :
    count t = count s := by
  change t.mem.readN (text t + 16#64) 8 = s.mem.readN (text s + 16#64) 8
  rw [textEq]
  apply readN_frame
  intro i hi
  apply frame
  have lengthBound := entry.layout
  have contained : (textRegion s).Contains (text s + BitVec.ofNat 64 (16+i)) :=
    offset_in entry.inputExtent (by change _ < (textSize s).toNat; omega)
  rw [offset_add]
  exact entry.stackTextSeparate _ contained

def shortTrace (s : Cpu) : List Access :=
  spillTrace s ++ ingress s.rip (text s) ++ restores s

set_option maxHeartbeats 1000000 in
theorem retires_short {s : Cpu} (entry : Entry s) (short : (count s).toNat < 4) :
    ∃ t, Retires s.rip s (shortTrace s) t ∧ t.rip = continuation s ∧
      t.regs.rax = (result s).status ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      (∀ addr, ¬(stackExtent s).Contains addr → t.mem.read addr = s.mem.read addr) := by
  obtain ⟨u,ru,cu,ureg,saved,ret,frame⟩ := prologue entry
  have sameInput : u.regs.rdi = s.regs.rdi := by rw [ureg]; rfl
  have sameCount := count_preserved entry sameInput frame
  obtain ⟨v,rv,cv,vreg,vmem⟩ := read_count entry cu
  rw [sameCount,if_pos short] at cv
  rw [sameInput] at rv
  have stackPointer : v.regs.rsp = s.regs.rsp - 56#64 := by
    rw [vreg,ureg]
    rfl
  obtain ⟨t,rt,rip,mem,registers⟩ := epilogue entry cv stackPointer (vmem.symm ▸ saved) (vmem.symm ▸ ret)
  have invalid : result s = .invalidText := by
    have lengthEq := Discv5.Copy.X86_64.readBytes_length s.mem (textStart s) (count s).toNat
    change (inputBytes s).length = _ at lengthEq
    have absent : payload (inputBytes s) = none := by
      rcases hx : inputBytes s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w,tail⟩⟩⟩⟩ <;> try rfl
      simp [hx] at lengthEq
      omega
    unfold result
    rw [EthLibBridge.strict_reference_agrees]
    simp [EthLibBridge.replayReference, absent]
  have rax : v.regs.rax = 5#64 := congrArg Regs.rax vreg
  refine ⟨t,ru.trans (rv.trans rt),rip,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [invalid]
    exact (congrArg Regs.rax registers).trans rax
  · exact congrArg Regs.rsp registers
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [mem,vmem]
    exact frame

end Discv5.ENRTextDecode.X86_64
