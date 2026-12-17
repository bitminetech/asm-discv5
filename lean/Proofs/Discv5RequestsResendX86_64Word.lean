import Proofs.Discv5RequestsResendX86_64Filter

namespace Discv5.RequestsResend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

def putWord (s : Cpu) (pc addr val : Address) : Cpu :=
  {s with rip := pc, mem := s.mem.writeSize .q addr val}

theorem Cursor.store {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (off addr val : Address) (len : Nat)
    (address : s.regs.get dst + off = addr)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst off)) (.imm val),len⟩ ∨
      ∃ src, instructionAt i = ⟨.mov .q (.mem (relative dst off)) (.reg src),len⟩ ∧ s.regs.get src = val)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.rip j) addr val
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (addr,8)⟩] t ∧
    Cursor initial j t := by
  have ea : (relative dst off).addr s (s.rip + BitVec.ofNat 64 len) = addr := by
    simpa [Ea.addr,Ea.offset,relative] using address
  have stepAt : step (instructionAt i) s = putWord s (sitePC initial.rip j) addr val := by
    rcases op with op | ⟨src,op,value⟩
    · rw [op,ENREndpoint.X86_64.step_storeImm _ _ _ _ start.live rfl,ea,start.pc,site_add _ i j _ edge]
      rfl
    · rw [op,step_mov_mem_reg .q _ src start.live rfl,ea,start.pc,site_add _ i j _ edge]
      simp [putWord,Cpu.getReg,value]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,none,some (addr,8)⟩ := by
    rcases op with op | ⟨src,op,_⟩ <;> rw [op] <;>
      change (⟨s.rip,len,none,some ((relative dst off).addr s (s.rip+BitVec.ofNat 64 len),8)⟩ : Access) = _ <;>
      rw [ea,start.pc]
  refine ⟨start.instruction entry stepAt obs,rfl,start.live,?_⟩
  change memoryImage initial.rip (s.mem.writeSize .q addr val) = Image.x86_64
  rw [← start.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  apply writeN_outside
  intro z hz eq
  exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

end Discv5.RequestsResend.X86_64
