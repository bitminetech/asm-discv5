import Proofs.Discv5OnAddNodeX86_64Store
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access observe continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def relative (src : GPR) (delta : Address) : Ea := {base := some src, disp := delta}

theorem Cursor.leaAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.lea .q dst (relative src delta), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src + delta) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have offset : (relative src delta).offset s (s.rip + BitVec.ofNat 64 len) = s.regs.get src + delta := by
    simp [Ea.offset, relative]
  have effect : step (instructionAt i) s = movePC s dst (s.regs.get src + delta) (sitePC initial.rip j) := by
    rw [op, step_lea .q dst _ start.live rfl, offset, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩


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

def childPC (base : Address) (child : Child) := base - childOffset child

theorem Cursor.call {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (child : Child) (d : Address)
    (op : instructionAt i = ⟨.call (.rel d),5⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!)
    (target : BitVec.ofNat 64 offsets[j.val]! + d = -childOffset child)
    (allowed : canonical (childPC initial.rip child) = true) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip i,5,none,some (s.regs.rsp-8#64,8)⟩]
      ((s.push .q (sitePC initial.rip j)).setRip (childPC initial.rip child)) := by
  have ret : s.rip + 5#64 = sitePC initial.rip j := by rw [start.pc,site_add _ i j _ edge]
  have dest : s.rip + 5#64 + d = childPC initial.rip child := by
    rw [ret,sitePC,BitVec.add_assoc,target,childPC,BitVec.sub_eq_add_neg]
  apply start.instruction entry
  · rw [op,call_effect _ _ start.live (by rw [dest]; exact allowed),dest,ret]
  · rw [op]
    exact congrArg (fun a => (⟨a,5,none,some (s.regs.rsp-8#64,8)⟩ : Access)) start.pc

end Discv5.OnAddNode.X86_64
