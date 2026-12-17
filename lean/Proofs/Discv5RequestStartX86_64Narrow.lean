import Proofs.Discv5RequestStartX86_64Tag

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

def written (s : Cpu) (size : Size) (addr value pc : Address) : Cpu :=
  {s with mem := s.mem.writeSize size addr value, rip := pc}

variable {initial s : Cpu} {i j : Site}

theorem Cursor.writeSmall (entry : SaveEntry initial) (cur : Cursor initial i s)
    (size : Size) (src : GPR) (off addr val : Address) (len : Nat)
    (address : s.regs.get .r14 + off = addr) (value : s.regs.get src = val)
    (op : instructionAt i = ⟨.mov size (.mem (relative .r14 off)) (.reg src),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (sep : ∀ z < size.bytes, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := written s size addr (Value.trunc size val) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (addr,size.bytes)⟩] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_, rfl, cur.live, ?_⟩
  · rw [op,step_mov_mem_reg size _ src cur.live rfl,relative_addr,address,cur.pc,site_add _ i j _ edge]
    simp [written,Cpu.getReg,value]
  · rw [op]
    change (⟨s.rip,len,none,some ((relative .r14 off).addr s (s.rip+BitVec.ofNat 64 len),size.bytes)⟩ : Access) = _
    rw [relative_addr,address,cur.pc]
  · change memoryImage initial.rip (s.mem.writeSize size addr (Value.trunc size val)) = Image.x86_64
    rw [← cur.image]
    unfold memoryImage
    apply List.map_congr_left
    intro k hk
    apply congrArg UInt8.ofBitVec
    apply writeN_outside
    intro z hz eq
    exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

theorem Cursor.markWaiting (entry : SaveEntry initial) (cur : Cursor initial 34 s) (slot : Address)
    (address : s.regs.r14 = slot)
    (sep : ∀ z < 1, ¬(callerCode initial).Contains (slot+124 + BitVec.ofNat 64 z)) :
    let t := written s .b (slot+124) 1 (sitePC initial.rip 35)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 34,5,none,some (slot+124,1)⟩] t ∧
      Cursor initial 35 t := by
  have op : instructionAt 34 = ⟨.mov .b (.mem (relative .r14 124)) (.imm 1),5⟩ := rfl
  have addr : s.regs.get .r14 = slot := address
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,?_⟩
  · rw [op]
    simp [step,Cpu.stopped,cur.live,Cpu.readOperand,Cpu.writeOperand,wellFormed2,Operand.isMem,
      Value.trunc,Size.mask,relative_addr,cur.pc,site_add _ 34 35 5#64 rfl,written,Cpu.writeMem,Cpu.setRip,
      addr,show (relative .r14 124#64).lock = false from rfl]
  · rw [op]
    change (⟨s.rip,5,none,some ((relative .r14 124).addr s (s.rip+5#64),1)⟩ : Access) = _
    rw [relative_addr,addr,cur.pc]
  · change memoryImage initial.rip (s.mem.writeSize .b (slot+124) 1) = Image.x86_64
    rw [← cur.image]
    unfold memoryImage
    apply List.map_congr_left
    intro k hk
    apply congrArg UInt8.ofBitVec
    apply writeN_outside
    intro z hz eq
    exact sep z hz (eq ▸ offset_in entry.codeValid (List.mem_range.mp hk))

def shifted (s : Cpu) (n : Nat) (pc : Address) : Cpu :=
  let value := s.regs.rax >>> n
  let flags := Flags.shiftFlags .shr .q s.regs.rax value n
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags
  {movePC s .rax value pc with flags := flags, oracle := {s.oracle with cursor := s.oracle.cursor+3}}

theorem Cursor.shr (entry : SaveEntry initial) (cur : Cursor initial i s) (count : BitVec 8)
    (op : instructionAt i = ⟨.shift .shr .q (.reg .rax) (.imm8 count),4⟩)
    (nonzero : Flags.shiftCount .q count ≠ 0)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 4#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := shifted s (Flags.shiftCount .q count) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_shift_reg_nonzero _ _ _ _ cur.live nonzero,cur.pc,site_add _ i j _ edge]
    dsimp only
    have view : s.getReg .q .rax = s.regs.get .rax := wide _
    have input : Value.trunc .q (s.regs.get .rax) = s.regs.get .rax := wide _
    rw [view,input]
    rfl
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc

end Discv5.RequestStart.X86_64
