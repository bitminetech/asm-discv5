import Proofs.Discv5NodesPackX86_64Dispatch

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative writeWord)
open Discv5.Bucket.X86_64 (writeN_outside offset_in)

def readEvent (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  ⟨sitePC base i, (instructionAt i).len, some (addr, width), none⟩
def writeEvent (base : Address) (i : Site) (addr : Address) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, some (addr, 8)⟩

private theorem relative_offset (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).offset s pc = s.regs.get r + delta := by
  simp [Ea.offset, relative]

theorem relative_addr (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta :=
  relative_offset s r delta pc

theorem Cursor.loadAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := movePC s dst (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_mov_reg_mem .q dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr, start.pc, Size.bytes]

theorem Cursor.storeAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst delta)) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (frame : ImageLoaded initial.rip (s.mem.writeSize .q (s.regs.get dst + delta) (s.regs.get src))) :
    let t := writeWord s (s.regs.get dst + delta) (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i (s.regs.get dst + delta)] t ∧
      Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame⟩
  · rw [op, step_mov_mem_reg .q _ src start.live rfl, relative_addr, start.pc, site_add _ i j _ next]
    simp [writeWord, Cpu.getReg, Value.trunc, Size.mask, show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  · unfold writeEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr, start.pc, Size.bytes]

theorem Cursor.clearAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst delta)) (.imm 0), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (frame : ImageLoaded initial.rip (s.mem.writeSize .q (s.regs.get dst + delta) 0)) :
    let t := writeWord s (s.regs.get dst + delta) 0 (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i (s.regs.get dst + delta)] t ∧
      Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame⟩
  · rw [op]
    have lock : (Op.mov .q (.mem (relative dst delta)) (.imm 0)).lockIllegal = false := rfl
    simp only [step, Cpu.stopped, start.live, lock, Option.isSome_none, Bool.false_eq_true, if_false,
      Cpu.readOperand, Cpu.writeOperand, Value.trunc, Size.mask]
    rw [relative_addr, start.pc, site_add _ i j _ next]
    rfl
  · unfold writeEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr, start.pc, Size.bytes]


theorem local_image {initial : Cpu} {m : Mem} (entry : SaveEntry initial)
    (loaded : ImageLoaded initial.rip m) (value : Address) (k : Nat) (fit : k + 8 ≤ 72) :
    ImageLoaded initial.rip (m.writeSize .q ((stack initial).base + BitVec.ofNat 64 k) value) := by
  unfold ImageLoaded at loaded ⊢
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro j hj
  congr 1
  apply writeN_outside m _ _ value 8
  intro n hn eq
  apply entry.stackSeparate _ _ (offset_in entry.codeValid (List.mem_range.mp hj))
  change (stack initial).Contains (initial.rip + BitVec.ofNat 64 j)
  rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
  have low := entry.stackLower
  have bounded : (stack initial).Valid := by
    change (initial.regs.rsp - 72#64).toNat + 72 ≤ 2^64
    rw [BitVec.toNat_sub_of_le (show (72#64).toNat ≤ initial.regs.rsp.toNat from low)]
    change initial.regs.rsp.toNat - 72 + 72 ≤ 2^64
    have := initial.regs.rsp.isLt
    omega
  exact offset_in bounded (show k+n < 72 by omega)

end Discv5.NodesPack.X86_64
