import ImportedProofs.Secp256k1PointMul.X86_64.ChildGeometry

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)

def selectionPrefix : List Instr := selectionCode.take 6
def selectionLatch : List Instr := selectionCode.drop 6

def selectAddress (s : Cpu) : Val := s.regs.get .rsp + s.regs.get .rcx * 8#64

def selectedWord (s : Cpu) : Val :=
  let a := s.mem.readSize .q (selectAddress s)
  let b := s.mem.readSize .q (selectAddress s + 96#64)
  a ^^^ ((b ^^^ a) &&& s.regs.get .rax)

structure SelectionWrite (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 22#64
  memory : t.mem = s.mem.writeSize .q (selectAddress s) (selectedWord s)
  live : t.ms = none
  retained : ∀ r, r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r

private theorem selection_write (s : Cpu) (live : s.ms = none) :
    SelectionWrite s (execute selectionPrefix s) := by
  have full (w : Val) : w &&& 0xffffffffffffffff#64 = w := BitVec.and_allOnes
  simp only [selectionPrefix, selectionCode, List.take_succ_cons, List.take_zero,
    execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rdx _ live rfl, step_mov_reg_mem .q .rsi _ (by exact live) rfl,
    step_xor_reg_reg .q .rsi .rdx (by exact live), step_and_reg_reg .q .rsi .rax (by exact live),
    step_xor_reg_reg .q .rdx .rsi (by exact live), step_mov_mem_reg .q _ .rdx (by exact live) rfl]
  refine ⟨?_, ?_, live, ?_⟩
  · simp only [BitVec.add_assoc]
    rfl
  · simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, full,
      Ea.addr, Ea.offset, Scale.toVal, selectAddress, selectedWord, Regs.get_set_ne]
  · intro r dx si
    simp only [Regs.get_set_ne _ _ _ _ dx.symm, Regs.get_set_ne _ _ _ _ si.symm]

private def compared (s : Cpu) (i : Fin 12) : Cpu :=
  { s with
    regs := s.regs.set .rcx (BitVec.ofNat 64 (i.val + 1))
    flags := Flags.sub .d (BitVec.ofNat 64 (i.val + 1)) 12#64 (Flags.inc .d (BitVec.ofNat 64 i.val) s.flags)
    rip := s.rip + 5#64 }

private theorem index_widths (i : Fin 12) :
    Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val ∧
    Value.trunc .d (Flags.addResult .d (BitVec.ofNat 64 i.val) 1#64) =
      BitVec.ofNat 64 (i.val + 1) ∧
    Value.trunc .d (BitVec.ofNat 64 (i.val + 1)) = BitVec.ofNat 64 (i.val + 1) ∧
    Cc.b.eval (Flags.sub .d (BitVec.ofNat 64 (i.val + 1)) 12#64 default) =
      decide (i.val + 1 < 12) :=
  (by decide +kernel : ∀ i : Fin 12,
    Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val ∧
    Value.trunc .d (Flags.addResult .d (BitVec.ofNat 64 i.val) 1#64) =
      BitVec.ofNat 64 (i.val + 1) ∧
    Value.trunc .d (BitVec.ofNat 64 (i.val + 1)) = BitVec.ofNat 64 (i.val + 1) ∧
    Cc.b.eval (Flags.sub .d (BitVec.ofNat 64 (i.val + 1)) 12#64 default) =
      decide (i.val + 1 < 12)) i

private theorem do_compare (s : Cpu) (i : Fin 12) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    execute (selectionLatch.take 2) s = compared s i := by
  obtain ⟨width, plus, nextWidth, _⟩ := index_widths i
  simp only [selectionLatch, selectionCode, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, execute, List.foldl_cons, List.foldl_nil]
  rw [step_inc_reg _ _ live, step_cmp_reg_imm .d .rcx 12 (by exact live)]
  have twelve : Value.trunc .d 12#64 = 12#64 := rfl
  simp (config := {decide := true}) [compared, Cpu.getReg, Value.writeView, width, plus,
    nextWidth, counter, twelve, BitVec.add_assoc]

private theorem selection_jump {base : Val} {s : Cpu} (i : Fin 12) (live : s.ms = none)
    (pc : s.rip = base + 0x16e#64) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (target : canonical (base + 0x158#64) = true) :
    execute selectionLatch s = (compared s i).setRip (base + (if i.val + 1 < 12 then 0x158 else 0x175)) := by
  let before := compared s i
  have jump : before.rip + 2#64 + (-29#64) = base + 0x158#64 := by
    change s.rip + 5#64 + 2#64 + (-29#64) = _
    simp only [pc, BitVec.add_assoc]
    rfl
  have next : before.rip + 2#64 = base + 0x175#64 := by
    change s.rip + 5#64 + 2#64 = _
    simp only [pc, BitVec.add_assoc]
    rfl
  have choose : Cc.b.eval before.flags = decide (i.val + 1 < 12) := (index_widths i).2.2.2
  rw [show execute selectionLatch s =
      step ⟨.jcc .b (-29#64), 2⟩ (execute (selectionLatch.take 2) s) by rfl,
    do_compare _ i live index, step_jcc _ _ (show (compared s i).ms = none from live) (fun _ => by rw [jump]; exact target),
    show Cc.b.eval (compared s i).flags = _ from choose,
    show (compared s i).rip + 2#64 + (-29#64) = _ from jump,
    show (compared s i).rip + 2#64 = _ from next]
  by_cases more : i.val + 1 < 12 <;> simp [more, Cpu.setRip]

structure Selected (base : Val) (i : Fin 12) (s t : Cpu) (bit : Bool) : Prop where
  pc : t.rip = base + (if i.val + 1 < 12 then 0x158 else 0x175)
  index : t.regs.get .rcx = BitVec.ofNat 64 (i.val + 1)
  live : t.ms = none
  retained : ∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rcx → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem.writeSize .q (selectAddress s)
    (if bit then s.mem.readSize .q (selectAddress s + 96#64) else s.mem.readSize .q (selectAddress s))

theorem select_effect {base : Val} {s : Cpu} (i : Fin 12) (live : s.ms = none)
    (pc : s.rip = base + 0x158#64) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (target : canonical (base + 0x158#64) = true) (bit : Bool)
    (mask : s.regs.get .rax = if bit then -1#64 else 0#64) :
    Selected base i s (execute selectionCode s) bit := by
  let written := execute selectionPrefix s
  have effect := selection_write s live
  have atBranch : written.rip = base + 0x16e#64 := by
    rw [show written.rip = s.rip + 22#64 from effect.pc, pc, BitVec.add_assoc]
    rfl
  have ix : written.regs.get .rcx = BitVec.ofNat 64 i.val :=
    (effect.retained _ (by decide) (by decide)).trans index
  have jump := selection_jump i effect.live atBranch ix target
  rw [show selectionCode = selectionPrefix ++ selectionLatch by rfl, execute_append, jump]
  refine ⟨rfl, (by change (written.regs.set .rcx (BitVec.ofNat 64 (i.val + 1))).get .rcx = _; rw [Regs.get_set_same]), effect.live, ?_, ?_⟩
  · intro r a b c
    rw [show ((compared written i).setRip _).regs.get r = written.regs.get r from
      Regs.get_set_ne _ _ _ _ c.symm]
    exact effect.retained r a b
  · change written.mem = _
    rw [effect.memory]
    unfold selectedWord
    rw [mask]
    let a := s.mem.readSize .q (selectAddress s)
    let b := s.mem.readSize .q (selectAddress s + 96#64)
    change s.mem.writeSize .q (selectAddress s) (a ^^^ ((b ^^^ a) &&& (if bit then -1#64 else 0#64))) =
      s.mem.writeSize .q (selectAddress s) (if bit then b else a)
    have compatible : (if bit then -1#64 else 0#64) = -(if bit then (1 : BitVec 64) else 0) := by
      cases bit <;> rfl
    rw [compatible]
    exact congrArg (s.mem.writeSize .q (selectAddress s)) (selectLimb_eq bit a b)

end Discv5.Imported.Secp256k1PointMul.X86_64
