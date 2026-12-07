import Proofs.Discv5ENRTextDecodeRISCV64ValidateLoopPlatform

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def padBranch (s : Machine) (fall dest : Address) (taken : Bool) : Machine :=
  put (if taken then put (put s .nextPC fall) .nextPC dest else put s .nextPC fall)
    .PC (if taken then dest else fall)

def padTailAddress (body : Address) (length : Nat) : Address := body + BitVec.ofNat 64 (length - 1)

structure PadAt (p : Placement) (s t : Machine) (base output : Address) (i : Fin 144) : Prop where
  frame : RamFrame p s t output
  pc : t.regs.get? .PC = some (sitePC base i)

theorem PadAt.jump {p : Placement} {s t : Machine} {base input output : Address}
    {i j : Fin 144} (start : PadAt p s t base output i) (platform : LinuxPlatform p s base input output)
    (imm : BitVec 21) (instruction : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (destination : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = BitVec.ofNat 64 (siteAt j).offset)
    (even : (siteAt j).offset % 2 = 0) :
    let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    let u := padBranch t fall (sitePC base j) true
    ObservedSteps base t [pcEvent base (siteAt i).offset] u ∧ PadAt p s u base output j := by
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have cursor : Cursor p base i t := ⟨platform.execution start.frame, start.pc⟩
  have target : sitePC base i + imm.signExtend 64 = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, destination]
  have aligned : Sail.BitVec.access (sitePC base j) 0 = 0#1 :=
    even_code_target platform.entryAlignment _ even
  have profile := (platform.profile _ (start.frame.writeRegister .nextPC fall rfl)).1
  have step := jump_at i imm cursor instruction (target.symm ▸ aligned) profile
  dsimp only at step
  rw [target] at step
  have plain : noDataAccess (siteAt i).scalar = true := by rw [instruction]; rfl
  exact ⟨one_plain i cursor.ordinary start.pc step plain,
    ⟨start.frame.branch fall (sitePC base j) True, read_put _ _ _⟩⟩

theorem PadAt.jumpBranch {p : Placement} {s t : Machine} {base input output : Address}
    {i yes no : Fin 144} (start : PadAt p s t base output i) (platform : LinuxPlatform p s base input output)
    (guard : Guard) (left right : GPR) (imm : BitVec 13) (a b : Address)
    (instruction : (siteAt i).scalar = .BTYPE (imm,right.index,left.index,guard.op))
    (lhs : left.get t = some a) (rhs : right.get t = some b)
    (destination : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = BitVec.ofNat 64 (siteAt yes).offset)
    (next : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt no).offset)
    (even : (siteAt yes).offset % 2 = 0) :
    let take := guard.test a b
    let u := padBranch t (sitePC base no) (sitePC base yes) take
    ObservedSteps base t [pcEvent base (siteAt i).offset] u ∧
      PadAt p s u base output (if take then yes else no) := by
  have cursor : Cursor p base i t := ⟨platform.execution start.frame, start.pc⟩
  have fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base no := by
    unfold sitePC
    rw [BitVec.add_assoc, next]
  have target : sitePC base i + imm.signExtend 64 = sitePC base yes := by
    unfold sitePC
    rw [BitVec.add_assoc, destination]
  have aligned : Sail.BitVec.access (sitePC base yes) 0 = 0#1 :=
    even_code_target platform.entryAlignment _ even
  have profile := (platform.profile _ (start.frame.writeRegister .nextPC (sitePC base no) rfl)).1
  have comp : (currentlyEnabled .Ext_Zca).run (put t .nextPC
      (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)) = .ok true (put t .nextPC
        (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)) := by
    rw [fall]
    exact profile
  have step := branch_at i guard left right imm a b cursor instruction lhs rhs (target.symm ▸ aligned) comp
  dsimp only at step
  rw [fall, target] at step
  have plain : noDataAccess (siteAt i).scalar = true := by rw [instruction]; rfl
  refine ⟨one_plain i cursor.ordinary start.pc step plain, ?_⟩
  refine ⟨?_,?_⟩
  · unfold padBranch
    split <;> rename_i h
    · simpa [h] using start.frame.branch (sitePC base no) (sitePC base yes) (guard.test a b = true)
    · simpa [h] using start.frame.branch (sitePC base no) (sitePC base yes) (guard.test a b = true)
  · change (padBranch t (sitePC base no) (sitePC base yes) (guard.test a b)).regs.get? .PC =
      some (sitePC base (if guard.test a b then yes else no))
    unfold padBranch
    split <;> simp only [*, read_put]

theorem PadAt.mask {p : Placement} {s t : Machine} {base input output : Address}
    {i j : Fin 144} (start : PadAt p s t base output i) (platform : LinuxPlatform p s base input output)
    (src dst : GPR) (imm : BitVec 12) (v : Address)
    (instruction : (siteAt i).scalar = .ITYPE (imm,src.index,dst.index,.ANDI))
    (value : src.get t = some v)
    (next : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) (writable : changedGPR dst = true) :
    let u := linear t dst (v &&& imm.signExtend 64) (sitePC base j)
    ObservedSteps base t [pcEvent base (siteAt i).offset] u ∧ PadAt p s u base output j := by
  have cursor : Cursor p base i t := ⟨platform.execution start.frame, start.pc⟩
  have fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, next]
  have step := andi_at i src dst imm v cursor instruction value
  dsimp only at step
  rw [fall] at step
  have plain : noDataAccess (siteAt i).scalar = true := by rw [instruction]; rfl
  exact ⟨one_plain i cursor.ordinary start.pc step plain,
    ⟨start.frame.writeLinear dst _ _ writable, read_put _ _ _⟩⟩

theorem padBranch_get (s : Machine) (fall dest : Address) (taken : Bool) (r : GPR) :
    r.get (padBranch s fall dest taken) = r.get s := by
  cases taken <;> simp [padBranch, GPR.get_pc, GPR.get_next]

theorem padBranch_mem (s : Machine) (fall dest : Address) (taken : Bool) :
    (padBranch s fall dest taken).mem = s.mem := by
  cases taken <;> rfl

theorem PadAt.immediate {p : Placement} {s t : Machine} {base input output : Address}
    {i j : Fin 144} (start : PadAt p s t base output i) (platform : LinuxPlatform p s base input output)
    (src dst : GPR) (imm : BitVec 12) (v : Address)
    (instruction : (siteAt i).scalar = .ITYPE (imm,src.index,dst.index,.ADDI))
    (value : src.get t = some v)
    (next : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) (writable : changedGPR dst = true) :
    let u := linear t dst (v + imm.signExtend 64) (sitePC base j)
    ObservedSteps base t [pcEvent base (siteAt i).offset] u ∧ PadAt p s u base output j := by
  have cursor : Cursor p base i t := ⟨platform.execution start.frame, start.pc⟩
  have fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, next]
  have step := addi_at i src dst imm v cursor instruction value
  dsimp only at step
  rw [fall] at step
  have plain : noDataAccess (siteAt i).scalar = true := by rw [instruction]; rfl
  exact ⟨one_plain i cursor.ordinary start.pc step plain,
    ⟨start.frame.writeLinear dst _ _ writable, read_put _ _ _⟩⟩

theorem PadAt.add {p : Placement} {s t : Machine} {base input output : Address}
    {i j : Fin 144} (start : PadAt p s t base output i) (platform : LinuxPlatform p s base input output)
    (lhs rhs dst : GPR) (a b : Address)
    (instruction : (siteAt i).scalar = .RTYPE (rhs.index,lhs.index,dst.index,.ADD))
    (left : lhs.get t = some a) (right : rhs.get t = some b)
    (next : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) (writable : changedGPR dst = true) :
    let u := linear t dst (a + b) (sitePC base j)
    ObservedSteps base t [pcEvent base (siteAt i).offset] u ∧ PadAt p s u base output j := by
  have cursor : Cursor p base i t := ⟨platform.execution start.frame, start.pc⟩
  have fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, next]
  have step := binary_at i .add lhs rhs dst a b cursor instruction left right
  dsimp only at step
  rw [fall] at step
  have plain : noDataAccess (siteAt i).scalar = true := by rw [instruction]; rfl
  exact ⟨one_plain i cursor.ordinary start.pc step plain,
    ⟨start.frame.writeLinear dst _ _ writable, read_put _ _ _⟩⟩

theorem PadAt.loadLast {p : Placement} {s t : Machine} {base input output addr : Address}
    (start : PadAt p s t base output 124) (platform : LinuxPlatform p s base input output)
    (pointer : GPR.x7.get t = some (addr + 1#64))
    (span : Span (inputRegion p s input) addr 1) :
    let value := (Discv5.Copy.RISCV64.codeView p t).byteAt addr
    let u := linear t .x7 (value.zeroExtend 64) (sitePC base 125)
    ObservedSteps base t [dataReadEvent base 368 addr 1] u ∧ PadAt p s u base output 125 := by
  let fall := sitePC base 125
  let value := (Discv5.Copy.RISCV64.codeView p t).byteAt addr
  have next : sitePC base 124 + BitVec.ofNat 64 (siteAt 124).encoding.width = fall := by
    unfold sitePC fall
    rw [BitVec.add_assoc]
    rfl
  have address : addr + 1#64 + (-1#12 : BitVec 12).signExtend 64 = addr := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  let staged := put t .nextPC fall
  have lease := platform.read staged (start.frame.writeRegister .nextPC fall rfl) addr 1
    (.inl rfl) (by omega) (.inl span)
  have read := loadByte_from_grant lease .x7 ((-1#12 : BitVec 12).signExtend 64)
    ((GPR.get_next t .x7 fall).trans pointer) address
  have same : (Discv5.Copy.RISCV64.codeView p staged).byteAt addr = value := rfl
  rw [same] at read
  have opcode : (siteAt 124).scalar = .LOAD (-1#12, GPR.x7.index, GPR.x7.index, true, 1) := rfl
  have cursor : Cursor p base 124 t := ⟨platform.execution start.frame, start.pc⟩
  have step := byte_load_at 124 .x7 .x7 (-1#12) value cursor opcode
    (by dsimp only; rw [next]; exact read)
  dsimp only at step
  rw [next] at step
  have observed := one_observed 124 cursor.ordinary start.pc step
  rw [scalar_read_event opcode pointer, address] at observed
  exact ⟨observed, ⟨start.frame.writeLinear .x7 _ _ rfl, read_put _ _ _⟩⟩

end Discv5.ENRTextDecode.RISCV64
