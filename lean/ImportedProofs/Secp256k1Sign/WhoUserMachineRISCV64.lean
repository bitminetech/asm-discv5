import ImportedProofs.Secp256k1Sign.WhoUserBackingRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/- The same GPR encoding as the supplier's Models.RISCV64SailRegisters. -/
private abbrev Gpr := {r : Register // RegisterType r = Addr}

/-- x0 has no backing storage. Its index uses a dummy key and is handled before
any register-map access. -/
private def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

private def gprIndex : Register → Reg
  | .x1 => 1
  | .x2 => 2
  | .x3 => 3
  | .x4 => 4
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27
  | .x28 => 28
  | .x29 => 29
  | .x30 => 30
  | .x31 => 31
  | _ => 0

private theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  interval_cases n <;> rfl

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  interval_cases n <;> decide


private theorem read_eq (m : RegisterMachine) (r : Reg) :
    readGpr m r = if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property) := by
  revert r
  apply forall_reg
  intro i hi
  interval_cases i <;> rfl

private theorem write_eq (m : RegisterMachine) (r : Reg) (v : Addr) :
    writeGpr m r v = if r = 0 then m else
      {m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v)} := by
  revert r
  apply forall_reg
  intro i hi
  interval_cases i <;> rfl

private def fill (s : CPU) (m : RegisterMachine) (n : Nat) : RegisterMachine :=
  (List.range n).foldl (fun t i => writeGpr t (BitVec.ofNat 5 i) (s.reg (BitVec.ofNat 5 i))) m

private theorem filled (s : CPU) (m : RegisterMachine) (n : Nat) :
    SystemRegistersAgree m (fill s m n) ∧ (fill s m n).regs.get? .PC = m.regs.get? .PC ∧
    ∀ r : Reg, r.toNat < n → readGpr (fill s m n) r = some (s.reg r) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, rfl, fun _ h => by omega⟩
  | succ n ih =>
    let d := BitVec.ofNat 5 n
    have eq : fill s m (n+1) = writeGpr (fill s m n) d (s.reg d) := by
      simp [fill, List.range_succ, d]
    rw [eq]
    refine ⟨ih.1.trans (.writeGpr _ _ _),?_,?_⟩
    · rw [write_eq]
      split
      · exact ih.2.1
      · simpa [Std.ExtDHashMap.get?_insert, gpr_ne_pc] using ih.2.1
    intro r h
    by_cases hz : r = 0#5
    · simp [read_eq,hz,CPU.reg]
    by_cases hr : r = d
    · subst r
      simp [read_eq,write_eq,hz]
    have hit : r.toNat < n := by
      have ne : r.toNat ≠ n := by
        rintro rfl
        exact hr (by simp [d])
      omega
    have before := ih.2.2 r hit
    by_cases hd : d = 0#5
    · simpa [write_eq, hd] using before
    have ne : (gpr d).val ≠ (gpr r).val := fun h => hr (gpr_injective h).symm
    simpa [write_eq,read_eq,hz,hd,Std.ExtDHashMap.get?_insert,ne] using before

private def ram (s : CPU) (n : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
  (List.range n).foldl (fun t i => t.insert i (s.mem.read8 (BitVec.ofNat 64 i))) ∅

private theorem mapped (s : CPU) (n i : Nat) (hi : i < n) :
    (ram s n)[i]? = some (s.mem.read8 (BitVec.ofNat 64 i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have eq : ram s (n+1) = (ram s n).insert n (s.mem.read8 (BitVec.ofNat 64 n)) := by
      simp [ram,List.range_succ]
    rw [eq]
    by_cases e : n = i
    · subst i
      simp
    · simp [Std.ExtHashMap.getElem?_insert,e,ih (by omega)]

def machine (s : CPU) (n : Nat) : RegisterMachine :=
  { fill s (setPC initial s.pc) 32 with mem := ram s n }

theorem machine_board (s : CPU) (n : Nat) : Board (machine s n) :=
  initial_board.transfer (n := machine s n) (fun r hr =>
    ((SystemRegistersAgree.setPC initial s.pc).trans (filled s (setPC initial s.pc) 32).1) r hr)

theorem machine_agrees (s : CPU) (n : Nat) : RegistersAgree (machine s n) s := by
  have ready := filled s (setPC initial s.pc) 32
  refine ⟨ready.2.1.trans ?_, ?_⟩
  · simp [setPC]
  · intro r
    simpa only [machine, read_eq] using ready.2.2 r r.isLt

theorem machine_byte (s : CPU) (n : Nat) (a : Addr) (h : a.toNat < n) :
    (machine s n).mem[a.toNat]? = some (s.mem.read8 a) := by
  simpa using mapped s n a.toNat h

end Discv5.RISCV64.UserRAM
