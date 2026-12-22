import ImportedProofs.Secp256k1Sign.DatagramEmptyDataRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

variable {m n o z v : RegisterMachine} {s t u : CPU} {xs ys : List Copy.RISCV64.Access}

open Discv5.Copy.RISCV64 (Call Entry)
open Discv5.RecordChange.RISCV64 (projection)

open private reg_eq from ImportedProofs.Secp256k1Sign.DatagramCopyRISCV64
open Discv5.Copy.RISCV64 (output count sourcePointer link codeRegion)
open Discv5.RISCV64.UserRAM (resident)

theorem known : ∀ i : Fin Copy.RISCV64.imageBytes.length,
    let q := 0x41120#64 + BitVec.ofNat 64 i.val
    (0x40000 ≤ q.toNat ∧ q.toNat < 0x50000) ∧ contents q = Copy.RISCV64.imageBytes[i.val] :=
  by decide +kernel

theorem copy_entry (h : Running runtime m s) (text : Text s)
    (pc : s.pc = 0x41120) (top : s.reg 2 = 0xe0000)
    (align : Sail.BitVec.access (s.reg 1) 0 = 0#1)
    (ret : 0x44c70 ≤ (s.reg 1).toNat ∧ (s.reg 1).toNat < 0x44d50)
    (dst : 0x60000 ≤ (s.reg 10).toNat ∧ (s.reg 10).toNat + (s.reg 12).toNat ≤ 0x70000)
    (src : 0x90000 ≤ (s.reg 11).toNat ∧ (s.reg 11).toNat + (s.reg 12).toNat ≤ 0x91000) :
    Entry placement 0x41120 m := by
  have regs := h.mapped.regs
  have a : m.regs.get? .x10 = some (s.reg 10) := reg_eq (regs.gprs 10)
  have b : m.regs.get? .x11 = some (s.reg 11) := reg_eq (regs.gprs 11)
  have c : m.regs.get? .x12 = some (s.reg 12) := reg_eq (regs.gprs 12)
  have d : m.regs.get? .x1 = some (s.reg 1) := reg_eq (regs.gprs 1)
  have read (q) (hq : (Copy.RISCV64.input m).Contains q) :
      0x90000 ≤ q.toNat ∧ q.toNat < 0x91000 := by
    simp only [Copy.RISCV64.input,Discv5.Baseline.Region.Contains,sourcePointer,count,b,c,
      Option.getD_some] at hq
    omega
  have write (q) (hq : (output m).Contains q) : 0x60000 ≤ q.toNat ∧ q.toNat < 0x70000 := by
    simp only [output,Discv5.Baseline.Region.Contains,Copy.RISCV64.pointer,count,a,c,
      Option.getD_some] at hq
    omega
  have sep : (Copy.RISCV64.input m).Disjoint (output m) := by
    intro q x y
    have := read q x
    have := write q y
    omega
  have ra : link m = s.reg 1 := by rw [link,d];rfl
  refine ⟨?_,regs.pc.trans (congrArg some pc),?_,?_,?_,?_,by unfold Discv5.Baseline.Region.Valid;decide,
    ?_,sep,?_,?_,by decide,⟨_,reg_eq (regs.gprs 2),by rw [top];decide⟩,by rw [ra];exact align,
    ?_,?_,?_⟩
  · intro i
    obtain ⟨x,byte⟩ := known i
    exact (h.mapped.ram _ (ordinary_text x)).trans ((text _ x).trans byte)
  · rw [Copy.RISCV64.pointer,a];rfl
  · rw [sourcePointer,b];rfl
  · rw [count,c];rfl
  · rw [ra];exact d
  · simp only [Copy.RISCV64.input,Discv5.Baseline.Region.Valid,sourcePointer,count,b,c,Option.getD_some]
    omega
  · simp only [output,Discv5.Baseline.Region.Valid,Copy.RISCV64.pointer,count,a,c,Option.getD_some]
    omega
  · intro q x y
    have := (copy_text q x).2
    have := write q y
    omega
  · rw [ra]
    change executable _
    unfold executable
    omega
  · rw [ra]
    change ¬ (0x41120 ≤ (s.reg 1).toNat ∧ (s.reg 1).toNat < 0x41120 + 20)
    omega
  · have board : Board entered := machine_board cpu total
    apply copy_boundary (board.transfer h.system) ((resident cpu).retain h.ram) _ _ sep
    · intro q hit
      exact lt_trans (read q hit).2 (by decide)
    · intro q hit
      have := write q hit
      exact ⟨lt_trans this.2 (by decide),fun bad => by have := bad.2;omega⟩

theorem ready (h : Running runtime m (toEndpoint .linuxNode cpu)) : Entry placement 0x41120 m := by
  obtain ⟨pc,ra,sp,_,_,dst,src,len,_⟩ := entry_shape .linuxNode cpu
  refine copy_entry h entered_text (pc.trans (by decide +kernel)) sp ?_ ?_ ?_ ?_
  · rw [ra];decide +kernel
  · rw [ra];decide +kernel
  · rw [dst,len];decide +kernel
  · rw [src,len];decide +kernel

end Discv5.OnDatagram.RISCV64.Example
