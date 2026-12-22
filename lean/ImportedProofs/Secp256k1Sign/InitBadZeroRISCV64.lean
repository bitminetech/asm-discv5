import ImportedProofs.Secp256k1Sign.InitBadBoundaryRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.StoreBE.RISCV64 (link virtualMemory)
open Discv5.Baseline (Region)

def atZero := invoke plan.link args .stage (startCPU cpu)

variable {m : RegisterMachine}

theorem zero_output (v : VirtualState flat m atZero) :
    Zero.RISCV64.output m = ⟨917680,2096⟩ := by
  have dst : (m.regs.get? .x10).getD 0 = 917680 := (incoming_dst v).trans launch.stage.dst
  have len : (m.regs.get? .x11).getD 0 = 2096 := (incoming_src v).trans launch.stage.len
  change (⟨(m.regs.get? .x10).getD 0,((m.regs.get? .x11).getD 0).toNat⟩ : Region) = _
  rw [dst,len]
  rfl

theorem zero_code (v : VirtualState flat m atZero) :
    Zero.RISCV64.CodeLoaded plan.zero m 2091968 := by
  intro i hi
  change i < 14 at hi
  let q := 2091968#64 + BitVec.ofNat 64 i
  have read := incoming_memory v q (visible (b := 2091968) (n := 14) (by decide) i hi)
  exact read.trans ((launch.outside q (outside_save (b := 2091968) (n := 14)
    (by decide) (by decide) i hi)).trans (zero_bytes i hi))

theorem zero_access (v : VirtualState flat m atZero) (b : Board m) (r : Resident m) :
    Zero.RISCV64.InitAccess plan.zero plan.ordinary (args.target plan.link .stage) m := by
  have out := zero_output v
  have back : StoreBE.RISCV64.link m = 2097206 := (launch.stage.sitePC.native_stack v).2
  change Zero.RISCV64.InitAccess plan.zero ordinary 2091968 m
  refine ⟨zero_boundary b r out,zero_code v,?_,?_,?_,by decide,?_,?_,?_⟩
  · unfold Region.Valid; decide
  · rw [out]; unfold Region.Valid; decide
  · rw [out]
    intro a h k
    change 2091968 ≤ a.toNat ∧ a.toNat < 2091984 at h
    change 917680 ≤ a.toNat ∧ a.toNat < 919776 at k
    omega
  · rw [back]; decide
  · rw [back]
    change 1048576 ≤ 2097206 ∧ 2097206 < 4194304
    decide
  · rw [back]; unfold Region.Contains; decide

def zero_loan (v : VirtualState flat m atZero) (b : Board m) (r : Resident m) :
    ZeroLoan plan .stage (startCPU cpu) := ⟨m,v,zero_access v b r⟩

def stage_loan : ZeroLoan plan .stage (startCPU cpu) :=
  zero_loan (virtualState atZero) (machine_board _ _) (resident _)

end Discv5.Init.RISCV64.Example
