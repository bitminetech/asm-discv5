import ImportedProofs.Secp256k1Sign.RecordFootprintRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire


open Discv5.Baseline (Address)

theorem Front.retained {sk} {scope : BorrowScope} {schedule : MemorySchedule scope.protected} {e r out child c}
    (h : Front layout p l initial entered x sk schedule plan tick e r out child c) :
    RecordBuild.Stable (workPtr initial) 2224 0 initial.mem c.cpu.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,first,enclosed,_,ready,hashed,_⟩ := h.ran
  have b := h.signer.boundary
  have atSign := hashed.ready ready b.os b.room b.apart
  rw [h.signer.issued.call]
  exact (first.run.storage b.room).trans (enclosed.sign_storage hashed b.room atSign.caller)

theorem Execution.frame {sk} {scope : BorrowScope} {schedule : MemorySchedule scope.protected} {v out trace fields more}
    (h : Execution layout p l initial entered x sk schedule plan tick v out trace fields more)
    (room : SignSpace (statePtr initial) (workPtr initial) 2224)
    (q : Address) (held : scope.protected q) (away : ¬footprint (statePtr initial) (workPtr initial) q) :
    (exitState v).mem.cells q = initial.mem.cells q := by
  have stack : ¬storage (workPtr initial) 2224 0 q := fun hit => away (.inl hit)
  have off := fun hit => away (record_footprint room q hit)
  rw [(exit_effect v).memory]
  cases h with
  | decline _ first _ => exact (first.run.storage room).outside q stack
  | signed front sign done =>
    have issued := front.signer.issued
    have pos : SignPosition (statePtr initial) (workPtr initial) _ :=
      ⟨issued.key,issued.hash,issued.dst,by rw [← issued.stack];bv_omega⟩
    have kept := sign.run.2.2.1 q held (fun hit => stack (pos.writes room _ q hit))
    have ram := (status_branch sign.resume.back).2.1
    rw [done.writes.outside q off,afterSign,ram,kept]
    exact front.retained.outside q stack

end Discv5.RecordBuild.RISCV64
