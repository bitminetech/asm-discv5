import ImportedProofs.Secp256k1Sign.RecordOffset
import ImportedProofs.Secp256k1Sign.RecordSavedUpdateRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath
  applyPeer_effects applyHistory applyHistory_system applyHistory_frame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u v : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

variable {sk : Vector UInt8 32} {r : CPU} {z : RegisterMachine}

open Discv5.IDSign.RISCV64 (hashImage Nested)

open Discv5.Hash.RISCV64 (wrapperStack wrapperFrame)
variable {n w : RegisterMachine} {xs : List RLPHeader.RISCV64.Access} {ys : List Copy.RISCV64.Access}

theorem skip_stack (s t : CPU) (top : t.reg 2 + 112 = workPtr s)
    (q : Discv5.Baseline.Address) (hit : savedAt s q) :
    ¬scratch t q := by
  obtain ⟨i,hi,rfl⟩ := hit
  have sp : t.reg 2 = frameSP s := by unfold workPtr at top;bv_omega
  simp only [scratch,wrapperStack,wrapperFrame,sp]
  rintro (h | h) <;> obtain ⟨j,hj,eq⟩ := contains_offset h <;> bv_omega

theorem Enclosed.saved_hash {final out events} (h : Enclosed layout p l state (workPtr initial) x sk initial entered plan tick s m n u t xs v w r ys)
    (prior : Saved initial s)
    (hashed : HashRun layout p l state (workPtr initial) x r z plan (hashTick l tick xs ys) final out events) :
    Saved initial out := by
  have kept := prior.local_write h.registers h.local_write
  apply kept.keep hashed.registers
  intro q hit
  have off := saved_off _ _ hit
  have stack := skip_stack _ _ hashed.top _ hit
  have away := skip_digest off
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mem,_⟩ := h.body.digest h.after.caller h.small
  have result := hashed.outside q ⟨stack,by rw [hashed.dst];exact away⟩
  rw [mem] at result
  exact result

end Discv5.RecordBuild.RISCV64
