import ImportedProofs.Secp256k1Sign.RecordConfidentialRISCV64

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


open Discv5.Reseed.RISCV64 (NativeEffects)
variable {sk : Vector UInt8 32} {scope : BorrowScope} {schedule : MemorySchedule scope.protected}

theorem Prefix.native {z trace fields}
    (h : Prefix layout p l x sk initial entered plan tick m s z trace fields) :
    NativeEffects entered z := by
  have first := h.effects
  cases h.run with
  | build _ _ _ _ _ _ effects _ path check step _ _ _ _ =>
    exact first.trans (effects.trans (path.bound.2.2.trans
      (check.1.nativeEffects.trans step.nativeEffects)))

theorem Front.native {e r child c}
    (h : Front layout p l initial entered x sk schedule plan tick e r s child c) :
    NativeEffects entered child := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,first,built,go,_,hashed,call⟩ := h.ran
  have digest := _root_.RISCV64.discv5_hash.equal.effects.2 _ _ _ _ _ _ _ _ hashed.run
  exact first.native.trans (built.setup.effects.trans (built.header.effects.trans
    (built.copy.effects.trans (built.body.effects.trans (go.effects.trans
      (digest.trans call.effects))))))

theorem Produced.native {mem sig v f xs ys events}
    (h : Produced layout p l state work x sk mem sig initial entered plan tick s m v f xs ys events) :
    NativeEffects m (resumeAt plan (payloadTick l tick xs ys) events f) := by
  cases h with
  | run setup header toSig encoded toBody copy _ _ _ _ _ _ =>
    exact setup.effects.trans (header.effects.trans (toSig.effects.trans
      (encoded.called.effects.trans (toBody.effects.trans copy.effects))))

theorem Publication.native {sig events}
    (h : Publication layout p l state work x sig plan tick s m t u events) : NativeEffects m u := by
  cases h with
  | reject _ guard => exact guard.nativeEffects
  | release _ guard setup _ _ _ _ _ copy zero _ _ _ _ =>
    exact guard.nativeEffects.trans (setup.effects.trans (copy.trans zero.nativeEffects))

theorem RecordTail.native {mem events}
    (h : RecordTail layout p l state work x sk mem initial entered plan tick s m t u events) :
    NativeEffects m u := by
  cases h with
  | failed => exact .refl _
  | built _ run pub => exact run.native.trans pub.native

theorem Execution.platform {v out trace fields more}
    (h : Execution layout p l initial entered x sk schedule plan tick v out trace fields more) :
    VirtualState layout out (exitState v) ∧ WrapperReturnABI initial (exitState v) ∧
    SystemRegistersAgree entered out ∧ RAMFrame p.ordinary entered out ∧ NativeEffects entered out := by
  obtain ⟨_,_,ret⟩ := h.exit_path
  refine ⟨ret.ready.view,ret.abi,ret.ready.sys,ret.ready.ram,?_⟩
  cases h with
  | decline _ first exit => exact first.native.trans exit.effects
  | signed front sign done =>
    obtain ⟨_,ran,exit⟩ := done.ran
    exact front.native.trans (sign.effects.trans (ran.native.trans exit.effects))

end Discv5.RecordBuild.RISCV64
