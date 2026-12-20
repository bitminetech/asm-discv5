import ImportedProofs.Secp256k1Sign.RecordConfidentialARM64

import ImportedProofs.Secp256k1Sign.PreservedARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.HMACSHA256.ARM64 (FinishPlatform)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.IDSign.ARM64 (system_platform copy_kept)
open Discv5.IDVerify.ARM64 (wrapper_platform)

variable {s t u : State} {l : LinkLayout} {base state work : Address} {x : Input} {sk : Vector UInt8 32}

theorem uint_platform (h : RLPUInt.ARM64.Preserves s t) : FinishPlatform s t := by
  have vectors := congrArg State.vregs h.ambient
  have fp := congrArg State.fpsr h.ambient
  have tls := congrArg State.tpidrEl0 h.ambient
  refine ⟨h.registers 18 (by decide),?_,fp,tls⟩
  intro r _ _
  change t.vregs = s.vregs at vectors
  simp only [State.readVReg128,vectors]

theorem header_platform (h : RLPHeader.ARM64.Preserves s t) : FinishPlatform s t := by
  have vectors := congrArg State.vregs h.ambient
  have fp := congrArg State.fpsr h.ambient
  have tls := congrArg State.tpidrEl0 h.ambient
  refine ⟨h.registers 18 (by decide),?_,fp,tls⟩
  intro r _ _
  change t.vregs = s.vregs at vectors
  simp only [State.readVReg128,vectors]

theorem bytes_platform (h : RLPBytes.ARM64.Preserves s t) : FinishPlatform s t := by
  have vectors := congrArg State.vregs h.ambient
  have fp := congrArg State.fpsr h.ambient
  have tls := congrArg State.tpidrEl0 h.ambient
  refine ⟨h.registers 18 (by decide),?_,fp,tls⟩
  intro r _ _
  change t.vregs = s.vregs at vectors
  simp only [State.readVReg128,vectors]

theorem Transfer.platform {bs events} (h : Transfer s t bs events) : FinishPlatform s t := by
  have vectors := congrArg State.vregs h.frame
  have fp := congrArg State.fpsr h.frame
  have tls := congrArg State.tpidrEl0 h.frame
  refine ⟨copy_kept h.frame 18 (by decide),?_,fp,tls⟩
  intro r _ _
  change t.vregs = s.vregs at vectors
  simp only [State.readVReg128,vectors]

theorem child_platform (l : LinkLayout) (base : Address) (e : Edge) (s : State) :
    FinishPlatform s (child l base e s) := ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩

theorem branch_platform (l : LinkLayout) (e : Edge) (ops : List Instr) (s : State)
    (safe : ops.all (Crypto.AES128CTR.ARM64.preservesRegisters
      Crypto.P256.ModPow.ARM64.keepPlatformRegister) = true) :
    FinishPlatform s (runDecoded (ops ++ [branch l e]) s) := by
  rw [Crypto.Poly1305.ARM64.run_append]
  have link : ∀ v : State, FinishPlatform v (runDecoded [branch l e] v) :=
    fun _ => ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
  exact (link _).trans (system_platform (wrapper_platform s ops safe))

theorem FieldRun.platform {i e part events} (h : FieldRun l base state work x sk i e part s u t events) :
    FinishPlatform s t := by
  have setup : FinishPlatform s u := by
    rw [← h.code]
    exact branch_platform _ _ _ _ (by cases part <;> decide +kernel)
  exact (bytes_platform h.done.restored.2.2.2).trans setup

theorem Rounds.platform {j history} (h : Rounds l base state work x sk s j history t) :
    FinishPlatform s t := by
  induction h with
  | zero => exact ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
  | succ _ _ one ih =>
    cases one with
    | @pair _ _ _ d _ _ first second =>
      have step : FinishPlatform d (forward d) :=
        system_platform (wrapper_platform d (advance ++ [Instr.bCond .NE (-32)]) (by decide +kernel))
      exact step.trans (second.platform.trans (first.platform.trans ih))

theorem PayloadRun.platform {trace history} (h : PayloadRun l x sk s t trace history) :
    FinishPlatform s t := by
  cases h with
  | @build v _ _ w _ _ run path _ _ _ _ =>
    have enter : FinishPlatform s (sequenceCall l s) :=
      (child_platform l s.pc .sequence _).trans (system_platform (wrapper_platform s prepare (by decide +kernel)))
    have loop : FinishPlatform v (beginLoop v) :=
      system_platform (wrapper_platform v (table ++ [Instr.cbz .W64 false .x21 40]) (by decide +kernel))
    exact (system_platform (wrapper_platform w payloadGuard (by decide +kernel))).trans
      (path.platform.trans (loop.trans ((uint_platform run.restored.2.2.2).trans enter)))

end Discv5.RecordBuild.ARM64
