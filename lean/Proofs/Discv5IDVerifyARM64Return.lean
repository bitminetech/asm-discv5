import Proofs.Discv5IDVerifyARM64Input

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

theorem status_decoded (layout : LinkLayout) :
    decodeAt (image layout) 0x94 = some statusBranch ∧
    decodeAt (image layout) 0x98 = some (.moveWide .W64 .MOVZ .x0 2 0) := by
  cases layout <;> decide +kernel

def translateStatus (s : State) : State :=
  if s.readReg64 .x0 = 0 then s.setPC (s.pc + 8)
  else (s.writeReg64 .x0 2).setPC (s.pc + 8)

structure Translated (s t : State) : Prop where
  pc : t.pc = s.pc + 8
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  running : t.status = s.status
  result : t.readReg64 .x0 = if s.readReg64 .x0 = 0 then 0 else 2

theorem translate_effect (s : State) : Translated s (translateStatus s) := by
  by_cases success : s.readReg64 .x0 = 0
  · simp only [translateStatus, if_pos success]
    exact ⟨rfl, rfl, rfl, rfl, (if_pos success).symm ▸ success⟩
  · simp only [translateStatus, if_neg success]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg success]
    rfl

theorem status_platform (s : State) : Crypto.P256.ModPow.ARM64.SystemFrame s (translateStatus s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro reg keep
    have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
    subst reg
    unfold translateStatus
    split <;> rfl
  all_goals unfold translateStatus; split <;> rfl

theorem status_bound {base : BitVec 64} {layout : LinkLayout} {s : State}
    {scope : Crypto.Baseline.BorrowScope}
    (pc : s.pc = base + 0x94#64) (loaded : (image layout base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (atBranch : ∀ j < 4, scope.protected (base + 0x94#64 + BitVec.ofNat 64 j))
    (atMove : ∀ j < 4, scope.protected (base + 0x98#64 + BitVec.ofNat 64 j)) :
    BoundedTrace (program base layout) s (translateStatus s) 2 scope := by
  have branch := single_bound (status_decoded layout).1 (by decide +kernel) pc loaded live
    (fun j hj => pc ▸ atBranch j hj) (.localStep (by decide +kernel)) rfl
  rw [status_branch_effect] at branch
  by_cases ok : s.readReg64 .x0 = 0
  · have one : BoundedTrace (program base layout) s (translateStatus s) 1 scope := by
      simpa only [translateStatus, if_pos ok] using branch
    exact one.weaken (by decide)
  · have midPC : s.advancePC.pc = base + 0x98#64 := by
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have move := single_bound (status_decoded layout).2 (by decide +kernel) midPC loaded live
      (fun j hj => midPC ▸ atMove j hj) (.localStep (by decide +kernel)) rfl
    change BoundedTrace (program base layout) s.advancePC (runDecoded statusCode s.advancePC) 1 scope at move
    rw [status_effect] at move
    have next : (s.advancePC.writeReg64 .x0 2).advancePC = translateStatus s := by
      rw [translateStatus, if_neg ok]
      simp [Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]
    rw [next] at move
    exact (if_neg ok ▸ branch).append move

def statusEvents (s : State) : List InstructionObservation :=
  instructionObservation statusBranch s ::
    if s.readReg64 .x0 = 0 then [] else [instructionObservation (.moveWide .W64 .MOVZ .x0 2 0) s.advancePC]

theorem status_physical {base : BitVec 64} {layout : LinkLayout} {s : State}
    (pc : s.pc = base + 0x94#64) (loaded : (image layout base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    FetchedTrace (program base layout) s (statusEvents s) (translateStatus s) := by
  have branch := single_trace (status_decoded layout).1 (by decide +kernel) pc loaded live
    (.localStep (by decide +kernel))
  rw [status_branch_effect] at branch
  by_cases ok : s.readReg64 .x0 = 0
  · simpa only [statusEvents, translateStatus, if_pos ok] using branch
  · have midPC : s.advancePC.pc = base + 0x98#64 := by
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have move := single_trace (status_decoded layout).2 (by decide +kernel) midPC loaded live
      (.localStep (by decide +kernel))
    change FetchedTrace (program base layout) s.advancePC [_] (runDecoded statusCode s.advancePC) at move
    rw [status_effect] at move
    have next : (s.advancePC.writeReg64 .x0 2).advancePC = translateStatus s := by
      rw [translateStatus, if_neg ok]
      simp [Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]
    rw [next] at move
    simpa only [statusEvents, if_neg ok, List.singleton_append] using (if_neg ok ▸ branch).append move

theorem translate_reference (input : Input) (s : State)
    (value : s.readReg64 .x0 = BitVec.ofNat 64 (Secp256k1Verify.Result.status (reference input))) :
    (translateStatus s).readReg64 .x0 = BitVec.ofNat 64 (status (reference input)) := by
  rw [(translate_effect s).result, value]
  cases reference input <;> rfl

theorem verify_serial {s : State}
    (input : Input) (entry : Secp256k1Verify.ARM64.Entry s) (curve : Secp256k1Verify.ARM64.CurveConstants s)
    (key : octets s.mem (s.readReg64 .x0) 33 = input.publicKey.toList)
    (hash : memoryBytes32 s.mem (s.readReg64 .x1) = input.digest.map UInt8.toBitVec)
    (signature : octets s.mem (s.readReg64 .x2) 64 = input.signature.data.toList) :
    ∃ (events : List InstructionObservation) (out : State),
      Crypto.ARM64.Linked.LinkedExecution (Secp256k1Verify.ARM64.images s.pc) s events out ∧
      Secp256k1Verify.ARM64.Returned s out (reference input) ∧
      events.length ≤ Secp256k1Verify.ARM64.instructionBound := by
  obtain ⟨events, out, run, bound, result⟩ := entry.serial curve
  rw [linked_verify_input input s key hash signature] at result
  exact ⟨events, out, run, result, bound⟩

end Discv5.IDVerify.ARM64
