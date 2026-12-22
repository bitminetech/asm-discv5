import ImportedProofs.Secp256k1Sign.StepRouteFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def argCode (r : Route) : List Instr := if r = .query then queryCode else []

def handlerPC (r : Route) := match r.callee with
  | some edge => site edge
  | none => 560

theorem arg_fragment (l : LinkLayout) {s : State} {base : Word} (r : Route)
    (pc : s.pc = base + BitVec.ofNat 64 (routePC r)) :
    Fragment l base s (argCode r) := by
  by_cases q : r = .query
  · subst r
    exact .atIndex l 158 _ rfl (by decide +kernel) pc
  · rw [argCode,if_neg q];exact .empty

theorem arg_effect (s : State) (base : Word) (r : Route)
    (pc : s.pc = base + BitVec.ofNat 64 (routePC r)) :
    let t := runDecoded (argCode r) s
    t.pc = base + BitVec.ofNat 64 (handlerPC r) ∧
    t.readReg64 .x1 = (if r = .query then s.readReg64 (.gpr 27)+16 else s.readReg64 .x1) ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.mem = s.mem ∧ ∀ i : BitVec 5, 19 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases q : r = .query
  · subst r
    rw [argCode,if_pos rfl,queryCode,Discv5.IDVerify.ARM64.address_effect]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,fun i hi => ?_⟩
    · change s.pc + 4 = base + 636
      rw [pc,BitVec.add_assoc]
      rfl
    · have ne : i ≠ 1#5 := by bv_omega
      simp [State.advancePC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,ne]
  · rw [argCode,if_neg q]
    have dest : routePC r = handlerPC r := by cases r <;> first | rfl | contradiction
    rw [dest] at pc
    exact ⟨pc,(if_neg q).symm,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

end Discv5.Step.ARM64
