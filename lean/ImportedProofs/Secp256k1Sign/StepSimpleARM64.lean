import ImportedProofs.Secp256k1Sign.StepSizeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def finishSimple (t : Tag) : List Instr :=
  [.b (BitVec.ofNat 64 (444 - fieldOffset t))]

theorem finish_simple (l : LinkLayout) (t : Tag) (simple : t = .lookup ∨ t = .opened) :
    ((instructions l).drop (fieldOffset t / 4)).take 1 = finishSimple t := by
  rcases simple with rfl | rfl <;> rfl

def simpleCode (t : Tag) (n : Nat) :=
  minimumCode t ++ if n < t.minimum then [] else finishSimple t

theorem simple_effect (s : State) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t))) :
    let u := runDecoded (simpleCode t (s.readReg64 .x10).toNat) s
    u.pc = base + (if (s.readReg64 .x10).toNat < t.minimum then 680 else 444) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  obtain ⟨ip,r,sp,status,m⟩ := minimum_effect s base t pc
  rw [simpleCode,run_append]
  split
  next bad =>
    rw [if_pos bad] at ip
    exact ⟨ip,r,sp,status,m⟩
  next enough =>
    rw [if_neg enough] at ip
    refine ⟨?_,r,sp,status,m⟩
    change (runDecoded (minimumCode t) s).pc + BitVec.ofNat 64 (444 - fieldOffset t) = _
    rw [ip,BitVec.add_assoc]
    rcases simple with rfl | rfl <;> rfl

end Discv5.Step.ARM64
