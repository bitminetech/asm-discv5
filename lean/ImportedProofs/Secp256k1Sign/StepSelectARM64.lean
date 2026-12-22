import ImportedProofs.Secp256k1Sign.StepTagCodeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


def selector (kind : Word) (ts : List Tag) :=
  (testedTags kind ts).flatMap tagCode

theorem select_effect (s : State) (base : Word) {first : Option Tag} {ts : List Tag}
    (ordered : Ordered first ts) (pc : s.pc = base + BitVec.ofNat 64 (tagOffset first)) :
    let u := runDecoded (selector (s.readReg64 .x11) ts) s
    u.pc = base + BitVec.ofNat 64 (bodyOffset (picked (s.readReg64 .x11) ts)) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  induction ordered generalizing s with
  | nil => exact ⟨pc,rfl,rfl,rfl,rfl⟩
  | @cons t ts _ ih =>
    obtain ⟨ip,regs,sp,status,mem⟩ := test_effect s base t pc
    unfold selector
    rw [testedTags,picked]
    by_cases same : s.readReg64 .x11 = t.value
    · rw [if_pos same,if_pos same,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [if_pos same] at ip
      exact ⟨ip,regs,sp,status,mem⟩
    rw [if_neg same,if_neg same,List.flatMap_cons,run_append]
    rw [if_neg same] at ip
    obtain ⟨last,r,h,v,m⟩ := ih _ ip
    have tag : (runDecoded (tagCode t) s).readReg64 .x11 = s.readReg64 .x11 := by
      change (runDecoded (tagCode t) s).regs.read _ = s.regs.read _
      rw [regs]
    rw [tag] at last r h v m
    exact ⟨last,r.trans regs,h.trans sp,v.trans status,m.trans mem⟩

end Discv5.Step.ARM64
