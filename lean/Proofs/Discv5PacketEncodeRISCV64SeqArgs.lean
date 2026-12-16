import Proofs.Discv5PacketEncodeRISCV64Jump
import Proofs.Discv5PacketEncodeRISCV64Sequence

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Discv5.Bucket.RISCV64 (view)

def sequenceRead (s : Machine) (base v : Address) := advanceData s (base+296#64) .x11 v
def sequenceArgs (s : Machine) (base v : Address) :=
  advanceData (sequenceRead s base v) (base+298#64) .x12 8#64

theorem sequence_path {head v : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 96))
    (header : s.regs.get? .x9 = some head)
    (grant : WordRead p (put s .nextPC (fallPC linked base 96)) (head+88#64))
    (value : mappedBytes (view p s) (head+88#64) 8 = v) :
    let t := sequenceArgs s base v
    BodyReplay linked base stop s [(s,siteAt linked 96),(sequenceRead s base v,siteAt linked 97)] t ∧
    t.regs.get? .PC = some (sitePC linked base 98) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
    t.regs.get? .x11 = some v ∧ t.regs.get? .x12 = some 8#64 ∧ Filling s t := by
  let a := sequenceRead s base v
  have fa : Filling s a := .src .start _ _
  have first : BodyReplay linked base stop s [(s,siteAt linked 96)] a := by
    have run := load_dword (region _ .start) 96 pc (.Regidx 9) (.Regidx 11) 88 head rfl header grant
    have val : mappedBytes (view p s) (head+(88 : BitVec 12).signExtend 64) 8 = v := value
    dsimp only at run
    rw [val,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have last := add_register_immediate (region _ fa) 97 (read_put _ _ _) (.Regidx 0) (.Regidx 12) 8 0 rfl rfl
  rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at last
  refine ⟨first.append last,read_put _ _ _,?_,?_,?_,.count fa _ _⟩
  all_goals simp [sequenceArgs,sequenceRead,advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
