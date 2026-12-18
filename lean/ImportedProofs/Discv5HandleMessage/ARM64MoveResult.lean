import ImportedProofs.Discv5HandleMessage.ARM64Moves

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open OnPong.ARM64 (CopyArgs CopyMapping Returned)
open RequestDispatch (Copied)
variable {u t : State} {dst src : Word} {n : Nat} {code : Address → Prop}
  {base : Address} {k : Site}

theorem move_back (ret : Returned (moveCall base k s) t) :
    t.pc = sitePC base k ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 30 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  refine ⟨ret.pc,ret.sp,ret.running,?_⟩
  intro r lo hi
  have ne : r ≠ 30#5 := by intro eq; subst r; contradiction
  rw [ret.saved r lo (by omega)]
  simp [moveCall,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,ne]

theorem move_progress (args : CopyArgs dst src n u) (ranges : Ranges l dst src n)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (live : u.status = .Running) (aligned : u.sp.toNat % 16 = 0)
    (mapping : CopyMapping u code) :
    Copy.ARM64.Entry u ∧
    ∃ t xs, Copy.ARM64.Completed u t xs ∧ xs.length ≤ 7 * n + 4 ∧
      Returned u t ∧ Copied l code dst src n u.mem t.mem ∧
      (∀ e ∈ xs, Copy.ARM64.Granted u e) := by
  have entry := copy_entry args ranges free live aligned mapping
  obtain ⟨t,xs,run,bound⟩ := copy_progress args entry
  have safe := links.copy.memorySafety u t xs entry run
  have ret := OnPong.ARM64.copy_return entry run
  have bytes := copy_effect (l := l) (code := code) args ranges entry run
  exact ⟨entry,t,xs,run,bound,ret,bytes,safe.1⟩

end Discv5.HandleMessage.ARM64
