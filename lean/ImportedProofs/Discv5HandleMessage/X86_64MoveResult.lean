import ImportedProofs.Discv5HandleMessage.X86_64Moves

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open OnPong.X86_64 (CopyArgs CopyMapping Returned)
open RequestDispatch (Copied)
variable {u t : Cpu} {dst src : Word} {n : Nat} {code : Address → Prop}
  {g : Copy.X86_64.Grants} {base : Address} {k : Site}

theorem move_back (ret : Returned (moveCall base k s) t) :
    t.rip = sitePC base k ∧ t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧
      NodeAdd.X86_64.Nonvolatile s t := by
  have back : continuation (moveCall base k s) = sitePC base k :=
    Bucket.X86_64.read_write_word s.mem (s.regs.rsp-8#64) _
  have sp : (moveCall base k s).regs.rsp = s.regs.rsp-8#64 := rfl
  exact ⟨ret.pc.trans back,ret.sp.trans (by rw [sp,BitVec.sub_add_cancel]),ret.running,ret.saved⟩

theorem move_progress (args : CopyArgs dst src n u) (ranges : Ranges l dst src n)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (live : u.ms = none) (direction : u.flags.df = false)
    (aligned : u.regs.rsp.toNat % 16 = 8) (slot : (Copy.X86_64.stack u).Valid)
    (separate : ∀ q, (Copy.X86_64.stack u).Contains q → ¬l.scratch.Contains q)
    (mapping : CopyMapping g u code) :
    Copy.X86_64.Entry g u ∧
    ∃ t xs, Copy.X86_64.Completed u t xs ∧ xs.length ≤ 7 * n + 4 ∧
      Returned u t ∧ Copied l code dst src n (byteView u.mem) (byteView t.mem) ∧
      (∀ e ∈ xs, Copy.X86_64.Granted g u e) := by
  have entry := copy_entry args ranges free live direction aligned slot separate mapping
  obtain ⟨t,xs,run,bound⟩ := copy_progress args entry
  have safe := links.copy.memorySafety g u t xs entry run
  have ret := OnPong.X86_64.copy_return entry run
  have bytes := copy_effect (l := l) (code := code) args entry run
  exact ⟨entry,t,xs,run,bound,ret,bytes,safe.1⟩

end Discv5.HandleMessage.X86_64
