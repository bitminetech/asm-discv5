import ImportedProofs.Discv5NodesSend.RISCV64After

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

variable {k : Nat} {a : Id}

theorem Written.next (w : Written p base l r code initial k a s)
    (platform : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s (nextTrace base) (nextLoop base (atField l a.length) (index r k) s) ∧
    Here p base l r code initial (k+1) a 26 (nextLoop base (atField l a.length) (index r k) s) := by
  have run := next_loop platform w.pc w.ptr w.lo
  let u := (nextLoop base (atField l a.length) (index r k) s)
  have same (v : Register) (pc : v ≠ .PC) (np : v ≠ .nextPC) (idx : v ≠ .x9) (ptr : v ≠ .x21) :
      u.regs.get? v = s.regs.get? v := by
    unfold u nextLoop branchState
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ np,advance_other _ _ _ _ _ pc idx np,
      advance_other _ _ _ _ _ pc ptr np]
  have idx : u.regs.get? .x9 = some (index r (k+1)) := by
    unfold u nextLoop branchState advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put,← next_index]; rfl
  have ptr : u.regs.get? .x21 = some (atField l a.length) := by
    unfold u nextLoop branchState advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have fx : fixedRegs u = fixedRegs s := Prod.ext
    (same .x3 (by decide) (by decide) (by decide) (by decide))
    (same .x4 (by decide) (by decide) (by decide) (by decide))
  have saved : Carried u := w.carried.updated ⟨_,idx⟩ ⟨_,ptr⟩
    (fun v hv => same v hv.1 hv.2.2.1)
  exact ⟨run.1,⟨(same .x26 (by decide) (by decide) (by decide) (by decide)).trans w.work,idx,
    (same .x18 (by decide) (by decide) (by decide) (by decide)).trans w.hi,ptr,
    fx.trans w.fixed,w.frame,w.stored,saved⟩,read_put _ _ _,
    (same .x2 (by decide) (by decide) (by decide) (by decide)).trans w.sp⟩

end Discv5.NodesSend.RISCV64
