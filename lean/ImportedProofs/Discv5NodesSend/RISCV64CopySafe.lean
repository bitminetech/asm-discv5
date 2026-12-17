import ImportedProofs.Discv5NodesSend.RISCV64RecSafe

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

open SendMessage (Covers)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {u w v : Machine} {k : Nat} {rec : Record} {d : Round}

def CopySafe (p : Placement) (l : Layout) (code : Address → Prop)
    (xs : List Copy.RISCV64.Access) : Prop :=
  (∀ ev ∈ xs, ∀ g ∈ ev.granules, ∀ j < g.2, code (g.1 + BitVec.ofNat 64 j) ∧
    p.executable (g.1 + BitVec.ofNat 64 j)) ∧
  (∀ q ∈ xs.filterMap Copy.RISCV64.Access.read, privateByte l q ∧ p.readable q) ∧
  (∀ q ∈ xs.filterMap Copy.RISCV64.Access.write, privateByte l q ∧ p.writable q)

theorem safe_copy (h : Entry base r c initial) (path : CopiedAt p base l r initial k rec d s u w)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    CopySafe p l code d.copy := by
  have atCopy : Borrowed p base l r initial k rec u := ⟨_,_,path.selected,path.recordRun⟩
  have mapping := h.env.copyMap _ _ _ atCopy fit item
  have args := path.copyArgs
  have o := h.env.origin
  have src := args.lease.source o.space.inner.valid
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have out := slice o.space room
  have safe := links.copy.memorySafety (ReqidOut.RISCV64.layout p) (childPC base .copy) (copyCall u base rec.size (rec.ptr l) (atField l (assembled r k).length)) w d.copy path.copyEntry path.copyRun
  refine ⟨?_,?_,?_⟩
  · intro ev hit g used j hj
    have ok := safe.1 ev hit g used
    exact ⟨mapping.text _ (ok.1 j hj),ok.2 j hj⟩
  · intro q hit
    obtain ⟨loc,perm⟩ := safe.2.1 q hit
    rw [args.input] at loc
    exact ⟨private_state (src.2 q loc),perm⟩
  · intro q hit
    obtain ⟨loc,perm⟩ := safe.2.2.1 q hit
    rw [args.output] at loc
    exact ⟨private_scratch (out.inside.2 q loc),perm⟩

end Discv5.NodesSend.RISCV64
