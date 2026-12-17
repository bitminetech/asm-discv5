import ImportedProofs.Discv5NodesPack.RISCV64Delegate
import ImportedProofs.Discv5NodesPack.RISCV64Keep

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}
variable {u : Machine}

theorem Sent.returned (o : Start p base l I R flag code initial) (w : Sent p base l code initial flag r i n s u)
    (eq : feed I R n = prepare i (packet r))
    (en : NodesSend.RISCV64.Entry (childPC base .send) (packet r) (c n) u) {ys} (body : NodesSend.RISCV64.Execution (childPC base .send) (c n) u ys t) :
    Inv p base l code initial flag (.repeat n r (after (prepare i (packet r)))) t := by
  have h := w.regs
  have abi := links.send.abi p (childPC base .send) l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body
  have out := (links.send.reference p (childPC base .send) l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body).1
  have race := links.send.concurrency p (childPC base .send) l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body
  have keep := NodesSend.RISCV64.retains_pack en.env body
  rw [eq] at out
  have inputs := w.mem.inputs.send o.space out keep
  have all : SameBytes (ramView p u) (ramView p t) (outer l) :=
    ⟨o.space.valid,fun q hit => race.text q (.inr hit)⟩
  have back : link u = sitePC base 45 := by
    unfold link
    rw [w.back]
    rfl
  exact ⟨abi.pc.trans (congrArg some back),
    ⟨(abi.saved 11 (by decide)).trans h.work,
    (abi.saved 5 (by decide)).trans h.idx,
    (abi.saved 2 (by decide)).trans h.limit,
    (abi.saved 3 (by decide)).trans h.mode,
    (abi.saved 4 (by decide)).trans h.total,
    (abi.saved 6 (by decide)).trans h.packets,
    abi.fixed.trans h.fixed,
    abi.sp.trans h.sp,
    ⟨by change ∃ v, savedGpr t 1 = some v; rw [abi.saved 1 (by decide)]; exact h.carried.x8,
    by change ∃ v, savedGpr t 9 = some v; rw [abi.saved 9 (by decide)]; exact h.carried.x24,
    by change ∃ v, savedGpr t 10 = some v; rw [abi.saved 10 (by decide)]; exact h.carried.x25,
    by change ∃ v, savedGpr t 12 = some v; rw [abi.saved 12 (by decide)]; exact h.carried.x27⟩⟩,
    inputs,fun q hit => (race.text q (.inl hit)).trans (w.mem.text q hit),
    w.mem.saved.trans all⟩

end Discv5.NodesPack.RISCV64
