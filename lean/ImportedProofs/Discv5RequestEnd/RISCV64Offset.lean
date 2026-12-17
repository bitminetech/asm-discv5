import ImportedProofs.Discv5RequestEnd.RISCV64Test
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def offsetState (base : Address) (k : Fin 4) (s : Machine) :=
  scaled base k (indexState base (BitVec.ofNat 8 k.val) s)

def offsetTrace (base q : Address) :=
  indexTrace base q ++ [mark base 48,mark base 49]

private theorem widen : ∀ k : Fin 4, (BitVec.ofNat 8 k.val).zeroExtend 64 = BitVec.ofNat 64 k.val := by
  decide +kernel

theorem read_offset (o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 47) s)
    (byte : (ramView p s).read8 (i.request+127) = BitVec.ofNat 8 k.val)
    (guard : Guard p base initial s)
    (grant : ByteRead p (put s .nextPC (fallPC base 47)) (i.request+127)) :
    let t := offsetState base k s
    BodyReplay base (link initial) s (offsetTrace base i.request) t ∧
      Pinned p base l code initial (sitePC base 50) t ∧
      t.regs.get? .x5 = some (slotOffset k) ∧ (ramView p t) = (ramView p s) := by
  let u := indexState base (BitVec.ofNat 8 k.val) s
  let t := offsetState base k s
  have word : mappedBytes (view p s) (i.request+127#64) 1 = BitVec.ofNat 8 k.val := byte
  have head := index_run (guard _ (.refl s) rfl) h.pc (h.target.trans (congrArg some o.req)) grant word
  have kept : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have wide : u.regs.get? .x5 = some (BitVec.ofNat 64 k.val) := by
    rw [← widen]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have tail := (scale_run (s := u) (j := k)
    (fun w hw eq => guard w (kept.trans hw) eq) (read_put _ _ _) wide).1
  have step : Travel s t :=
    ((Travel.advance _ _ _ _ (by decide)).trans (Travel.advance _ _ _ _ (by decide))).trans (Travel.advance _ _ _ _ (by decide))
  exact ⟨head.append tail,step.pins h (read_put _ _ _),
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),step.data p⟩

end Discv5.RequestEnd.RISCV64
