import ImportedProofs.Discv5SendMessage.RISCV64Enqueue

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

def updated (p : Placement) (base : Address) (l : Layout) (i : Input) (j : Nat) (s : Machine) :=
  stampUpdate p base (l.slot j).base i.now
    (sequenceUpdate p base (l.slot j).base (i.sessions j).counter s)

theorem update_live (base : Address) (p : Placement) (live : Live s l)
    (slot : s.regs.get? .x19 = some (l.slot j).base) (i : Input) :
    let t := updated p base l i j s
    Live t l ∧ t.regs.get? .x19 = some (l.slot j).base := by
  unfold updated stampUpdate stampRaised sequenceUpdate sequenceRaised
  refine ⟨?_,?_⟩
  case refine_2 =>
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact slot
  constructor
  all_goals
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact live.work
  · exact live.peer
  · exact live.endpoint
  · exact live.state
  · exact live.head
  · exact live.sp

theorem setup_probe {base stop : Address}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (live : Live s l)
    (grant : HeaderAccess p base stop l.probeData.base s)
    (span : ∀ j < 3, Mapping p (scope l code).protected (l.probeData.base+BitVec.ofNat 64 (8*j)))
    (pc : s.regs.get? .PC = some (sitePC base 63)) :
    let t := probeHeader p base l.scratch.base s
    BodyReplay base stop s (probeHeaderTrace base l.scratch.base) t ∧
    t.regs.get? .PC = some (sitePC base 72) ∧ Live t l ∧
    t.regs.get? .x22 = some l.probeData.base ∧
    ScratchOnly l (ramView p s) (ramView p t) 13096 24 ∧ ProbeWords (ramView p t) l ∧
    Preserved l code (ramView p s) (ramView p t) := by
  have effect := probe_effect (s := s) base l.scratch.base
    (field_header (off := 13096) v (by decide) code) span
  obtain ⟨scratch,kept⟩ := header_write (off := 13096) v sep (by decide) (by decide) effect
  obtain ⟨path,_,dest⟩ := probe_header (work := l.scratch.base) grant pc live.work
  refine ⟨path,dest,?_,?_,scratch,⟨effect.data.size,effect.data.offset,effect.data.length⟩,kept⟩
  · unfold probeHeader
    constructor
    all_goals
      repeat first
        | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
        | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact live.work
    · exact live.peer
    · exact live.endpoint
    · exact live.state
    · exact live.head
    · exact live.sp
  · unfold probeHeader
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)

end Discv5.SendMessage.RISCV64
