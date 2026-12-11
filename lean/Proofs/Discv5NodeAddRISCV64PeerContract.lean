import Proofs.Discv5NodeAddRISCV64PeerRAM
import Requirements.Discv5NodeAddRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

def PeerStepsCommute : Prop :=
  ∀ (p : Placement) (s u v : Machine) (base : Address) enr (prefixTrace : List Access) (event : Access),
    Entry p s base enr → Replay base (continuation s) s prefixTrace u →
    u.regs.get? .PC ≠ some (continuation s) → NativeStep base u event v →
    ∀ address byte, PeerOutside p s base address →
      NativeStep base (patch u address byte) event (patch v address byte)

private theorem peer_suffix {p : Placement} {s u v : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {before after : List Access}
    (checked : PeerStepsCommute) (entry : Entry p s base enr)
    (head : Replay base (continuation s) s before u)
    (tail : Replay base (continuation s) u after v)
    {address : Address} {byte : BitVec 8} (outside : PeerOutside p s base address) :
    Replay base (continuation s) (patch u address byte) after (patch v address byte) := by
  induction tail generalizing before with
  | done => exact .done _
  | next running step rest ih =>
    have actual := checked p s _ _ base enr before _ entry head running step address byte outside
    exact .next running actual (ih (head.append (.next running step (.done _))))

theorem concurrency_of_commuting_steps (checked : PeerStepsCommute) : requirements.concurrency := by
  intro p s base t u enr pre post entry head tail address byte outside
  exact peer_suffix checked entry head tail outside

end Discv5.NodeAdd.RISCV64
