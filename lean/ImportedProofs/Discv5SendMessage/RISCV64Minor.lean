import ImportedProofs.Discv5SendMessage.RISCV64Transfer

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

structure FieldCall (p : Placement) (s t : Machine) (l : Layout) (kind : Child) (base : Address)
    (next : SiteIndex) (code : Address → Prop) : Prop where
  pc : t.regs.get? .PC = some (childPC base kind)
  link : t.regs.get? .x1 = some (sitePC base next)
  work : t.regs.get? .x26 = some l.scratch.base
  peer : t.regs.get? .x9 = some l.target.base
  endpoint : t.regs.get? .x18 = some l.endpoint.base
  state : t.regs.get? .x21 = some l.state
  head : t.regs.get? .x20 = some l.header.base
  sp : t.regs.get? .x2 = some l.childSP
  slot : t.regs.get? .x19 = s.regs.get? .x19
  probe : t.regs.get? .x22 = s.regs.get? .x22
  memory : Changes (SendMessage.scope l code).protected (ramView p s) (ramView p t) l.frame.stack.Contains

def FieldArgs (s : Machine) (dst src : Address) (len : Nat) :=
  s.regs.get? .x10 = some dst ∧ s.regs.get? .x11 = some src ∧
  s.regs.get? .x12 = some (BitVec.ofNat 64 len)

theorem stage_source {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSource s base l.header.base l.state
    BodyReplay base stop s (sourceTrace base) t ∧
    FieldCall p s t l .copy base 28 code ∧ FieldArgs t l.outgoingId.base l.sourceId.base 32 := by
  have path := send_source region pc live.head live.state aligned
  have dst : l.header.base+40#64 = l.outgoingId.base := by
    exact id_address l
  refine ⟨path.1,?_,?_⟩
  · unfold sendSource called
    constructor
    · exact read_put _ _ _
    · rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    case memory => exact .refl _ _ _
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact live.work
    · exact live.peer
    · exact live.endpoint
    · exact live.state
    · exact live.head
    · exact live.sp
  · unfold FieldArgs sendSource called
    refine ⟨?_,?_,?_⟩
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact (advance_value _ _ _ _ (by decide)).trans (congrArg some dst)
    · exact advance_value _ _ _ _ (by decide)
    · exact advance_value _ _ _ _ (by decide)

theorem stage_count {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 40))
    (aligned : Sail.BitVec.access (childPC base .storeBE) 0 = 0#1)
    (live : Live s l) {value : Address} (count : s.regs.get? .x5 = some value) (code : Address → Prop) :
    let t := sendCount s base l.header.base value
    BodyReplay base stop s (countTrace base) t ∧
    FieldCall p s t l .storeBE base 44 code ∧ FieldArgs t l.nonce.base value 4 := by
  have path := send_count region pc live.head count aligned
  have dst : l.header.base+16#64 = l.nonce.base := by
    exact nonce_address l
  refine ⟨path.1,?_,?_⟩
  · unfold sendCount called
    constructor
    · exact read_put _ _ _
    · rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    case memory => exact .refl _ _ _
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact live.work
    · exact live.peer
    · exact live.endpoint
    · exact live.state
    · exact live.head
    · exact live.sp
  · unfold FieldArgs sendCount called
    refine ⟨?_,?_,?_⟩
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact (advance_value _ _ _ _ (by decide)).trans (congrArg some dst)
    · exact advance_value _ _ _ _ (by decide)
    · exact advance_value _ _ _ _ (by decide)

end Discv5.SendMessage.RISCV64
