import ImportedProofs.Discv5SendMessage.RISCV64Permit
import Proofs.Discv5SendMessageRISCV64FirstCalls
import Proofs.Discv5SendMessageRISCV64NonceCalls
import Proofs.Discv5SendMessageRISCV64LastCalls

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

open Discv5.Random.RISCV64

structure DrawCall (p : Placement) (s t : Machine) (l : Layout) (d : DrawSite) (base : Address)
    (next : SiteIndex) (code : Address → Prop) : Prop where
  pc : t.regs.get? .PC = some (childPC base .random)
  link : t.regs.get? .x1 = some (sitePC base next)
  arg : t.regs.get? .x10 = some l.state
  dest : t.regs.get? .x11 = some (d.region l).base
  len : t.regs.get? .x12 = some (BitVec.ofNat 64 d.size)
  work : t.regs.get? .x26 = some l.scratch.base
  peer : t.regs.get? .x9 = some l.target.base
  endpoint : t.regs.get? .x18 = some l.endpoint.base
  state : t.regs.get? .x21 = some l.state
  head : t.regs.get? .x20 = some l.header.base
  sp : t.regs.get? .x2 = some l.childSP
  slot : t.regs.get? .x19 = s.regs.get? .x19
  probe : t.regs.get? .x22 = s.regs.get? .x22
  memory : Changes (SendMessage.scope l code).protected (ramView p s) (ramView p t) l.frame.stack.Contains

theorem prepare_iv {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20))
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendIv s base l.state l.header.base
    BodyReplay base stop s (ivTrace base) t ∧
    DrawCall p s t l .iv base 24 code := by
  have path := send_iv region pc live.state live.head aligned
  refine ⟨path.1,?_⟩
  unfold sendIv called
  constructor
  · exact read_put _ _ _
  · rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    have loc : l.header.base = (DrawSite.iv.region l).base := by
      rfl
    exact (advance_value _ _ _ _ (by decide)).trans (congrArg some loc)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    exact advance_value _ _ _ _ (by decide)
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

theorem prepare_nonce {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendNonce s base l.state l.header.base
    BodyReplay base stop s (nonceTrace base) t ∧
    DrawCall p s t l .nonce base 57 code := by
  have path := send_nonce region pc live.state live.head aligned
  refine ⟨path.1,?_⟩
  unfold sendNonce called
  constructor
  · exact read_put _ _ _
  · rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    have loc : l.header.base+16 = (DrawSite.nonce.region l).base := by
      change l.scratch.base+1200#64+16#64 = _
      rw [BitVec.add_assoc]
      rfl
    exact (advance_value _ _ _ _ (by decide)).trans (congrArg some loc)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    exact advance_value _ _ _ _ (by decide)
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

theorem prepare_suffix {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44))
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSuffix s base l.state l.header.base
    BodyReplay base stop s (suffixTrace base) t ∧
    DrawCall p s t l .suffix base 48 code := by
  have path := send_suffix region pc live.state live.head aligned
  refine ⟨path.1,?_⟩
  unfold sendSuffix called
  constructor
  · exact read_put _ _ _
  · rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    have loc : l.header.base+20 = (DrawSite.suffix.region l).base := by
      change l.scratch.base+1200#64+20#64 = _
      rw [BitVec.add_assoc]
      rfl
    exact (advance_value _ _ _ _ (by decide)).trans (congrArg some loc)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    exact advance_value _ _ _ _ (by decide)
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

theorem prepare_key {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendKey s base l.state l.scratch.base
    BodyReplay base stop s (keyTrace base) t ∧
    DrawCall p s t l .key base 63 code := by
  have path := send_key region pc live.state live.work aligned
  refine ⟨path.1,?_⟩
  unfold sendKey called
  constructor
  · exact read_put _ _ _
  · rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    have loc : l.scratch.base+13064 = (DrawSite.key.region l).base := by
      rfl
    exact (advance_value _ _ _ _ (by decide)).trans (congrArg some loc)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    exact advance_value _ _ _ _ (by decide)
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

theorem prepare_probe {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 72))
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1)
    (live : Live s l) (buf : s.regs.get? .x22 = some l.probeData.base) (code : Address → Prop) :
    let t := sendProbe s base l.state l.probeData.base
    BodyReplay base stop s (probeTrace base) t ∧
    DrawCall p s t l .message base 76 code := by
  have path := send_probe region pc live.state buf aligned
  refine ⟨path.1,?_⟩
  unfold sendProbe called
  constructor
  · exact read_put _ _ _
  · rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    have loc : l.probeData.base+24 = (DrawSite.message.region l).base := by
      change l.scratch.base+13096#64+24#64 = _
      rw [BitVec.add_assoc]
      rfl
    exact (advance_value _ _ _ _ (by decide)).trans (congrArg some loc)
  · repeat rw [read_put_other _ _ _ _ (by decide)]
    exact advance_value _ _ _ _ (by decide)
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

end Discv5.SendMessage.RISCV64
