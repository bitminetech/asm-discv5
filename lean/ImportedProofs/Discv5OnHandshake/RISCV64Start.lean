import ImportedProofs.Discv5OnHandshake.RISCV64LocalWrite
import ImportedProofs.Discv5OnHandshake.RISCV64Back

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP saveDepth saves_inside packet_stack PacketData)
open Discv5.Bucket.RISCV64 (pushState)
open PacketEncode.RISCV64 (ramView)

def beginTrace (base : Address) (s : Machine) := observed s base (siteAt 0) :: spillTrace s base 13

theorem begin_handshake {p : Placement} {base : Address} {s : Machine} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .riscv64) (origin : stackPointer s = l.sp)
    (entry : SaveEntry p s base)
    (arg : s.regs.get? .x10 = some l.scratch.base)
    (unique : ∀ q, PacketData l q → ∀ b, l.stack.Contains b → p.physical q = p.physical b → q = b) :
    let t := pushState p s base 13
    BodyReplay base (link s) s (beginTrace base s) t ∧
    t.regs.get? .PC = some (sitePC base (14)) ∧
    t.regs.get? .x2 = some (resumeSP l) ∧
    t.regs.get? .x10 = some l.scratch.base ∧ Intact l (ramView p s) (ramView p t) := by
  have top : (stack s).base = resumeSP l := by
    rw [stack,origin,resumeSP,saveDepth,arch]
  have sub (q : Address) (h : (stack s).Contains q) : l.stack.Contains q := by
    apply (saves_inside v).2
    change (stack s).base.toNat ≤ q.toNat ∧ q.toNat < (stack s).base.toNat + 112 at h
    rw [top] at h
    change (resumeSP l).toNat ≤ q.toNat ∧ q.toNat < (resumeSP l).toNat + (saveDepth l + l.linkBytes)
    have size : saveDepth l = 112 := by rw [saveDepth,arch]
    omega
  obtain ⟨path,frame⟩ := setup entry
  obtain ⟨pc,ptr,_,work,_⟩ := setup_cursor p s base
  refine ⟨path,pc,ptr.trans (congrArg some top),work.trans arg,?_⟩
  intro q h
  have same := frame.outside (p.physical q) (by
    rintro ⟨b,hit,eq⟩
    have addr := unique q h b (sub _ hit) eq
    exact packet_stack v h (addr.symm ▸ sub _ hit))
  exact congrArg (fun z => Option.getD z 0) same

end Discv5.OnHandshake.RISCV64
