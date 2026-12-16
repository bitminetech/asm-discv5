import ImportedProofs.Discv5SendMessage.RISCV64Writes
import ImportedProofs.Discv5SendMessage.Stamp

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Sail.ConcurrencyInterfaceV1
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

theorem session_updates {base stop : Address}
    (v : l.Valid i) (found : selected i = some j)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (slotReg : s.regs.get? .x19 = some (l.slot j).base)
    (workReg : s.regs.get? .x26 = some l.scratch.base)
    (count : (ramView p s).read64 ((l.slot j).base+104) = (i.sessions j).counter)
    (now : (ramView p s).read64 (l.scratch.base+24) = i.now)
    (area : ∀ u, Kept s u → u.mem = s.mem → Ready p u base stop)
    (read : WordRead p (put s .nextPC (fallPC base 34)) ((l.slot j).base+104))
    (write : OrdinaryWordWrite (put (sequenceRaised base (i.sessions j).counter s)
      .nextPC (fallPC base 36)) ((l.slot j).base+104) (p.physical ((l.slot j).base+104)))
    (mapSeq : Mapping p (scope l code).protected ((l.slot j).base+104))
    (mapTime : Mapping p (scope l code).protected ((l.slot j).base+64))
    (next : let mid := sequenceUpdate p base (l.slot j).base (i.sessions j).counter s
      (∀ u, Kept mid u → u.mem = mid.mem → Ready p u base stop) ∧
      WordRead p (put mid .nextPC (fallPC base 37)) (l.scratch.base+24) ∧
      OrdinaryWordWrite (put (stampRaised base i.now mid) .nextPC (fallPC base 39))
        ((l.slot j).base+64) (p.physical ((l.slot j).base+64))) :
    let t := stampUpdate p base (l.slot j).base i.now
      (sequenceUpdate p base (l.slot j).base (i.sessions j).counter s)
    BodyReplay base stop s
      (sequenceTrace base (l.slot j).base ++ stampTrace base (l.slot j).base l.scratch.base) t ∧
    t.regs.get? .PC = some (sitePC base 40) ∧
    t.regs.get? .x5 = some ((i.sessions j).counter+1) ∧
    Stamped l i j code (ramView p s) (ramView p t) := by
  have bound := selected_bound found
  let mid := sequenceUpdate p base (l.slot j).base (i.sessions j).counter s
  have seq := sequence_effect (held := (scope l code).protected) (s := s)
    base (l.slot j).base (i.sessions j).counter mapSeq
  have time := stamp_effect (held := (scope l code).protected) (s := mid)
    base (l.slot j).base i.now mapTime
  have current := now_after v bound now seq
  have effect := after_stamp v bound seq time
  have aligned (offset : Nat) (mul : offset % 8 = 0) :
      ((l.slot j).base+BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    have room : 200112 + 112*j + 112 ≤ l.stateArea.bytes := by change _ ≤ 245392; omega
    have valid : (l.slot j).base.toNat % 8 = 0 :=
      (offset_aligned v.state room (by decide) (by omega)).2
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,valid,
      BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),mul]
  rw [view_word] at count current
  obtain ⟨ra,ca⟩ := sequence_run area pc slotReg read count write (aligned 104 (by decide))
  have session : mid.regs.get? .x19 = some (l.slot j).base := by
    unfold mid sequenceUpdate sequenceRaised
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact slotReg
  have work : mid.regs.get? .x26 = some l.scratch.base := by
    unfold mid sequenceUpdate sequenceRaised
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact workReg
  obtain ⟨rb,cb⟩ := stamp_run next.1 ca session work next.2.1 current next.2.2 (aligned 64 (by decide))
  refine ⟨ra.append rb,cb,?_,effect⟩
  unfold stampUpdate stampRaised sequenceUpdate
  rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  exact advance_value _ _ _ _ (by decide)

end Discv5.SendMessage.RISCV64
