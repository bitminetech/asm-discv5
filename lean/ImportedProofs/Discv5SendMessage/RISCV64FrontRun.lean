import Proofs.Discv5ZeroRISCV64Presence
import ImportedProofs.Discv5SendMessage.RISCV64DrawRun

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


structure FrontGrants (c : Context p l i code) (initial : Machine) : Prop extends DrawGrants c initial where
  copy : ∀ {s child}, Reach c initial child →
    FieldCall p s child l .copy c.base 28 code →
    CopyHost p code (childPC c.base .copy) child
  lookup : ∀ {s child}, Reach c initial child →
    FieldCall p s child l .find c.base 32 code →
    FindHost l code p (childPC c.base .find) child

variable {c : Context p l i code} {initial : Machine}

open PacketEncode.RISCV64 (Ambient)
open Discv5.Reseed.RISCV64 (Populated)

theorem populated_slots {t : Machine} (preserved : Discv5.RISCV64.RegisterSlots s t)
    (before : Populated s) : Populated t := by
  intro r
  have h := before r
  unfold Crypto.RISCV64.SailPort.readGpr at h ⊢
  split
  · rfl
  · rename_i ne
    rw [if_neg ne,Option.isSome_map] at h
    rw [Option.isSome_map]
    refine preserved _ ?_ h
    rw [show r = BitVec.ofNat 5 r.toNat by simp]
    have lt := r.isLt
    generalize r.toNat = i at lt ⊢
    change i < 32 at lt
    interval_cases i <;> decide

theorem find_ambient {t : Machine} {base events} (entry : SessionFind.RISCV64.Entry p s base)
    (done : SessionFind.RISCV64.Completed base s t events) : Ambient p s t := by
  have frame := (SessionFind.RISCV64.verified_completed _root_.RISCV64.discv5_equal.equal entry done).1.frame
  have k := frame.stable.1
  refine ⟨?_,k.registers _ rfl,k.registers _ rfl,populated_slots (fun r _ => frame.present r),
    frame.stable.2,k.tags,k.effects,k.cycles,k.nondeterminism⟩
  intro r outside
  apply k.registers
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem copy_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ s t es, Chain (Step c) [.body 20,.body 4,.random,.body 4,.copy] initial es t ∧
      Recorded c initial (ivLabels c.base l initial ++ copyLabels c.base) es ∧
      Arrived c initial t ∧ Resumed l s t c.base 28 ∧ Front l i (ramView p initial) (ramView p t) := by
  obtain ⟨s,_,earlier,record,arrived,back,opened,iv⟩ := iv_segment o g.toDrawGrants
  obtain ⟨run,call,args⟩ := stage_source (arrived.region o) back.pc (o.align .copy) back.live code
  have head := o.body (n := 4) run rfl
  have grant := g.copy (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,events,done,ret,front,keep⟩ :=
    execute_copy o.v o.sep o.a o.input opened iv call args o.unique grant
  have step : Step c .copy _ (.copy events) t := .copy entry done.run
  have path := earlier.append (.next head (Chain.single step))
  have fields := (copy_fixed done).trans ((sendSource_platform _ _ _ _).trans arrived.resident.fields)
  exact ⟨s,t,_,path,record.append (.cons (.body rfl) (.cons (.copy call args step) .nil)),
    ⟨⟨_,_,path⟩,fields,keep,fun ram => ((arrived.resident.ambient ram).trans
      (sendSource_ambient _ _ _ _)).trans (PacketEncode.RISCV64.copy_ambient done)⟩,ret,front⟩

theorem find_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ s t es, Chain (Step c) [.body 20,.body 4,.random,.body 4,.copy,.body 4,.find] initial es t ∧
      Recorded c initial (ivLabels c.base l initial ++ copyLabels c.base ++ findLabels c.base) es ∧
      Arrived c initial t ∧ Resumed l s t c.base 32 ∧
      t.regs.get? .x10 = some (chosen l i) ∧ Front l i (ramView p initial) (ramView p t) := by
  obtain ⟨_,s,_,earlier,record,arrived,back,front⟩ := copy_segment o g
  obtain ⟨run,call,args⟩ := stage_find (arrived.region o) back.pc (o.align .find) back.live code
  have head := o.body (n := 4) run rfl
  have grant := g.lookup (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,events,done,_,_,fixed,ret,value,after,keep⟩ :=
    execute_find o.v o.sep o.a o.input front call args grant
  have step : Step c .find _ (.find events) t := .find entry done
  have path := earlier.append (.next head (Chain.single step))
  have fields := fixed.trans (sendFind_platform _ _ _ _ _)
  exact ⟨s,t,_,path,record.append (.cons (.body rfl) (.cons (.find call args front step) .nil)),
    ⟨⟨_,_,path⟩,arrived.resident.advance fields keep (fun _ =>
      (sendFind_ambient _ _ _ _ _).trans (find_ambient entry done))⟩,ret,value,after⟩

structure Located (c : Context p l i code) (initial s : Machine) : Prop where
  arrived : Arrived c initial s
  cur : s.regs.get? .PC = some (sitePC c.base (lookupPC i))
  live : Live s l
  slot : s.regs.get? .x19 = some (chosen l i)
  front : Front l i (ramView p initial) (ramView p s)

theorem start_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa) initial es t ∧
      Recorded c initial (frontLabels c.base l initial) es ∧ Located c initial t := by
  obtain ⟨_,s,_,earlier,record,arrived,back,value,front⟩ := find_segment o g
  have ready := arrived.region o s (.refl _) rfl
  have saved := (save_slot ready back.pc value).2.1
  obtain ⟨run,cur,live,slot,after⟩ := select_slot ready
    (fun t k eq => arrived.region o t (saved.trans k) eq) o.v back value front
  have step := o.body (n := 2) run rfl
  have path := earlier.append (Chain.single step)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl) .nil),
    ⟨⟨_,_,path⟩,arrived.resident.unchanged (selectSlot_platform _ _ _ _) rfl (selectSlot_ambient _ _ _ _)⟩,
    cur,live,slot,after⟩

end Discv5.SendMessage.RISCV64
