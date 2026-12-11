import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64Payload

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def slotArg : SiteIndex := ⟨76,by decide⟩
private def sizeArg : SiteIndex := ⟨77,by decide⟩
private def zeroCall : SiteIndex := ⟨78,by decide⟩

def clearSlotTrace (base dest : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base slotArg,quietEvent base sizeArg,quietEvent base zeroCall] ++
    (Discv5.Zero.RISCV64.publicTrace (childPC base .zero) dest 448).map zeroAccess

theorem cleared_slot {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (fit : i < 442)
    (pc : t.regs.get? .PC = some (base + 198#64))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    ∃ v trace, Replay base (continuation s) t trace v ∧ trace.length = 2245 ∧ Frame p s v ∧
      v.regs.get? .PC = some (resumePC base 204) ∧
      (∀ j < 448, (view p v).byteAt (slotAddress (tableView p s) i + BitVec.ofNat 64 j) = 0#8) ∧
      (∀ physical, (∀ j < 448, physical ≠ (p.physical (slotAddress (tableView p s) i + BitVec.ofNat 64 j)).toNat) →
        v.mem[physical]? = t.mem[physical]?) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x26 →
        v.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace v ∧ PeerReplay p s base t trace v) ∧ trace = clearSlotTrace base (slotAddress (tableView p s) i) := by
  let dest := slotAddress (tableView p s) i
  let a := registerStep base slotArg t (.Regidx 10) dest
  let b := registerStep base sizeArg a (.Regidx 11) 448#64
  let u := entered base .zero 204 b
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base sizeArg) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have pb : b.regs.get? .PC = some (sitePC base zeroCall) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have first := move_register entry frame slotArg pc (.Regidx 19) (.Regidx 10) dest rfl slot
  have second : NativeStep base a (observed a (sitePC base sizeArg) (siteAt sizeArg)) b :=
    add_register_immediate entry fa sizeArg pa (.Regidx 0) (.Regidx 11) 448 0 rfl rfl
  obtain ⟨call, ready, inside, link, mem⟩ := invoke entry fb zeroCall pb .zero (-7836) rfl rfl rfl
  have keep (r : Register) (preserved : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x26) :
      u.regs.get? r = t.regs.get? r := by
    rcases preserved with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold u entered b a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  have ptr : u.regs.get? .x10 = some dest := by
    unfold u entered b a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have length : u.regs.get? .x11 = some 448#64 := by
    unfold u entered b
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have output : Discv5.Zero.RISCV64.output u = ⟨dest,448⟩ := by
    unfold Discv5.Zero.RISCV64.output Discv5.Zero.RISCV64.count Discv5.StoreBE.RISCV64.pointer
    rw [ptr,length]
    rfl
  obtain ⟨valid,_,_,table⟩ := slot_region entry fit
  have owns (a : Address) (within : (Discv5.Zero.RISCV64.output u).Contains a) : Writable p s a :=
    ⟨tableLoan p s,by simp [writeRegions], table a (output ▸ within)⟩
  have readyEntry := zero_entry entry ready inside link ((keep .x2 (by simp)).trans sp)
    (show u.regs.get? .x10 = some (Discv5.StoreBE.RISCV64.pointer u) by rw [Discv5.StoreBE.RISCV64.pointer,ptr]; rfl)
    (show u.regs.get? .x11 = some (Discv5.Zero.RISCV64.count u) by rw [Discv5.Zero.RISCV64.count,length]; rfl)
    (output.symm ▸ valid) owns (by
      change (childCode base .zero).Disjoint (Discv5.Zero.RISCV64.output u)
      rw [output]
      intro addr code out
      exact entry.outputApart (tableLoan p s) (by simp) (childCode base .zero) (by simp [codeRegions]) addr (table addr out) code)
  obtain ⟨v,_,tail,after,tailLength,ret,kept,cleared,outside,certificate,tailExact⟩ :=
    zero_run entry ready readyEntry link ((keep .x2 (by simp)).trans sp) owns
  have ran : Replay base (continuation s) t _ u :=
    .next (caller_running entry slotArg pc) first
      (.next (caller_running entry sizeArg pa) second (.next (caller_running entry zeroCall pb) call (.done _)))
  have a2 : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have b2 : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans a2
  have u2 := (keep .x2 (by simp)).trans sp
  have safe := SafeReplay.callerLocal entry slotArg frame sp pc rfl rfl first
    (SafeReplay.callerLocal entry sizeArg fa a2 pa rfl rfl second
      (SafeReplay.callerLocal entry zeroCall fb b2 pb rfl rfl call
        (.done ⟨stack_at_depth entry (n := 144) (by decide) u2,ready⟩)))
  have peers := PeerReplay.callerLocal entry slotArg frame pc rfl rfl first
    (PeerReplay.callerLocal entry sizeArg fa pa rfl rfl second
      (PeerReplay.callerLocal entry zeroCall fb pb rfl rfl call (.done _)))
  refine ⟨v,_,ran.append tail,?_,after,ret,?_,?_,?_,⟨safe.append certificate.1,peers.append certificate.2⟩,?_⟩
  · rw [List.length_append,tailLength]
    have cnt : (Discv5.Zero.RISCV64.count u).toNat = 448 := by
      unfold Discv5.Zero.RISCV64.count
      rw [length]
      rfl
    change 3 + (5 * (Discv5.Zero.RISCV64.count u).toNat + 2) = 2245
    rw [cnt]
  · intro j width
    exact cleared _ (output.symm ▸ offset_in_region valid width)
  · intro physical denied
    refine (outside physical ?_).trans (congrArg (·[physical]?)
      (mem.trans ((register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _))))
    rintro ⟨j,width,same⟩
    change j < (Discv5.Zero.RISCV64.output u).size at width
    rw [output] at width
    have destEq : Discv5.StoreBE.RISCV64.pointer u = dest := by rw [Discv5.StoreBE.RISCV64.pointer,ptr]; rfl
    change physical = (p.physical (Discv5.StoreBE.RISCV64.pointer u + BitVec.ofNat 64 j)).toNat at same
    rw [destEq] at same
    exact denied j width same
  · intro r fixed
    have retained : Discv5.Zero.RISCV64.WritableRegister r = false := by
      rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (kept.regs r retained).trans (keep r fixed)

  · have dstEq : Discv5.StoreBE.RISCV64.pointer u = dest := by rw [Discv5.StoreBE.RISCV64.pointer,ptr]; rfl
    have count : (Discv5.Zero.RISCV64.count u).toNat = 448 := by rw [Discv5.Zero.RISCV64.count,length]; rfl
    rw [clearSlotTrace,tailExact]
    change _ ++ (Discv5.Zero.RISCV64.publicTrace (childPC base .zero) (Discv5.StoreBE.RISCV64.pointer u) (Discv5.Zero.RISCV64.count u).toNat).map zeroAccess = _
    rw [dstEq,count]
    rfl

end Discv5.NodeAdd.RISCV64
