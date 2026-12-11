import Proofs.Discv5NodeAddRISCV64FitsCheckedReplay
import Models.Discv5NodeAddRISCV64Contract
import Proofs.Discv5NodeAddRISCV64Fetch
import Equal.Discv5IPFitsRISCV64
import Proofs.Discv5IPLANRISCV64Flow

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem lan_replay {p : Placement} {s t u : Machine} {base stop : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (replay : Discv5.IPLAN.RISCV64.Replay (lanCode base).base stop t trace u) :
    Replay base (continuation s) t (trace.map lanAccess) u := by
  induction replay with
  | done => exact .done _
  | next site member pc inner fetch decode retire _ rest =>
    have fit : site.offset < 172 := by
      obtain ⟨i, hi, atSite⟩ := List.mem_iff_getElem.mp member
      rw [← atSite]
      exact Discv5.IPLAN.RISCV64.site_offset ⟨i,hi⟩
    have text : Text base ((lanCode base).base + BitVec.ofNat 64 site.offset) :=
      ⟨lanCode base, by simp [codeRegions],offset_in_region
        (entry.textValid (lanCode base) (by simp [codeRegions])) fit⟩
    have running : _ ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.lan (.next site member pc inner fetch decode retire (.done _))) rest

private theorem prefix_replay {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (replay : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixCode base).base t trace u) :
    Replay base (continuation s) t (trace.map prefixAccess) u := by
  induction replay with
  | done => exact .done _
  | next site member pc fetch decode retire _ rest =>
    have bound := (Discv5.Model.PrefixEqual.RISCV64.site_bounds member).2
    have len : Discv5.Model.PrefixEqual.RISCV64.linkedBytes.length ≤ (prefixCode base).size := by dsimp only [prefixCode,Discv5.IPFits.RISCV64.prefixCode]; decide +kernel
    have text : Text base ((prefixCode base).base + BitVec.ofNat 64 site.offset) :=
      ⟨prefixCode base,by simp [codeRegions],offset_in_region
        (entry.textValid (prefixCode base) (by simp [codeRegions])) (show site.offset < (prefixCode base).size by omega)⟩
    have running : _ ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.prefix (.next site member pc fetch decode retire (.done _))) rest

private theorem fits_replay {p : Placement} {s t u : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.IPFits.RISCV64.Event} (actualCall : childAtOffset offset = some .fits)
    (replay : Discv5.IPFits.RISCV64.Replay (childPC base .fits) (resumePC base offset) t trace u) :
    Replay base (continuation s) t (trace.map fitsAccess) u := by
  induction replay with
  | done => exact .done _
  | next site member pc inner fetch decode retire _ rest =>
    have bound := (Discv5.IPFits.RISCV64.geometry member).2.2
    have text : Text base (childPC base .fits + BitVec.ofNat 64 site.offset) :=
      ⟨childCode base .fits,by simp [codeRegions],offset_in_region
        (entry.textValid (childCode base .fits) (by simp [codeRegions])) (show site.offset < 320 by omega)⟩
    have running : _ ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.fits actualCall (.next site member pc inner fetch decode retire (.done _))) rest
  | @lan child middle final childTrace tail atPC inside call resume rest ih =>
    have pc : Discv5.IPLAN.RISCV64.pc child = (lanCode base).base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [atPC]
      rfl
    have actual := call.1
    rw [pc] at actual
    simpa only [List.map_append,List.map_map,Function.comp_def] using (lan_replay entry actual).append ih
  | @prefixCall child middle final childTrace tail atPC inside call resume rest ih =>
    have pc : Discv5.Model.PrefixEqual.RISCV64.pc child = (prefixCode base).base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [atPC]
      rfl
    have actual := call.1
    rw [pc] at actual
    simpa only [List.map_append,List.map_map,Function.comp_def] using (prefix_replay entry actual).append ih

private theorem fits_kept {s t : Machine} (child : Discv5.IPFits.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,child.tags,child.effects,child.cycles,child.nondeterminism⟩
  intro r allowed
  apply child.registers r
  cases r <;> first | rfl | contradiction

theorem fits_run {p : Placement} {s t : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ready : Discv5.IPFits.RISCV64.Entry p t (childPC base .fits))
    (actualCall : childAtOffset offset = some .fits) (ra : t.regs.get? .x1 = some (resumePC base offset))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (grants : ∀ e, Discv5.IPFits.RISCV64.EventGranted p t e →
      Discv5.IPFits.RISCV64.FetchGranted p (childPC base .fits) e →
      EventGranted p s base (fitsAccess e)) :
    ∃ (u : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace u ∧ Frame p s u ∧ trace.length ≤ 95146 ∧
      u.regs.get? .PC = some (resumePC base offset) ∧ u.regs.get? .x2 = some (localStack s).base ∧
      (∀ i < 13, savedGpr u i = savedGpr t i) ∧
      u.regs.get? .x10 = some (Discv5.IPFits.RISCV64.result p t) ∧
      (∀ physical, ¬Discv5.IPFits.RISCV64.OwnsPhysical p t physical →
        u.mem[physical.toNat]? = t.mem[physical.toNat]?) ∧
      (∀ e ∈ trace, EventGranted p s base e) ∧
      (FitsTraceEvidence → SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ events, Discv5.IPFits.RISCV64.Completed (childPC base .fits) t u events ∧ trace = events.map fitsAccess := by
  obtain ⟨u,trace,actual,bound,_,ret,_,_,_⟩ := Discv5.IPFits.RISCV64.function_run_bounded ready
  have verified := RISCV64.discv5_ip_fits.equal
  have done : Discv5.IPFits.RISCV64.Completed (childPC base .fits) t u trace := ⟨actual,ret⟩
  have result := verified.reference p t (childPC base .fits) u trace ready done
  have abi := verified.abi p t (childPC base .fits) u trace ready done
  obtain ⟨kept, footprint⟩ := verified.memorySafety p t (childPC base .fits) u trace ready done
  have link : Discv5.IPFits.RISCV64.returnPC t = resumePC base offset := by
    simp [Discv5.IPFits.RISCV64.returnPC,ra]
  rw [link] at actual ret
  have stackEq : (Discv5.IPFits.RISCV64.stack t).base = (stack s).base := by
    change ((t.regs.get? .x2).getD 0) - 112#64 = stackPointer s - 256#64
    rw [sp]
    change stackPointer s - 144#64 - 112#64 = stackPointer s - 256#64
    rw [BitVec.sub_sub]
    rfl
  have frameOut : Frame p s u := by
    refine ⟨⟨frame.1.1.trans (fits_kept kept.stable.1),frame.1.2.trans kept.stable.2⟩,?_⟩
    intro physical denied
    apply (kept.outside physical ?_).trans (frame.2 physical denied)
    rintro ⟨a,inChild,alias⟩
    have lo := inChild.1
    have hi := inChild.2
    change (Discv5.IPFits.RISCV64.stack t).base.toNat ≤ a.toNat at lo
    change a.toNat < (Discv5.IPFits.RISCV64.stack t).base.toNat + 112 at hi
    rw [stackEq] at lo hi
    refine denied ⟨a,⟨stack s,by simp [writeRegions],lo,?_⟩,alias.symm⟩
    change a.toNat < (stack s).base.toNat + 256
    omega
  refine ⟨u,trace.map fitsAccess,fits_replay entry actualCall actual,frameOut,by simpa using bound,
    ret,abi.2.1.trans sp,abi.2.2,result,kept.outside,?_,?_,trace,done,rfl⟩
  · intro e listed
    obtain ⟨childEvent, seen, rfl⟩ := List.mem_map.mp listed
    obtain ⟨data, text, _⟩ := footprint childEvent seen
    exact grants childEvent data text
  · intro evidence
    have loan (e : Discv5.IPFits.RISCV64.Event) (seen : e ∈ trace) : EventGranted p s base (fitsAccess e) := by
      obtain ⟨data,text,_⟩ := footprint e seen
      exact grants e data text
    obtain ⟨depth,align⟩ := evidence p s t base enr offset u trace entry frame sp actualCall ra ready done loan
    exact fits_checked_replay entry frame sp actualCall actual depth loan align

end Discv5.NodeAdd.RISCV64
