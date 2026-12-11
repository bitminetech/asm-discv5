import Requirements.Discv5IPFitsRISCV64
import Proofs.Discv5PrefixEqualRISCV64Fetch
import Proofs.Discv5NodeAddRISCV64StackDepthPath
import Proofs.Discv5NodeAddRISCV64FitsScalar
import Proofs.Discv5NodeAddRISCV64LANPeer
import Proofs.Discv5NodeAddRISCV64PrefixPeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def fitsAccess : Discv5.IPFits.RISCV64.Event → Discv5.Bucket.RISCV64.Access
  | .caller e => e
  | .lan e => lanAccess e
  | .prefix e => prefixAccess e

/-- Stack depth and aligned word events of the actual linked IPFits replay. -/
def FitsTraceEvidence : Prop :=
  ∀ (p : Placement) (initial t : Machine) (base : Address) enr (offset : Nat) (out : Machine)
    (trace : List Discv5.IPFits.RISCV64.Event),
    Entry p initial base enr → Frame p initial t →
    t.regs.get? .x2 = some (localStack initial).base →
    childAtOffset offset = some .fits → t.regs.get? .x1 = some (resumePC base offset) →
    Discv5.IPFits.RISCV64.Entry p t (childPC base .fits) →
    Discv5.IPFits.RISCV64.Completed (childPC base .fits) t out trace →
    (∀ e ∈ trace, EventGranted p initial base (fitsAccess e)) →
    StackDepthPath (fitsDelta base) 144 (trace.map fitsAccess) 144 ∧
      ∀ e ∈ trace, WordEventAligned (fitsAccess e)

private theorem leafOffCaller {start caller addr : Address} {off gap : Nat}
    (place : caller = start + BitVec.ofNat 64 gap)
    (position : addr = start + BitVec.ofNat 64 off)
    (smaller : off < gap) (large : gap + 306 < 2 ^ 64) :
    stackDeltaAt caller (caller + 306#64) ⟨addr,[],none,none⟩ = 0#64 := by
  have neq (k : Nat) (fits : gap + k < 2 ^ 64) :
      start + BitVec.ofNat 64 off ≠ start + BitVec.ofNat 64 (gap + k) := by
    intro collision
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp collision)
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt fits] at same
    omega
  unfold stackDeltaAt
  simp only [position,place,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [if_neg (by simpa using neq 0 (by omega)),if_neg (neq 306 large)]

private theorem fits_lan_equal (base : Address) :
    childPC base .fits = (lanCode base).base + 240#64 := by
  change base - 320#64 = base - 320#64 - 240#64 + 240#64
  exact (BitVec.sub_add_cancel _ _).symm

private theorem fits_prefix_equal (base : Address) :
    childPC base .fits = (prefixCode base).base + 64#64 := by
  change base - 320#64 = base - 320#64 - 64#64 + 64#64
  exact (BitVec.sub_add_cancel _ _).symm

theorem lan_path {p : Placement} {initial s t : Machine} {base stop : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {n : Nat} (bound : n ≤ 256) (sp : s.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n))
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (ran : Discv5.IPLAN.RISCV64.Replay (lanCode base).base stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (lanAccess e))
    (alignment : ∀ e ∈ trace, WordEventAligned (lanAccess e)) :
    (SafeReplay p initial base s (trace.map lanAccess) t ∧ PeerReplay p initial base s (trace.map lanAccess) t) ∧
      Frame p initial t ∧ t.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n) ∧
      ∀ e ∈ trace.map lanAccess, fitsDelta base e = 0#64 := by
  induction ran with
  | done => exact ⟨⟨.done ⟨stack_at_depth entry bound sp,frame⟩,.done _⟩,frame,sp,by simp⟩
  | @next before after final tail site member pc localStop fetched decoded retired rest ih =>
    have grant := grants _ List.mem_cons_self
    obtain ⟨afterFrame,afterSP,commute⟩ := lan_peer_retirement entry frame member pc retired grant
      (alignment _ List.mem_cons_self) localStop
    obtain ⟨⟨safe,peer⟩,finalFrame,finalSP,depth⟩ := ih afterFrame (afterSP _ sp)
      (fun e found => grants _ (List.mem_cons_of_mem _ found))
      (fun e found => alignment _ (List.mem_cons_of_mem _ found))
    obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp member
    have fit : site.offset < 172 := by
      rw [← same]
      exact Discv5.IPLAN.RISCV64.site_offset ⟨i,hi⟩
    have code : Text base ((lanCode base).base + BitVec.ofNat 64 site.offset) :=
      ⟨lanCode base,by simp [codeRegions],offset_in_region
        (entry.textValid (lanCode base) (by simp [codeRegions])) fit⟩
    have running : before.regs.get? .PC ≠ some (continuation initial) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ code)
    have step := NativeStep.lan (.next site member pc localStop fetched decoded retired (.done _))
    refine ⟨⟨.next ⟨stack_at_depth entry bound sp,frame⟩ grant running step safe,.next step commute peer⟩,
      finalFrame,finalSP,?_⟩
    intro e seen
    simp only [List.map_cons,List.mem_cons] at seen
    rcases seen with rfl | tailMember
    · exact leafOffCaller (fits_lan_equal base) rfl (show site.offset < 240 by omega) (by decide)
    · exact depth e tailMember

theorem prefix_path {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {n : Nat} (bound : n ≤ 256) (sp : s.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n))
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (ran : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixCode base).base s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (prefixAccess e)) :
    (SafeReplay p initial base s (trace.map prefixAccess) t ∧ PeerReplay p initial base s (trace.map prefixAccess) t) ∧
      Frame p initial t ∧ t.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n) ∧
      ∀ e ∈ trace.map prefixAccess, fitsDelta base e = 0#64 := by
  induction ran with
  | done => exact ⟨⟨.done ⟨stack_at_depth entry bound sp,frame⟩,.done _⟩,frame,sp,by simp⟩
  | @next before after final tail site member pc fetched decoded retired rest ih =>
    have grant := grants _ List.mem_cons_self
    obtain ⟨afterFrame,afterSP,commute⟩ := prefix_peer_retirement entry frame member pc retired grant
    obtain ⟨⟨safe,peer⟩,finalFrame,finalSP,depth⟩ := ih afterFrame (afterSP _ sp)
      (fun e found => grants _ (List.mem_cons_of_mem _ found))
    have fit := (Discv5.Model.PrefixEqual.RISCV64.site_bounds member).2
    have length : Discv5.Model.PrefixEqual.RISCV64.linkedBytes.length ≤ 60 := by decide +kernel
    have code : Text base ((prefixCode base).base + BitVec.ofNat 64 site.offset) :=
      ⟨prefixCode base,by simp [codeRegions],offset_in_region
        (entry.textValid (prefixCode base) (by simp [codeRegions])) (show site.offset < 60 by omega)⟩
    have running : before.regs.get? .PC ≠ some (continuation initial) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ code)
    have step := NativeStep.prefix (.next site member pc fetched decoded retired (.done _))
    refine ⟨⟨.next ⟨stack_at_depth entry bound sp,frame⟩ grant running step safe,.next step commute peer⟩,
      finalFrame,finalSP,?_⟩
    intro e seen
    simp only [List.map_cons,List.mem_cons] at seen
    rcases seen with rfl | tailMember
    · exact leafOffCaller (fits_prefix_equal base) rfl (show site.offset < 64 by omega) (by decide)
    · exact depth e tailMember

theorem fits_checked_replay {p : Placement} {initial s t : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {n z : Nat} (sp : s.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n))
    {trace : List Discv5.IPFits.RISCV64.Event} (callSite : childAtOffset offset = some .fits)
    (ran : Discv5.IPFits.RISCV64.Replay (childPC base .fits) (resumePC base offset) s trace t)
    (depth : StackDepthPath (fitsDelta base) n (trace.map fitsAccess) z)
    (grants : ∀ e ∈ trace, EventGranted p initial base (fitsAccess e))
    (alignment : ∀ e ∈ trace, WordEventAligned (fitsAccess e)) :
    SafeReplay p initial base s (trace.map fitsAccess) t ∧ PeerReplay p initial base s (trace.map fitsAccess) t := by
  induction ran generalizing n with
  | done =>
    cases depth with
    | done bound => exact ⟨.done ⟨stack_at_depth entry bound sp,frame⟩,.done _⟩
  | @next before after final tail site member pc inside fetched decoded retired rest ih =>
    cases depth with
    | next bound motion remainder =>
      have grant := grants _ List.mem_cons_self
      obtain ⟨afterFrame,afterSP,commute⟩ := fits_scalar_step entry frame member pc callSite
        (fun atStop => inside (Option.some.inj (pc.symm.trans atStop))) retired sp grant (alignment _ List.mem_cons_self)
      simp only [fitsAccess] at motion
      rw [stack_path_register motion] at afterSP
      obtain ⟨safe,peer⟩ := ih afterFrame afterSP remainder
        (fun e seen => grants _ (List.mem_cons_of_mem _ seen))
        (fun e seen => alignment _ (List.mem_cons_of_mem _ seen))
      have fit := (Discv5.IPFits.RISCV64.geometry member).2.2
      have code : Text base (childPC base .fits + BitVec.ofNat 64 site.offset) :=
        ⟨childCode base .fits,by simp [codeRegions],offset_in_region
          (entry.textValid (childCode base .fits) (by simp [codeRegions])) (show site.offset < 320 by omega)⟩
      have running : before.regs.get? .PC ≠ some (continuation initial) :=
        fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ code)
      have step := NativeStep.fits callSite (.next site member pc inside fetched decoded retired (.done _))
      exact ⟨.next ⟨stack_at_depth entry bound sp,frame⟩ grant running step safe,.next step commute peer⟩
  | @lan child middle final childTrace tail entered _ call _ rest ih =>
    have start : Discv5.IPLAN.RISCV64.pc child = (lanCode base).base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [entered]
      rfl
    have actual := call.1
    rw [start] at actual
    simp only [List.map_append,List.map_map,Function.comp_def,fitsAccess] at depth ⊢
    obtain ⟨m,front,back⟩ := depth.split
    obtain ⟨⟨safe,peer⟩,post,after,zero⟩ := lan_path entry frame depth.startBound sp actual
      (fun e seen => grants (.lan e) (List.mem_append_left _ (List.mem_map_of_mem seen)))
      (fun e seen => alignment (.lan e) (List.mem_append_left _ (List.mem_map_of_mem seen)))
    have same := front.fixedEnd zero
    subst m
    obtain ⟨endSafe,endPeer⟩ := ih post after back
      (fun e seen => grants _ (List.mem_append_right _ seen))
      (fun e seen => alignment _ (List.mem_append_right _ seen))
    exact ⟨safe.append endSafe,peer.append endPeer⟩
  | @prefixCall child middle final childTrace tail entered _ call _ rest ih =>
    have start : Discv5.Model.PrefixEqual.RISCV64.pc child = (prefixCode base).base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [entered]
      rfl
    have actual := call.1
    rw [start] at actual
    simp only [List.map_append,List.map_map,Function.comp_def,fitsAccess] at depth ⊢
    obtain ⟨m,front,back⟩ := depth.split
    obtain ⟨⟨safe,peer⟩,post,after,zero⟩ := prefix_path entry frame depth.startBound sp actual
      (fun e seen => grants (.prefix e) (List.mem_append_left _ (List.mem_map_of_mem seen)))
    have same := front.fixedEnd zero
    subst m
    obtain ⟨endSafe,endPeer⟩ := ih post after back
      (fun e seen => grants _ (List.mem_append_right _ seen))
      (fun e seen => alignment _ (List.mem_append_right _ seen))
    exact ⟨safe.append endSafe,peer.append endPeer⟩

end Discv5.NodeAdd.RISCV64
