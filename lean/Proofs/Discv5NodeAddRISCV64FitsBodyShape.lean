import Proofs.Discv5NodeAddRISCV64FitsLink
import Proofs.Discv5NodeAddRISCV64FitsLease

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (regNumber decodeGPR decodeGPR_put_pc aligned_add)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private inductive FitsPending (base : Address) (s : Machine) : Nat → Prop where
  | caller {off} : s.regs.get? .PC = some (childPC base .fits + BitVec.ofNat 64 off) → FitsPending base s off
  | candidate : s.regs.get? .PC = some (lanCode base).base →
      decodeGPR s (.Regidx 1) = some (childPC base .fits + 94#64) →
      ((decodeGPR s (.Regidx 10)).getD 0).toNat % 8 = 0 → FitsPending base s 94
  | «prefix» : s.regs.get? .PC = some (prefixCode base).base →
      decodeGPR s (.Regidx 1) = some (childPC base .fits + 186#64) → FitsPending base s 186
  | slot : s.regs.get? .PC = some (lanCode base).base →
      decodeGPR s (.Regidx 1) = some (childPC base .fits + 212#64) →
      ((decodeGPR s (.Regidx 10)).getD 0).toNat % 8 = 0 → FitsPending base s 212

private theorem fits_pc_lan (base : Address) (off : Nat) (upper : off ≤ 320) :
    childPC base .fits + BitVec.ofNat 64 off ≠ (lanCode base).base := by
  intro h
  change (base - 320#64) + BitVec.ofNat 64 off = (base - 320#64) - 240#64 at h
  rw [BitVec.sub_eq_add_neg (base - 320#64)] at h
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega)] at same
  change off = 18446744073709551376 at same
  omega

private theorem fits_pc_prefix (base : Address) (off : Nat) (upper : off ≤ 320) :
    childPC base .fits + BitVec.ofNat 64 off ≠ (prefixCode base).base := by
  intro h
  change (base - 320#64) + BitVec.ofNat 64 off = (base - 320#64) - 64#64 at h
  rw [BitVec.sub_eq_add_neg (base - 320#64)] at h
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega)] at same
  change off = 18446744073709551552 at same
  omega

private theorem fits_lan_prefix (base : Address) : (lanCode base).base ≠ (prefixCode base).base := by
  change base - 320#64 - 240#64 ≠ base - 320#64 - 64#64
  intro h
  rw [BitVec.sub_eq_add_neg (base - 320#64) (240#64),BitVec.sub_eq_add_neg (base - 320#64) (64#64)] at h
  exact (by decide : (-240#64 : Address) ≠ -64#64) ((BitVec.add_right_inj _).mp h)

private theorem fits_body_pc {s : Machine} {base : Address} {off : Nat}
    (state : FitsPending base s off) {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    (pc : s.regs.get? .PC = some (childPC base .fits + BitVec.ofNat 64 site.offset)) (bound : off ≤ 308) :
    site.offset = off := by
  have cover := (Discv5.IPFits.RISCV64.geometry member).2.2
  cases state with
  | caller located => exact fits_address_at member (by omega) (Option.some.inj (pc.symm.trans located))
  | candidate located =>
    exact False.elim (fits_pc_lan base site.offset (by omega) (Option.some.inj (pc.symm.trans located)))
  | «prefix» located =>
    exact False.elim (fits_pc_prefix base site.offset (by omega) (Option.some.inj (pc.symm.trans located)))
  | slot located =>
    exact False.elim (fits_pc_lan base site.offset (by omega) (Option.some.inj (pc.symm.trans located)))

private theorem fits_pending_live {p : Placement} {initial s : Machine} {base : Address} {off : Nat}
    (entry : Discv5.IPFits.RISCV64.Entry p initial (childPC base .fits))
    (state : FitsPending base s off) (hi : off ≤ 308) :
    s.regs.get? .PC ≠ some (Discv5.IPFits.RISCV64.returnPC initial) := by
  intro stop
  apply entry.linkApart.1
  cases state with
  | caller pc =>
    rw [← Option.some.inj (pc.symm.trans stop)]
    exact .inl (offset_in_region entry.callerValid (show off < 320 by omega))
  | candidate pc =>
    rw [← Option.some.inj (pc.symm.trans stop)]
    exact .inr (.inl (by simpa using offset_in_region entry.lanValid (i := 0) (by change 0 < 172; decide)))
  | «prefix» pc =>
    rw [← Option.some.inj (pc.symm.trans stop)]
    exact .inr (.inr (by simpa using offset_in_region entry.prefixValid (i := 0) (by change 0 < 60; decide)))
  | slot pc =>
    rw [← Option.some.inj (pc.symm.trans stop)]
    exact .inr (.inl (by simpa using offset_in_region entry.lanValid (i := 0) (by change 0 < 172; decide)))

private theorem fits_stopped {s t : Machine} {f stop : Address} {trace : List Discv5.IPFits.RISCV64.Event}
    (run : Discv5.IPFits.RISCV64.Replay f stop s trace t) (pc : s.regs.get? .PC = some stop) : trace = [] := by
  cases run with
  | done => rfl
  | next _ _ atPC inside _ _ _ _ => exact False.elim (inside (Option.some.inj (atPC.symm.trans pc)))
  | lan atPC inside _ _ _ => exact False.elim (inside (Option.some.inj (atPC.symm.trans pc)))
  | prefixCall atPC inside _ _ _ => exact False.elim (inside (Option.some.inj (atPC.symm.trans pc)))

private theorem fits_leaf_aligned {s t : Machine} {off : Nat}
    (mid : off = 94 ∨ off = 186 ∨ off = 212)
    (kept : LeavesKept s t) (aligned : FitsRegistersAligned s off) : FitsRegistersAligned t off := by
  intro r wanted
  have tracked : regNumber r ∈ [0,1,2,9,17,20,25,26] := by
    have fit : regNumber r < 32 := by cases r with | Regidx n => exact n.isLt
    rcases mid with rfl | rfl | rfl <;>
      exact (show ∀ n : Fin 32, fitsAlignedRegister _ n.val = true →
        n.val ∈ [0,1,2,9,17,20,25,26] by decide +kernel) ⟨_,fit⟩ wanted
  rw [kept.2 r tracked]
  exact aligned r wanted

private theorem fits_body_sp {s initial root : Machine} {off : Nat}
    (sp : s.regs.get? .x2 = some (stackPointer root - BitVec.ofNat 64 (144 + fitsRelativeDepth off)))
    (base : (Discv5.IPFits.RISCV64.stack initial).base = (stack root).base)
    (pos : 40 ≤ off) (notRet : off ≠ 308) :
    s.regs.get? .x2 = some (Discv5.IPFits.RISCV64.stack initial).base := by
  rw [base,sp]
  have nz : (off == 0) = false := by simp [show off ≠ 0 by omega]
  have nr : (off == 308) = false := by simp [notRet]
  rw [fitsRelativeDepth,nz,nr]
  rfl

private theorem fits_prepared_alignment {s : Machine} {next : Address} {off : Nat}
    (aligned : FitsRegistersAligned s off) : FitsRegistersAligned (put s .nextPC next) off := by
  intro r live
  rw [decodeGPR_put_pc]
  exact aligned r live

private theorem fits_after_alignment {s exec : Machine} {fall target : Address}
    {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites) (_body : 40 ≤ site.offset)
    (effect : FitsBodyEffect (put s .nextPC fall) exec site)
    (aligned : FitsRegistersAligned s site.offset) {next} (edge : next ∈ fitsSuccessors site) :
    FitsRegistersAligned (put exec .PC target) next := by
  intro r live
  rw [decodeGPR_put_PC]
  exact effect.successor_aligned member (by omega) (fits_prepared_alignment aligned) edge r live

private theorem fits_call_prepared {p : Placement} {root s exec : Machine} {base target : Address}
    {enr : EthLib.Networking.Enr.Enr} {site : Site}
    (entry : Entry p root base enr) (frame : Frame p root s)
    (member : site ∈ Discv5.IPFits.RISCV64.sites) (_body : 40 ≤ site.offset)
    (pc : s.regs.get? .PC = some (childPC base .fits + BitVec.ofNat 64 site.offset))
    (aligned : FitsRegistersAligned s site.offset) {imm : BitVec 21}
    (form : site.scalar = .JAL (imm,.Regidx 1)) (width : site.encoding.width = 4)
    (alignedInput : fitsAlignedRegister site.offset 10 = true)
    (executed : (executeScalar site.scalar).run
      (put s .nextPC (childPC base .fits + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) exec)
    (effect : FitsBodyEffect (put s .nextPC (childPC base .fits + BitVec.ofNat 64 site.offset +
      BitVec.ofNat 64 site.encoding.width)) exec site)
    (flow : FitsInstructionPC site (put s .nextPC (childPC base .fits + BitVec.ofNat 64 site.offset +
      BitVec.ofNat 64 site.encoding.width)) exec (childPC base .fits + BitVec.ofNat 64 site.offset)
      (childPC base .fits + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
    (atTarget : exec.regs.get? .nextPC = some target) :
    let after := put exec .PC target
    after.regs.get? .PC = some (childPC base .fits + BitVec.ofNat 64 site.offset + imm.signExtend 64) ∧
      decodeGPR after (.Regidx 1) = some (childPC base .fits + BitVec.ofNat 64 (site.offset + 4)) ∧
      ((decodeGPR after (.Regidx 10)).getD 0).toNat % 8 = 0 := by
  let f := childPC base .fits
  let addr := f + BitVec.ofNat 64 site.offset
  let fall := addr + BitVec.ofNat 64 site.encoding.width
  have facts := fits_shape member
  have codeAlign := fits_alignment entry
  have pcEven : addr.toNat % 2 = 0 := aligned_add (by decide) (show f.toNat % 2 = 0 from
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero codeAlign))) (by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    exact facts.2.2.1)
  have immEven := facts.2.1
  rw [form] at immEven executed
  rw [FitsInstructionPC,form] at flow
  have link := fits_jal_link entry frame pc imm pcEven immEven executed
  have fallEq : fall = f + BitVec.ofNat 64 (site.offset + 4) := by
    unfold fall addr
    rw [width,BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨(read_put _ _ _).trans (atTarget.symm.trans flow),?_,?_⟩
  · rw [decodeGPR_put_PC,link]
    exact congrArg some fallEq
  · rw [decodeGPR_put_PC,effect.unchanged _,decodeGPR_put_pc]
    · exact aligned (.Regidx 10) alignedInput
    · intro dst written
      rw [form] at written
      cases Option.some.inj written
      decide

private theorem fits_body_shape {p : Placement} {root initial s t : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p root base enr)
    (child : Discv5.IPFits.RISCV64.Entry p initial (childPC base .fits))
    (callSite : childAtOffset offset = some .fits)
    (link : Discv5.IPFits.RISCV64.returnPC initial = resumePC base offset)
    (stackBase : (Discv5.IPFits.RISCV64.stack initial).base = (stack root).base)
    {trace : List Discv5.IPFits.RISCV64.Event}
    (run : Discv5.IPFits.RISCV64.Replay (childPC base .fits) (Discv5.IPFits.RISCV64.returnPC initial) s trace t)
    (returned : t.regs.get? .PC = some (Discv5.IPFits.RISCV64.returnPC initial))
    (grants : ∀ e ∈ trace, EventGranted p root base (fitsAccess e))
    {off : Nat} (body : 40 ≤ off) (hi : off ≤ 308) (loc : FitsPending base s off)
    (frame : Frame p root s) (spills : Discv5.IPFits.RISCV64.SpillsIntact p initial s)
    (sp : s.regs.get? .x2 = some (stackPointer root - BitVec.ofNat 64 (144 + fitsRelativeDepth off)))
    (aligned : FitsRegistersAligned s off)
    (ra : 280 < off → decodeGPR s (.Regidx 1) = some (Discv5.IPFits.RISCV64.returnPC initial)) :
    StackDepthPath (fitsDelta base) (144 + fitsRelativeDepth off) (trace.map fitsAccess) 144 ∧
      ∀ e ∈ trace, WordEventAligned (fitsAccess e) := by
  induction run generalizing off with
  | done => exact False.elim (fits_pending_live child loc hi returned)
  | @next before after final tail site member pc inside fetched decoded retired rest ih =>
    have eq := fits_body_pc loc member pc hi
    subst off
    let f := childPC base .fits
    let address := f + BitVec.ofNat 64 site.offset
    let fall := address + BitVec.ofNat 64 site.encoding.width
    let event := Discv5.IPFits.RISCV64.observed before address site
    have grant : EventGranted p root base event := grants _ List.mem_cons_self
    have word := fits_local_alignment member aligned address
    have bound := fits_depth_bound site.offset
    have inside' : before.regs.get? .PC ≠ some (resumePC base offset) := by
      intro atStop
      apply inside
      rw [link]
      exact Option.some.inj (pc.symm.trans atStop)
    obtain ⟨afterFrame,afterSP,_⟩ := fits_scalar_step entry frame member pc callSite inside' retired sp grant word
    obtain ⟨exec,target,done,atTarget,executed,effect,flow⟩ := fits_flow_retired entry frame body member aligned pc retired grant
    have afterPC : after.regs.get? .PC = some target := by rw [done]; exact read_put _ _ _
    have memories : after.mem = before.mem := by rw [done]; exact effect.memory
    have afterSpills : Discv5.IPFits.RISCV64.SpillsIntact p initial after := by
      unfold Discv5.IPFits.RISCV64.SpillsIntact at *
      rwa [memories]
    have tailGranted (e : Discv5.IPFits.RISCV64.Event) (seen : e ∈ tail) := grants e (List.mem_cons_of_mem _ seen)
    have nextShape {next : Nat} (edge : next ∈ fitsSuccessors site) (pending : FitsPending base after next) :
        StackDepthPath (fitsDelta base) (144 + fitsRelativeDepth site.offset)
           (event :: tail.map fitsAccess) 144 ∧ ∀ e ∈ tail, WordEventAligned (fitsAccess e) := by
      have range := fits_successor_depth member edge
      have lower := fits_body_successor member body edge
      have motion := fits_depth_transition member edge before base
      have stackNew := afterSP.trans (congrArg some (stack_path_register motion))
      have layout : FitsRegistersAligned after next := by
        rw [done]
        exact fits_after_alignment member body effect aligned edge
      have preserves (high : 280 < next) : decodeGPR after (.Regidx 1) = some (Discv5.IPFits.RISCV64.returnPC initial) := by
        rw [done,decodeGPR_put_PC]
        exact fits_saved_link entry frame child member edge high ra spills
          (fun nonReturn => fits_body_sp sp stackBase body nonReturn) grant executed effect
      obtain ⟨cert,all⟩ := ih returned tailGranted lower range.2.1 pending afterFrame afterSpills stackNew layout preserves
      exact ⟨.next bound motion cert,all⟩
    have thisStep : StackDepthPath (fitsDelta base) (144 + fitsRelativeDepth site.offset)
        (event :: tail.map fitsAccess) 144 ∧ ∀ e ∈ tail, WordEventAligned (fitsAccess e) := by
      cases fits_body_site member with
      | scalar direct =>
        obtain ⟨next,edge,pcAfter⟩ := fits_nonlink_edge flow direct
        exact nextShape edge (.caller (afterPC.trans (atTarget.symm.trans pcAfter)))
      | lanCandidate i width form =>
        have input : fitsAlignedRegister site.offset 10 = true := by rw [i]; rfl
        obtain ⟨pcLeaf,lr,ptr⟩ := fits_call_prepared entry frame member body pc aligned form width input executed effect flow atTarget
        have edge : 94 ∈ fitsSuccessors site := by rw [fitsSuccessors,i,width,form]; decide
        refine nextShape edge (.candidate ?_ ?_ (by rw [done]; exact ptr))
        · rw [i] at pcLeaf
          rw [done]
          exact pcLeaf.trans (congrArg some (by change f + 90#64 + (-330#64) = f - 240#64; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl))
        · rw [done]
          rwa [i] at lr
      | «prefix» i width form =>
        have pcEven := fits_alignment entry
        have flow' := flow
        rw [FitsInstructionPC,form] at flow'
        have pcLeaf := afterPC.trans (atTarget.symm.trans flow')
        have even : address.toNat % 2 = 0 := aligned_add (by decide) (show f.toNat % 2 = 0 from
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero pcEven)))
          (by change (BitVec.ofNat 64 site.offset).toNat % 2 = 0; rw [i]; decide)
        rw [form] at executed
        have saved := fits_jal_link entry frame pc (-246) even (by decide) executed
        have edge : 186 ∈ fitsSuccessors site := by rw [fitsSuccessors,i,width,form]; decide
        refine nextShape edge (.prefix ?_ ?_)
        · rw [i] at pcLeaf
          exact pcLeaf.trans (congrArg some (by change f + 182#64 + (-246#64) = f - 64#64; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl))
        · rw [done,decodeGPR_put_PC,saved]
          change some (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width) = _
          rw [i,width,BitVec.add_assoc]
          rfl
      | lanSlot i width form =>
        have input : fitsAlignedRegister site.offset 10 = true := by rw [i]; rfl
        obtain ⟨pcLeaf,lr,ptr⟩ := fits_call_prepared entry frame member body pc aligned form width input executed effect flow atTarget
        have edge : 212 ∈ fitsSuccessors site := by rw [fitsSuccessors,i,width,form]; decide
        refine nextShape edge (.slot ?_ ?_ (by rw [done]; exact ptr))
        · rw [i] at pcLeaf
          rw [done]
          exact pcLeaf.trans (congrArg some (by change f + 208#64 + (-448#64) = f - 240#64; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl))
        · rw [done]
          rwa [i] at lr
      | return_ i width form =>
        rw [FitsInstructionPC,form] at flow
        obtain ⟨value,lr,ret⟩ := flow
        rw [decodeGPR_put_pc,ra (by omega)] at lr
        obtain rfl := Option.some.inj lr
        change exec.regs.get? .nextPC = some
          (Sail.BitVec.update (Discv5.IPFits.RISCV64.returnPC initial + 0#64) 0 0#1) at ret
        rw [BitVec.add_zero,update_even _ child.linkAligned] at ret
        have noTail := fits_stopped rest (afterPC.trans (atTarget.symm.trans ret))
        rw [noTail, List.map_nil]
        have delta := fits_event_delta member before base
        refine ⟨.next bound ?_ (.done (by decide)), by simp⟩
        change -(BitVec.ofNat 64 (144 + fitsRelativeDepth site.offset)) + fitsDelta base event = _
        unfold event address f
        rw [delta,i]
        decide
    refine ⟨thisStep.1,?_⟩
    intro e seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact word
    · exact thisStep.2 e later
  | @lan before middle final leaf tail atLeaf _ call resume rest ih =>
    let f := childPC base .fits
    have leafPC : before.regs.get? .PC = some (lanCode base).base := atLeaf
    have pending : (off = 94 ∨ off = 212) ∧
        decodeGPR before (.Regidx 1) = some (f + BitVec.ofNat 64 off) ∧
        ((decodeGPR before (.Regidx 10)).getD 0).toNat % 8 = 0 := by
      cases loc with
      | caller pc => exact False.elim (fits_pc_lan base off (by omega) (Option.some.inj (pc.symm.trans leafPC)))
      | candidate pc lr ptr => exact ⟨.inl rfl,lr,ptr⟩
      | slot pc lr ptr => exact ⟨.inr rfl,lr,ptr⟩
      | «prefix» pc _ => exact False.elim (fits_lan_prefix base (Option.some.inj (leafPC.symm.trans pc)))
    have linkEq : Discv5.IPLAN.RISCV64.link before = f + BitVec.ofNat 64 off := by
      change ((decodeGPR before (.Regidx 1)).getD 0) = _
      rw [pending.2.1]
      rfl
    have execPC : Discv5.IPLAN.RISCV64.pc before = (lanCode base).base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [leafPC]
      rfl
    have even : Sail.BitVec.access (f + BitVec.ofNat 64 off) 0 = 0#1 := by
      rcases pending.1 with rfl | rfl
      · exact Discv5.IPFits.RISCV64.site_even child 36
      · exact Discv5.IPFits.RISCV64.site_even child 72
    have actual := call.1
    rw [execPC] at actual
    have rootGrants (e : Discv5.IPLAN.RISCV64.Observation) (found : e ∈ leaf) :
        EventGranted p root base (lanAccess e) :=
      grants (.lan e) (List.mem_append_left _ (List.mem_map_of_mem found))
    obtain ⟨kept,words⟩ := lan_leaf_kept entry frame actual rootGrants pending.2.2 pending.2.1
      ((update_even _ even).trans linkEq.symm) leafPC
    obtain ⟨_,post,stackReg,fixed⟩ := lan_path entry frame (fits_depth_bound off) sp actual rootGrants words
    have afterSpills : Discv5.IPFits.RISCV64.SpillsIntact p initial middle := by
      unfold Discv5.IPFits.RISCV64.SpillsIntact at *
      rwa [kept.1]
    have returnedPC := call.2.trans (congrArg some linkEq)
    have noRestore : ¬280 < off := by rcases pending.1 with rfl | rfl <;> decide
    have layout := fits_leaf_aligned (pending.1.elim Or.inl (fun h => .inr (.inr h))) kept aligned
    obtain ⟨depth,tailWords⟩ := ih returned (fun e seen => grants e (List.mem_append_right _ seen)) body hi
      (.caller returnedPC) post afterSpills stackReg layout (fun h => False.elim (noRestore h))
    have before := StackDepthPath.fixed (fits_depth_bound off) fixed
    refine ⟨?_,?_⟩
    · simpa only [List.map_append,List.map_map,Function.comp_def,fitsAccess] using before.append depth
    · intro e seen
      rcases List.mem_append.mp seen with left | right
      · obtain ⟨obs,member,rfl⟩ := List.mem_map.mp left
        exact words obs member
      · exact tailWords e right
  | @prefixCall before middle final leaf tail atLeaf _ call resume rest ih =>
    let f := childPC base .fits
    have leafPC : before.regs.get? .PC = some (prefixCode base).base := atLeaf
    have pending : off = 186 ∧ decodeGPR before (.Regidx 1) = some (f + BitVec.ofNat 64 off) := by
      cases loc with
      | caller pc => exact False.elim (fits_pc_prefix base off (by omega) (Option.some.inj (pc.symm.trans leafPC)))
      | candidate pc _ _ => exact False.elim (fits_lan_prefix base (Option.some.inj (pc.symm.trans leafPC)))
      | slot pc _ _ => exact False.elim (fits_lan_prefix base (Option.some.inj (pc.symm.trans leafPC)))
      | «prefix» pc lr => exact ⟨rfl,lr⟩
    have linkEq : Discv5.Model.PrefixEqual.RISCV64.link before = f + BitVec.ofNat 64 off := by
      change ((decodeGPR before (.Regidx 1)).getD 0) = _
      rw [pending.2]
      rfl
    have execPC : Discv5.Model.PrefixEqual.RISCV64.pc before = (prefixCode base).base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [leafPC]
      rfl
    have actual := call.1
    rw [execPC] at actual
    have rootGrants (e : Discv5.Model.PrefixEqual.RISCV64.Observation) (found : e ∈ leaf) :
        EventGranted p root base (prefixAccess e) :=
      grants (.prefix e) (List.mem_append_left _ (List.mem_map_of_mem found))
    obtain ⟨kept,words⟩ := prefix_leaf_kept entry frame actual rootGrants
    obtain ⟨_,post,stackReg,fixed⟩ := prefix_path entry frame (fits_depth_bound off) sp actual rootGrants
    have afterSpills : Discv5.IPFits.RISCV64.SpillsIntact p initial middle := by
      unfold Discv5.IPFits.RISCV64.SpillsIntact at *
      rwa [kept.1]
    have returnedPC := call.2.trans (congrArg some linkEq)
    have noRestore : ¬280 < off := by rw [pending.1]; decide
    have layout := fits_leaf_aligned (.inr (.inl pending.1)) kept aligned
    obtain ⟨depth,tailWords⟩ := ih returned (fun e seen => grants e (List.mem_append_right _ seen)) body hi
      (.caller returnedPC) post afterSpills stackReg layout (fun h => False.elim (noRestore h))
    have before := StackDepthPath.fixed (fits_depth_bound off) fixed
    refine ⟨?_,?_⟩
    · simpa only [List.map_append,List.map_map,Function.comp_def,fitsAccess] using before.append depth
    · intro e seen
      rcases List.mem_append.mp seen with left | right
      · obtain ⟨obs,member,rfl⟩ := List.mem_map.mp left
        exact words obs member
      · exact tailWords e right

theorem fits_trace_evidence : FitsTraceEvidence := by
  intro p root initial base enr offset finish trace entry frame sp callSite link child complete grants
  obtain ⟨body,head,prologue,cursor,depth,words,context,candidate,state⟩ := fits_prologue_shape child
  obtain ⟨tail,split,actual⟩ := complete.1.prefix child complete.2 prologue.toReplay
  have stackBase : (Discv5.IPFits.RISCV64.stack initial).base = (stack root).base := by
    change ((initial.regs.get? .x2).getD 0) - 112#64 = stackPointer root - 256#64
    rw [sp]
    change stackPointer root - 144#64 - 112#64 = stackPointer root - 256#64
    rw [BitVec.sub_sub]
    rfl
  have frameBody : Frame p root body := by
    refine ⟨fits_stable frame cursor.frame.stable,?_⟩
    intro physical denied
    apply (cursor.frame.outside physical ?_).trans (frame.2 physical denied)
    rintro ⟨a,inside,alias⟩
    have lo := inside.1
    have hi := inside.2
    change (Discv5.IPFits.RISCV64.stack initial).base.toNat ≤ a.toNat at lo
    change a.toNat < (Discv5.IPFits.RISCV64.stack initial).base.toNat + 112 at hi
    rw [stackBase] at lo hi
    apply denied
    refine ⟨a,⟨stack root,by simp [writeRegions],lo,?_⟩,alias.symm⟩
    change a.toNat < (stack root).base.toNat + 256
    omega
  have stackBody : body.regs.get? .x2 = some (stackPointer root - BitVec.ofNat 64 (144 + fitsRelativeDepth 40)) :=
    cursor.stackReg.trans (congrArg some stackBase)
  have setupAligned : FitsRegistersAligned body 40 := by
    intro r wanted
    cases r with
    | Regidx n =>
      have known : n = 0 ∨ n = 2 ∨ n = 9 ∨ n = 25 ∨ n = 26 :=
        (show ∀ n : BitVec 5, fitsAlignedRegister 40 n.toNat = true →
          n = 0 ∨ n = 2 ∨ n = 9 ∨ n = 25 ∨ n = 26 by decide +kernel) n wanted
      rcases known with rfl | rfl | rfl | rfl | rfl
      · change (0 : Nat) % 8 = 0
        decide
      · change ((body.regs.get? .x2).getD 0).toNat % 8 = 0
        rw [cursor.stackReg]
        change (Discv5.IPFits.RISCV64.stackPointer initial - 112#64).toNat % 8 = 0
        rw [BitVec.sub_eq_add_neg]
        exact aligned_add (by decide) (by have := child.stackAligned; omega) (by decide)
      · change ((body.regs.get? .x9).getD 0).toNat % 8 = 0
        rw [candidate,child.candidateReg]
        exact child.candidateAligned
      · change ((body.regs.get? .x25).getD 0).toNat % 8 = 0
        rw [state]
        exact child.stateAligned
      · change ((body.regs.get? .x26).getD 0).toNat % 8 = 0
        rw [context]
        exact child.contextAligned
  have continuation : Discv5.IPFits.RISCV64.returnPC initial = resumePC base offset := by
    simp [Discv5.IPFits.RISCV64.returnPC,link]
  have suffixGrants (e : Discv5.IPFits.RISCV64.Event) (seen : e ∈ tail) : EventGranted p root base (fitsAccess e) := by
    apply grants
    rw [split]
    exact List.mem_append_right _ seen
  obtain ⟨after,aligned⟩ := fits_body_shape entry child callSite continuation stackBase actual complete.2 suffixGrants
    (off := 40) (by decide) (by decide) (.caller cursor.pc) frameBody cursor.spills stackBody setupAligned (fun h => by omega)
  rw [split]
  refine ⟨?_,?_⟩
  · rw [List.map_append,List.map_map]
    change StackDepthPath (fitsDelta base) 144 (head.map id ++ tail.map fitsAccess) 144
    rw [List.map_id]
    exact depth.append after
  · intro e seen
    rcases List.mem_append.mp seen with left | right
    · obtain ⟨obs,member,rfl⟩ := List.mem_map.mp left
      exact words obs member
    · exact aligned e right


end Discv5.NodeAdd.RISCV64
