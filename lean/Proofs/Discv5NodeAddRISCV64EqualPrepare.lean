import Proofs.Discv5NodeAddRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64EndpointBranch
import Proofs.Discv5NodeAddRISCV64Data
import Proofs.Discv5NodeAddRISCV64EqualLease
import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (aligned_add mappedBytes_congr_at)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem input_unchanged {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    {r : Region} (input : r ∈ [scratch s, enrInput s, recordHeader s, recordPayload p s]) (inside : r.Contains a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  have read : Readable p s a := by
    refine ⟨r, ?_, inside⟩
    simp [readRegions] at input ⊢
    rcases input with rfl | rfl | rfl | rfl <;> simp
  apply Frame.inputByte entry frame read
  rintro ⟨w, member, written⟩
  have l := entry.stackApart r (by
    simp at input ⊢
    rcases input with rfl | rfl | rfl | rfl <;> simp)
  have h : r ∈ [scratch s, enrInput s, recordHeader s, recordPayload p s, stack s] ++ codeRegions base := by
    simp at input ⊢
    rcases input with rfl | rfl | rfl | rfl <;> simp
  simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact l a written inside
  · exact entry.outputApart (tableLoan p s) (by simp) r h a written inside
  · exact entry.outputApart (refreshLoan p s) (by simp) r h a written inside

theorem state_pointer {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) :
    mappedBytes (view p t) (scratchBase s + 8#64) 8 = stateBase p s := by
  change mappedBytes (view p t) (scratchBase s + 8#64) 8 =
    mappedBytes (view p s) (scratchBase s + 8#64) 8
  apply mappedBytes_congr_at
  intro j fit
  rw [BitVec.add_assoc]
  change (view p t).byteAt (scratchBase s + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j)) = _
  rw [← BitVec.ofNat_add]
  apply input_unchanged entry frame (r := scratch s) (by simp)
  exact offset_in_region (entry.readValid (scratch s) (by simp [readRegions])) (show 8 + j < 32 by omega)

private def readStateSite : SiteIndex := ⟨21, by decide⟩
private def selfIdSite : SiteIndex := ⟨22, by decide⟩
private def enrIdSite : SiteIndex := ⟨23, by decide⟩
private def countSite : SiteIndex := ⟨24, by decide⟩
private def compareSite : SiteIndex := ⟨25, by decide⟩

def equalPrepare (p : Placement) (s t : Machine) (base : Address) : Machine :=
  let a := registerStep base readStateSite t (.Regidx 5) (stateBase p s)
  let b := registerStep base selfIdSite a (.Regidx 10) (stateBase p s + 72#64)
  let c := registerStep base enrIdSite b (.Regidx 11) (enrBase s)
  registerStep base countSite c (.Regidx 12) 32#64

def equalEntered (p : Placement) (s t : Machine) (base : Address) : Machine :=
  entered base .equal 60 (equalPrepare p s t base)

def identityPrepareTrace (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [Discv5.Bucket.RISCV64.observe (sitePC base readStateSite) (siteAt readStateSite) (scratchBase s + 8#64),
    quietEvent base selfIdSite, quietEvent base enrIdSite, quietEvent base countSite, quietEvent base compareSite]

theorem equal_prepared {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (frame : Frame p s t) (pc : t.regs.get? .PC = some (base + 46#64))
    (scratchReg : t.regs.get? .x26 = some (scratchBase s)) (enrReg : t.regs.get? .x9 = some (enrBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := equalEntered p s t base
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 5 ∧ trace = identityPrepareTrace s base) ∧ Frame p s u ∧
    u.regs.get? .PC = some (childPC base .equal) ∧ u.regs.get? .x1 = some (resumePC base 60) := by
  let a := registerStep base readStateSite t (.Regidx 5) (stateBase p s)
  let b := registerStep base selfIdSite a (.Regidx 10) (stateBase p s + 72#64)
  let c := registerStep base enrIdSite b (.Regidx 11) (enrBase s)
  let d := equalPrepare p s t base
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have fc : Frame p s c := register_frame fb _ _ (by decide)
  have fd : Frame p s d := register_frame fc _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base selfIdSite) := by
    rw [show a.regs.get? .PC = some (fallPC base readStateSite) from register_pc _ _ _ _ _]
    change some (base + 46#64 + 4#64) = some (base + 50#64)
    rw [BitVec.add_assoc]; rfl
  have pb : b.regs.get? .PC = some (sitePC base enrIdSite) := by
    rw [show b.regs.get? .PC = some (fallPC base selfIdSite) from register_pc _ _ _ _ _]
    change some (base + 50#64 + 4#64) = some (base + 54#64)
    rw [BitVec.add_assoc]; rfl
  have pd : d.regs.get? .PC = some (sitePC base compareSite) := by
    rw [show d.regs.get? .PC = some (fallPC base countSite) from register_pc _ _ _ _ _]
    change some (base + 56#64 + 4#64) = some (base + 60#64)
    rw [BitVec.add_assoc]; rfl
  have cd : c.regs.get? .PC = some (sitePC base countSite) := by
    rw [show c.regs.get? .PC = some (fallPC base enrIdSite) from register_pc _ _ _ _ _]
    change some (base + 54#64 + 2#64) = some (base + 56#64)
    rw [BitVec.add_assoc]; rfl
  have span : SpanOf (Readable p s) (scratchBase s + 8#64) 8 := by
    intro j fit
    refine ⟨scratch s, by simp [readRegions], ?_⟩
    rw [BitVec.add_assoc]
    change (scratch s).Contains (scratchBase s + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j))
    rw [← BitVec.ofNat_add]
    exact offset_in_region (entry.readValid (scratch s) (by simp [readRegions])) (show 8 + j < 32 by omega)
  have aligned : (scratchBase s + 8#64).toNat % 8 = 0 :=
    aligned_add (by decide) entry.scratchAligned (by decide)
  have load := load_dword entry frame readStateSite pc (.Regidx 26) (.Regidx 5) 8 _ rfl scratchReg span aligned
  change NativeStep base t _ (registerStep base readStateSite t (.Regidx 5)
    (mappedBytes (view p t) (scratchBase s + 8#64) 8)) at load
  rw [state_pointer entry frame] at load
  have a5 : a.regs.get? .x5 = some (stateBase p s) := by
    change (put (put (put t .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have b9 : b.regs.get? .x9 = some (enrBase s) := by
    dsimp only [a,b]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact enrReg
  have self := add_register_immediate entry fa selfIdSite pa (.Regidx 5) (.Regidx 10) 72 _ rfl a5
  have source := move_register entry fb enrIdSite pb (.Regidx 9) (.Regidx 11) _ rfl b9
  have count := add_register_immediate entry fc countSite cd (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
  obtain ⟨call, post, atEntry, link, _⟩ := invoke entry fd compareSite pd .equal (-7676) rfl rfl rfl
  have aSP : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have bSP : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans aSP
  have cSP : c.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans bSP
  have dSP : d.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans cSP
  have enteredSP : (equalEntered p s t base).regs.get? .x2 = some (localStack s).base := by
    unfold equalEntered entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact dSP
  have safe {u : Machine} (fr : Frame p s u) (reg : u.regs.get? .x2 = some (localStack s).base) :
      SafeAt p s u := ⟨stack_at_depth entry (n := 144) (by decide) reg,fr⟩
  have loadGrant := granted_caller (t := t) entry readStateSite (fun a w observedRead => by
    change some (effectiveAddress t (siteAt readStateSite),8) = some (a,w) at observedRead
    have address : effectiveAddress t (siteAt readStateSite) = scratchBase s + 8#64 := by
      change (t.regs.get? .x26).getD 0 + 8#64 = _
      rw [scratchReg]; rfl
    rw [address] at observedRead
    cases observedRead
    exact span) (fun _ _ bad => by cases bad)
  have all := SafeReplay.next (safe frame sp) loadGrant (caller_running entry readStateSite pc) load
    (SafeReplay.callerLocal entry selfIdSite fa aSP pa rfl rfl self
      (SafeReplay.callerLocal entry enrIdSite fb bSP pb rfl rfl source
        (SafeReplay.callerLocal entry countSite fc cSP cd rfl rfl count
          (SafeReplay.callerLocal entry compareSite fd dSP pd rfl rfl call (.done (safe post enteredSP))))))
  have alignedLoad : WordEventAligned (observed t (sitePC base readStateSite) (siteAt readStateSite)) := by
    constructor
    · intro a observedRead
      change some ((t.regs.get? .x26).getD 0 + 8#64,8) = some (a,8) at observedRead
      rw [scratchReg] at observedRead
      have address : scratchBase s + 8#64 = a := congrArg Prod.fst (Option.some.inj observedRead)
      rw [← address]
      exact aligned
    · intro a impossible
      cases impossible
  have peers := PeerReplay.next load (root_peer_step entry frame readStateSite pc loadGrant alignedLoad load)
    (PeerReplay.callerLocal entry selfIdSite fa pa rfl rfl self
      (PeerReplay.callerLocal entry enrIdSite fb pb rfl rfl source
        (PeerReplay.callerLocal entry countSite fc cd rfl rfl count
          (PeerReplay.callerLocal entry compareSite fd pd rfl rfl call (.done _)))))
  refine ⟨⟨_, ⟨all,peers⟩,rfl,?_⟩, post, atEntry, link⟩
  simp only [identityPrepareTrace, observed, quietEvent]
  have addr : effectiveAddress t (siteAt readStateSite) = scratchBase s + 8#64 := by
    change (t.regs.get? .x26).getD 0 + 8#64 = _
    rw [scratchReg]; rfl
  rw [addr]
  rfl

theorem equal_registers {p : Placement} {s t : Machine} {base : Address}
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := equalEntered p s t base
    u.regs.get? .x2 = some (localStack s).base ∧
    u.regs.get? .x10 = some (stateBase p s + 72#64) ∧
    u.regs.get? .x11 = some (enrBase s) ∧
    u.regs.get? .x12 = some 32#64 := by
  simp only [equalEntered, entered, equalPrepare]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
  · rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  · rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · rw [registerStep, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem equal_entered_memory (p : Placement) (s t : Machine) (base : Address) :
    (equalEntered p s t base).mem = t.mem := by
  have mem (u : Machine) : (entered base .equal 60 u).mem = u.mem := rfl
  simp only [equalEntered, mem, equalPrepare, register_memory]

theorem equal_entered_keep (p : Placement) (s t : Machine) (base : Address) (r : Register)
    (survives : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x26) :
    (equalEntered p s t base).regs.get? r = t.regs.get? r := by
  rcases survives with rfl | rfl | rfl | rfl <;>
    simp only [equalEntered, entered, equalPrepare] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.NodeAdd.RISCV64
