import Proofs.Discv5NodeAddRISCV64Find
import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (aligned_add)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private def bucketStateSite : SiteIndex := ⟨46, by decide⟩
private def bucketIdSite : SiteIndex := ⟨47, by decide⟩
private def bucketCallSite : SiteIndex := ⟨48, by decide⟩

def bucketEntered (p : Placement) (s t : Machine) (base : Address) : Machine :=
  let a := registerStep base bucketStateSite t (.Regidx 10) (stateBase p s)
  let b := registerStep base bucketIdSite a (.Regidx 11) (enrBase s)
  entered base .bucket 128 b

def bucketPrepareTrace (base scratch : Address) : List Discv5.Bucket.RISCV64.Access :=
  [{ quietEvent base bucketStateSite with read := some (scratch + 8#64,8) },
    quietEvent base bucketIdSite, quietEvent base bucketCallSite]

theorem bucket_prepared {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (base + 122#64))
    (context : t.regs.get? .x26 = some (scratchBase s))
    (record : t.regs.get? .x9 = some (enrBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := bucketEntered p s t base
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 3 ∧ trace = bucketPrepareTrace base (scratchBase s)) ∧
    Frame p s u ∧ u.regs.get? .PC = some (childPC base .bucket) ∧
      u.regs.get? .x1 = some (resumePC base 128) ∧ u.mem = t.mem := by
  let a := registerStep base bucketStateSite t (.Regidx 10) (stateBase p s)
  let b := registerStep base bucketIdSite a (.Regidx 11) (enrBase s)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base bucketIdSite) := by
    have eq : fallPC base bucketStateSite = sitePC base bucketIdSite := by
      change base + 122#64 + 4#64 = base + 126#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some eq)
  have pb : b.regs.get? .PC = some (sitePC base bucketCallSite) := by
    have eq : fallPC base bucketIdSite = sitePC base bucketCallSite := by
      change base + 126#64 + 2#64 = base + 128#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some eq)
  have a9 : a.regs.get? .x9 = some (enrBase s) := by
    unfold a
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact record
  have span : SpanOf (Readable p s) (scratchBase s + 8#64) 8 := by
    intro i hi
    refine ⟨scratch s, by simp [readRegions], ?_⟩
    rw [BitVec.add_assoc]
    change (scratch s).Contains (scratchBase s + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact offset_in_region (entry.readValid (scratch s) (by simp [readRegions])) (show 8 + i < 32 by omega)
  have aligned : (scratchBase s + 8#64).toNat % 8 = 0 :=
    aligned_add (by decide) entry.scratchAligned (by decide)
  have setContext := load_dword entry frame bucketStateSite pc (.Regidx 26) (.Regidx 10) 8 _ rfl context span aligned
  change NativeStep base t _ (registerStep base bucketStateSite t (.Regidx 10)
    (mappedBytes (view p t) (scratchBase s + 8#64) 8)) at setContext
  rw [state_pointer entry frame] at setContext
  have setNeedle := move_register entry fa bucketIdSite pa (.Regidx 9) (.Regidx 11) _ rfl a9
  obtain ⟨call, post, loc, link, mem⟩ := invoke entry fb bucketCallSite pb .bucket (-1008) rfl rfl rfl
  have a2 : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have b2 : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans a2
  have resultSP : (bucketEntered p s t base).regs.get? .x2 = some (localStack s).base := by
    unfold bucketEntered entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact b2
  have reads (a : Address) (w : Nat) (seen : (observed t (sitePC base bucketStateSite)
      (siteAt bucketStateSite)).read = some (a,w)) : SpanOf (Readable p s) a w := by
    change some ((t.regs.get? .x26).getD 0 + 8#64, 8) = some (a,w) at seen
    simp only [context, Option.getD_some] at seen
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    exact span
  have all := SafeReplay.callerData entry bucketStateSite frame sp pc reads
    (fun _ _ bad => by cases bad) setContext
    (SafeReplay.callerLocal entry bucketIdSite fa a2 pa rfl rfl setNeedle
      (SafeReplay.callerLocal entry bucketCallSite fb b2 pb rfl rfl call
        (.done ⟨stack_at_depth entry (n := 144) (by decide) resultSP,post⟩)))
  have loadGrant := granted_caller (t := t) entry bucketStateSite reads (fun _ _ bad => by cases bad)
  have alignedLoad : WordEventAligned (observed t (sitePC base bucketStateSite) (siteAt bucketStateSite)) := by
    constructor
    · intro a seen
      change some ((t.regs.get? .x26).getD 0 + 8#64,8) = some (a,8) at seen
      rw [context] at seen
      have address : scratchBase s + 8#64 = a := congrArg Prod.fst (Option.some.inj seen)
      rw [← address]
      exact aligned
    · intro a impossible
      cases impossible
  have peers := PeerReplay.next setContext (root_peer_step entry frame bucketStateSite pc loadGrant alignedLoad setContext)
    (PeerReplay.callerLocal entry bucketIdSite fa pa rfl rfl setNeedle
      (PeerReplay.callerLocal entry bucketCallSite fb pb rfl rfl call (.done _)))
  refine ⟨⟨_, ⟨all,peers⟩,rfl,?_⟩, post, loc, link, mem.trans ((register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _))⟩

  change observed t (sitePC base bucketStateSite) (siteAt bucketStateSite) :: observed a (sitePC base bucketIdSite) (siteAt bucketIdSite) :: observed b (sitePC base bucketCallSite) (siteAt bucketCallSite) :: [] = bucketPrepareTrace base (scratchBase s)
  simp only [bucketPrepareTrace]
  congr 1
  have address : effectiveAddress t (siteAt bucketStateSite) = scratchBase s + 8#64 := by
    change (t.regs.get? .x26).getD 0 + 8#64 = _
    rw [context]
    rfl
  unfold observed quietEvent
  rw [address]
  rfl

end Discv5.NodeAdd.RISCV64
