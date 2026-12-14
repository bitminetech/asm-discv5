import ImportedProofs.Discv5PacketDecode.RISCV64.Copy
import ImportedProofs.Discv5PacketDecode.RISCV64.LocalFrame

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState PeerWrite PeerLocalPath
  ScheduledCopyPath SamePermission applyPeer NativeEffects ObservationGranted fetchGranules)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)

set_option maxRecDepth 20000

theorem copy_sites (linked : LinkedImage) {offset : Nat} (atCopy : offset ∈ copySites) :
    ∃ site, siteAt linked offset = some site ∧ offset ∈ externalCallSites ∧
      offset ≠ ctrSite ∧ offset ≠ loadBESite := by
  simp only [copySites, List.mem_cons, List.not_mem_nil, or_false] at atCopy
  rcases atCopy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases linked
    all_goals
      refine ⟨_, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem entered_reg (linked : LinkedImage) (offset : Nat) (s : CPU)
    (r : Reg) (notLink : r ≠ 1#5) : (enteredState linked offset s).reg r = s.reg r := by
  change (s.put 1 (resumePC linked offset)).reg r = _
  by_cases zero : r = 0#5
  · subst r
    rfl
  · simp [reg_put, zero, notLink]

theorem copy_at {linked : LinkedImage} {offset : Nat}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {initial s : CPU}
    {start m : RegisterMachine} {placement : Placement}
    (platform : PeerPlatform layout ordinary start initial)
    (atCopy : offset ∈ copySites)
    (pc : s.pc = callPC linked offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (view : VirtualState layout m s) (stable : SystemRegistersAgree start m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start m)
    (sameRAM : ∀ a, ordinary a → placement.ordinary a)
    (childGrant : ∀ ready, VirtualState layout ready (enteredState linked offset s) →
      SystemRegistersAgree start ready → RAMFrame ordinary start ready →
      CopyRegionGrant layout placement (copyProfile linked) (enteredState linked offset s) ready)
    (peer : Option (PeerWrite layout ordinary))
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 7 * (s.reg 12).toNat + 2) :
    ∃ site ready out final, siteAt linked offset = some site ∧
      PeerLocalPath layout ordinary m [peer] [site.instr] ready ∧
      (∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout (applyPeer m peer) s 4 a) ∧
      NativeEffects (applyPeer m peer) ready ∧
      ScheduledCopyPath layout ordinary (copyAddress linked) ready peers
        (publicTrace (copyAddress linked) (s.reg 12).toNat (s.reg 10) (s.reg 11)) final ∧
      CopyResult (copyProfile linked) layout ordinary (enteredState linked offset s) out ready final ∧
      (∀ a, out.mem.rawPerm a = s.mem.rawPerm a) ∧ out.pc = resumePC linked offset ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ out.reg 10 = s.reg 10 + s.reg 12 ∧
      CopyAudit layout ordinary linked (enteredState linked offset s) ready final peers := by
  obtain ⟨site, edge, member, _, _⟩ := copy_sites linked atCopy
  have atSite : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset := by
    rw [siteAt_offset edge]
    exact pc
  obtain ⟨even, fetch⟩ := localFetchPermissions (siteAt_member edge) atSite
    (image_fits linked) (image_aligned linked) loaded executable
  obtain ⟨ready, enter, arrived, system, ram, effects, observed⟩ :=
    enter_scheduled_child platform edge member pc loaded view stable permissions metadata fetch even peer
  obtain ⟨out, final, run, result, raw, advanced, audit⟩ := replay_copy
    (childGrant ready arrived (stable.trans system) (metadata.trans ram)) arrived sameRAM
    platform.ownsOrdinary peers (by rwa [entered_reg linked offset s 12 (by decide)])
  refine ⟨site, ready, out, final, edge, enter, observed, effects, ?_, result, raw, ?_,
    system.trans result.system, ram.trans result.physical, ?_, audit⟩
  · rw [entered_reg linked offset s 12 (by decide), entered_reg linked offset s 10 (by decide),
      entered_reg linked offset s 11 (by decide)] at run
    exact run
  · rw [result.returnPC]
    change (s.put 1 (resumePC linked offset)).reg 1 = _
    simp (config := {decide := true}) [reg_put]
  · rw [entered_reg linked offset s 10 (by decide), entered_reg linked offset s 12 (by decide)] at advanced
    exact advanced

end Discv5.PacketDecode.RISCV64
