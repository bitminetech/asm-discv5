import ImportedProofs.Discv5RandomRISCV64.Stage
import ImportedProofs.Discv5RandomRISCV64.Progress
import ImportedProofs.Discv5RandomRISCV64.Permissions
import ImportedProofs.Discv5ReseedRISCV64.WholeEffects

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  ObservedPeerSHAPath publicSHAObserve observedSHA_call CopyPeerAuthority ScheduledCopyPath
  copyReturns scheduledCopy actualCopyTrace KeepsEager step_eager runObservedPeerSHA execution_keeps_permissions)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1800000

attribute [local irreducible] staged

theorem sha_execution_eager {base : Addr} {s out : CPU} {code : List Instruction}
    (path : ImageExecution base s code out) : KeepsEager s.mem out.mem := by
  induction path with
  | nil => exact fun _ h => h
  | cons _ _ _ ih => exact (step_eager _ _).trans ih

theorem scheduled_digest {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered machine : RegisterMachine} {initial : CPU} (linked : LinkedImage) (s : CPU)
    (apart : scratchApart s) (admit : SHAAdmission (shaAddress linked) (shaEntered linked s))
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered machine) (permission : SamePermission initial (shaEntered linked s))
    (metadata : RAMFrame ordinary entered machine) (view : VirtualState layout machine (shaEntered linked s))
    (schedule : List (Option (PeerWrite layout ordinary)))
    (length : schedule.length = callSteps 40) :
    ∃ final out instructions,
      ObservedPeerSHAPath layout ordinary (shaAddress linked) machine schedule instructions
        (publicSHAObserve (shaEntered linked s) 40) final ∧
      instructions.length = schedule.length ∧ VirtualState layout final out ∧
      CallResult (shaEntered linked s) out (message s) ∧ FrameResult (shaEntered linked s) out ∧
      SystemRegistersAgree machine final ∧ RAMFrame ordinary machine final ∧
      SamePermission (shaEntered linked s) out ∧ KeepsEager (shaEntered linked s).mem out.mem := by
  have count : schedule.length = callSteps (message s).bytes.size := by rwa [message_size]
  let base := shaAddress linked
  have entry := sha_admitted linked s apart admit
  obtain ⟨out,path,perms,result,frame⟩ := sha_call_path entry
  have start : ((shaEntered linked s).pc-base).toNat ∈ shaStarts := by
    simpa [entry.pc,base] using sha_entry_boundary
  have executable : (shaEntered linked s).mem.canExec base (codeEnd + 2) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) base (codeEnd + 2)).mpr
    intro j within
    by_cases text : j < codeEnd
    · exact (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) base codeEnd).mp entry.textExecute j text
    · have rest := (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x)
        (base + BitVec.ofNat 64 codeEnd) 2).mp admit.fetchTail (j-codeEnd) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : codeEnd ≤ j)] at rest
      exact rest
  unfold callSteps at count
  rw [← call_instruction_count] at count
  obtain ⟨final,asts,ran,ticks,projection,system,stable⟩ :=
    runObservedPeerSHA path perms entry.imageValid entry.imageAligned executable start
      platform ready permission metadata view schedule count
  rw [message_size] at ran
  exact ⟨final,out,asts,ran,ticks.trans count.symm,projection,result,frame,system,stable,
    execution_keeps_permissions path,sha_execution_eager path⟩

open Discv5.Copy.RISCV64 (Placement Call Entry Kept pointer sourcePointer link count output
  outputBacking loop_fetched publicTrace) in
theorem copy_return_pointer {p : Placement} {base : Addr} {m out : RegisterMachine}
    {events : List Discv5.Copy.RISCV64.Access} (entry : Entry p base m) (call : Call base m out events) :
    out.regs.get? .x10 = some (pointer m + BitVec.ofNat 64 (output m).size) := by
  rw [Discv5.Reseed.RISCV64.actual_copy_plan entry call]
  have length : m.regs.get? .x12 = some (BitVec.ofNat 64 (output m).size) := by
    simpa [output] using entry.lengthRegister
  have offsetIn {r : Discv5.Baseline.Region} (fit : r.Valid) {i : Nat} (inside : i < r.size) :
      r.Contains (r.base + BitVec.ofNat 64 i) := by
    have fits : r.base.toNat + r.size ≤ 2^64 := fit
    unfold Discv5.Baseline.Region.Contains
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2^64)]
    exact ⟨by omega,by omega⟩
  obtain ⟨_,_,_,_,cursor,_⟩ := loop_fetched entry.ram (Kept.refl m) (RAMFrame.refl _ _) entry.loaded
    entry.codeAligned entry.imageFit entry.atEntry entry.outputRegister entry.sourceRegister
    entry.linkRegister entry.linkAligned (output m).size (count m).isLt length
    (fun _ => offsetIn entry.outputFit) (fun _ => offsetIn entry.inputFit)
  exact cursor

open Discv5.Copy.RISCV64 (Placement Call Entry Kept pointer sourcePointer link count output outputBacking
  publicTrace inputBytes disclosed) in
theorem scheduled_output_copy {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine}
    (entry : Entry p base m)
    (owned : ∀ a, outputBacking p m a.toNat → layout.owned a)
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p base m peer)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 7 * (output m).size + 2) :
    ∃ out final events,
      Call base m out events ∧
      ScheduledCopyPath layout ordinary base m peers events final ∧
      events = publicTrace base (output m).size (pointer m) (sourcePointer m) ∧
      Kept m out ∧ out.regs.get? .PC = some (link m) ∧
      final = Discv5.Reseed.RISCV64.applyHistory peers.reverse out ∧
      final.regs = out.regs ∧
      final.regs.get? .x10 = some (pointer m + BitVec.ofNat 64 (output m).size) ∧
      inputBytes p out (output m).size (pointer m) = disclosed p m ∧ RAMFrame layout.owned m out := by
  obtain ⟨out,events,call,count,kept,_stack,pc,bytes,frame⟩ := copyReturns entry owned
  let final := Discv5.Reseed.RISCV64.applyHistory peers.reverse out
  have regs : final.regs = out.regs := Discv5.Reseed.RISCV64.applyHistory_regs _ _
  exact ⟨out,final,events,call,scheduledCopy entry call permits peers (ticks.trans count.symm),
    actualCopyTrace entry call,kept,pc,rfl,regs,by rw [regs]; exact copy_return_pointer entry call,bytes,frame⟩

end Discv5.Random.RISCV64
